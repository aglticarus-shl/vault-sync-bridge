const {
  Notice,
  Plugin,
  PluginSettingTab,
  Setting,
  TFile,
  normalizePath,
  requestUrl,
} = require("obsidian");

const DEFAULT_SETTINGS = {
  serverUrl: "",
  pairingCode: "",
  deviceId: "",
  deviceName: "",
  deviceToken: "",
  payloadKey: "",
  spaceId: "",
  spaces: [],
  autoSync: true,
  intervalSeconds: 30,
  states: {},
  logs: [],
};

function utf8(value) {
  const bytes = [];
  for (let index = 0; index < value.length; index += 1) {
    let point = value.charCodeAt(index);
    if (point >= 0xd800 && point <= 0xdbff) {
      const next = value.charCodeAt(index + 1);
      if (next >= 0xdc00 && next <= 0xdfff) {
        point = 0x10000 + ((point - 0xd800) << 10) + (next - 0xdc00);
        index += 1;
      } else point = 0xfffd;
    } else if (point >= 0xdc00 && point <= 0xdfff) point = 0xfffd;
    if (point < 0x80) bytes.push(point);
    else if (point < 0x800) bytes.push(0xc0 | (point >>> 6), 0x80 | (point & 63));
    else if (point < 0x10000) {
      bytes.push(0xe0 | (point >>> 12), 0x80 | ((point >>> 6) & 63), 0x80 | (point & 63));
    } else {
      bytes.push(
        0xf0 | (point >>> 18),
        0x80 | ((point >>> 12) & 63),
        0x80 | ((point >>> 6) & 63),
        0x80 | (point & 63),
      );
    }
  }
  return new Uint8Array(bytes);
}

function decodeUtf8(bytes) {
  let result = "";
  for (let index = 0; index < bytes.length;) {
    const first = bytes[index++];
    let point;
    if (first < 0x80) point = first;
    else if ((first & 0xe0) === 0xc0) {
      if (index >= bytes.length) throw new Error("invalid_utf8");
      point = ((first & 31) << 6) | (bytes[index++] & 63);
      if (point < 0x80) throw new Error("invalid_utf8");
    } else if ((first & 0xf0) === 0xe0) {
      if (index + 1 >= bytes.length) throw new Error("invalid_utf8");
      point = ((first & 15) << 12) | ((bytes[index++] & 63) << 6) | (bytes[index++] & 63);
      if (point < 0x800 || (point >= 0xd800 && point <= 0xdfff)) throw new Error("invalid_utf8");
    } else if ((first & 0xf8) === 0xf0) {
      if (index + 2 >= bytes.length) throw new Error("invalid_utf8");
      point = ((first & 7) << 18) | ((bytes[index++] & 63) << 12)
        | ((bytes[index++] & 63) << 6) | (bytes[index++] & 63);
      if (point < 0x10000 || point > 0x10ffff) throw new Error("invalid_utf8");
    } else throw new Error("invalid_utf8");
    if (point > 0xffff) {
      point -= 0x10000;
      result += String.fromCharCode(0xd800 | (point >>> 10), 0xdc00 | (point & 1023));
    } else result += String.fromCharCode(point);
  }
  return result;
}

function concatBytes(...arrays) {
  const output = new Uint8Array(arrays.reduce((total, item) => total + item.length, 0));
  let offset = 0;
  for (const array of arrays) { output.set(array, offset); offset += array.length; }
  return output;
}

function u32(value) {
  return new Uint8Array([(value >>> 24) & 255, (value >>> 16) & 255, (value >>> 8) & 255, value & 255]);
}

function u64(value) {
  const output = new Uint8Array(8);
  let current = BigInt(value);
  for (let index = 7; index >= 0; index -= 1) {
    output[index] = Number(current & 255n);
    current >>= 8n;
  }
  return output;
}

function sha256(input) {
  const data = input instanceof Uint8Array ? input : new Uint8Array(input);
  const constants = new Uint32Array([
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
  ]);
  const bitLength = BigInt(data.length) * 8n;
  const paddedLength = Math.ceil((data.length + 9) / 64) * 64;
  const padded = new Uint8Array(paddedLength);
  padded.set(data); padded[data.length] = 0x80;
  for (let index = 0; index < 8; index += 1) padded[paddedLength - 1 - index] = Number((bitLength >> BigInt(index * 8)) & 255n);
  const state = new Uint32Array([0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]);
  const words = new Uint32Array(64);
  const rotate = (value, amount) => (value >>> amount) | (value << (32 - amount));
  for (let offset = 0; offset < padded.length; offset += 64) {
    for (let index = 0; index < 16; index += 1) {
      const start = offset + index * 4;
      words[index] = ((padded[start] << 24) | (padded[start + 1] << 16) | (padded[start + 2] << 8) | padded[start + 3]) >>> 0;
    }
    for (let index = 16; index < 64; index += 1) {
      const a = words[index - 15], b = words[index - 2];
      const s0 = rotate(a, 7) ^ rotate(a, 18) ^ (a >>> 3);
      const s1 = rotate(b, 17) ^ rotate(b, 19) ^ (b >>> 10);
      words[index] = (words[index - 16] + s0 + words[index - 7] + s1) >>> 0;
    }
    let [a, b, c, d, e, f, g, h] = state;
    for (let index = 0; index < 64; index += 1) {
      const s1 = rotate(e, 6) ^ rotate(e, 11) ^ rotate(e, 25);
      const choice = (e & f) ^ (~e & g);
      const t1 = (h + s1 + choice + constants[index] + words[index]) >>> 0;
      const s0 = rotate(a, 2) ^ rotate(a, 13) ^ rotate(a, 22);
      const majority = (a & b) ^ (a & c) ^ (b & c);
      const t2 = (s0 + majority) >>> 0;
      h = g; g = f; f = e; e = (d + t1) >>> 0; d = c; c = b; b = a; a = (t1 + t2) >>> 0;
    }
    for (let index = 0; index < 8; index += 1) state[index] = (state[index] + [a, b, c, d, e, f, g, h][index]) >>> 0;
  }
  const output = new Uint8Array(32);
  state.forEach((value, index) => output.set(u32(value), index * 4));
  return output;
}

function hmacSha256(key, message) {
  let normalized = key.length > 64 ? sha256(key) : key;
  if (normalized.length < 64) normalized = concatBytes(normalized, new Uint8Array(64 - normalized.length));
  const inner = new Uint8Array(64), outer = new Uint8Array(64);
  for (let index = 0; index < 64; index += 1) {
    inner[index] = normalized[index] ^ 0x36;
    outer[index] = normalized[index] ^ 0x5c;
  }
  return sha256(concatBytes(outer, sha256(concatBytes(inner, message))));
}

const BASE64 = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

function base64Encode(bytes) {
  let output = "";
  for (let index = 0; index < bytes.length; index += 3) {
    const remaining = bytes.length - index;
    const value = (bytes[index] << 16) | ((bytes[index + 1] || 0) << 8) | (bytes[index + 2] || 0);
    output += BASE64[(value >>> 18) & 63] + BASE64[(value >>> 12) & 63]
      + (remaining > 1 ? BASE64[(value >>> 6) & 63] : "=")
      + (remaining > 2 ? BASE64[value & 63] : "=");
  }
  return output.replace(/\+/g, "-").replace(/\//g, "_");
}

function base64Decode(value) {
  if (typeof value !== "string" || value.length % 4 || !/^[A-Za-z0-9_-]*={0,2}$/.test(value)) throw new Error("invalid_base64");
  const standard = value.replace(/-/g, "+").replace(/_/g, "/");
  const output = [];
  for (let index = 0; index < standard.length; index += 4) {
    const a = BASE64.indexOf(standard[index]), b = BASE64.indexOf(standard[index + 1]);
    const c = standard[index + 2] === "=" ? 0 : BASE64.indexOf(standard[index + 2]);
    const d = standard[index + 3] === "=" ? 0 : BASE64.indexOf(standard[index + 3]);
    if (a < 0 || b < 0 || c < 0 || d < 0) throw new Error("invalid_base64");
    const packed = (a << 18) | (b << 12) | (c << 6) | d;
    output.push((packed >>> 16) & 255);
    if (standard[index + 2] !== "=") output.push((packed >>> 8) & 255);
    if (standard[index + 3] !== "=") output.push(packed & 255);
  }
  return new Uint8Array(output);
}

function streamXor(input, key, nonce) {
  const output = new Uint8Array(input.length);
  for (let offset = 0; offset < input.length; offset += 32) {
    const block = sha256(concatBytes(key, nonce, u64(offset / 32)));
    for (let index = 0; index < Math.min(32, input.length - offset); index += 1) output[offset + index] = input[offset + index] ^ block[index];
  }
  return output;
}

function cryptoKeys(payloadKey) {
  return {
    enc: sha256(concatBytes(payloadKey, utf8("|enc"))),
    mac: sha256(concatBytes(payloadKey, utf8("|mac"))),
  };
}

function encryptBytes(payloadKey, plaintext, aad, nonce) {
  if (payloadKey.length !== 32) throw new Error("invalid_payload_key");
  const actualNonce = nonce || (() => {
    const value = new Uint8Array(16);
    if (!globalThis.crypto || !globalThis.crypto.getRandomValues) throw new Error("secure_random_unavailable");
    globalThis.crypto.getRandomValues(value);
    return value;
  })();
  if (actualNonce.length !== 16) throw new Error("invalid_nonce");
  const keys = cryptoKeys(payloadKey);
  const ciphertext = streamXor(plaintext, keys.enc, actualNonce);
  const tag = hmacSha256(keys.mac, concatBytes(new Uint8Array([1]), actualNonce, u32(aad.length), aad, ciphertext));
  return base64Encode(concatBytes(new Uint8Array([1]), actualNonce, ciphertext, tag));
}

function decryptBytes(payloadKey, token, aad) {
  const packed = base64Decode(token);
  if (payloadKey.length !== 32 || packed.length < 49 || packed[0] !== 1) throw new Error("invalid_encrypted_payload");
  const nonce = packed.slice(1, 17), ciphertext = packed.slice(17, -32), supplied = packed.slice(-32);
  const keys = cryptoKeys(payloadKey);
  const expected = hmacSha256(keys.mac, concatBytes(new Uint8Array([1]), nonce, u32(aad.length), aad, ciphertext));
  let difference = 0;
  for (let index = 0; index < 32; index += 1) difference |= supplied[index] ^ expected[index];
  if (difference) throw new Error("invalid_encrypted_payload");
  return streamXor(ciphertext, keys.enc, nonce);
}

function encryptJson(payloadKey, value, aad, nonce) {
  return { enc: "v1", ciphertext: encryptBytes(payloadKey, utf8(JSON.stringify(value)), utf8(aad), nonce) };
}

function decryptJson(payloadKey, envelope, aad) {
  if (!envelope || envelope.enc !== "v1" || typeof envelope.ciphertext !== "string") throw new Error("invalid_encrypted_payload");
  return JSON.parse(decodeUtf8(decryptBytes(payloadKey, envelope.ciphertext, utf8(aad))));
}

function hex(bytes) { return Array.from(bytes, value => value.toString(16).padStart(2, "0")).join(""); }
function sha256Text(value) { return hex(sha256(utf8(value))); }

class SyncHttpError extends Error {
  constructor(status, data) {
    super(data && data.detail ? data.detail : `HTTP ${status}`);
    this.status = status;
    this.data = data;
  }
}

function valueOf(parameter) { return Array.isArray(parameter) ? parameter[0] : String(parameter || ""); }

function safeServerUrl(value) {
  const parsed = new URL(value.trim());
  const local = parsed.hostname === "127.0.0.1" || parsed.hostname === "localhost" || parsed.hostname === "::1";
  if (parsed.username || parsed.password || parsed.search || parsed.hash || (parsed.protocol !== "https:" && !(local && parsed.protocol === "http:"))) throw new Error("服务器地址必须是 HTTPS（仅本机调试可使用 HTTP）");
  return parsed.origin;
}

function timestamp() {
  const value = new Date();
  const two = number => String(number).padStart(2, "0");
  return `${value.getFullYear()}${two(value.getMonth() + 1)}${two(value.getDate())}-${two(value.getHours())}${two(value.getMinutes())}${two(value.getSeconds())}`;
}

class VaultSyncBridge extends Plugin {
  async onload() {
    this.settings = { ...DEFAULT_SETTINGS, ...(await this.loadData() || {}) };
    this.settings.states ||= {}; this.settings.logs ||= []; this.settings.spaces ||= [];
    this.syncing = null; this.pendingSync = false; this.suppressEvents = false;
    this.debounceTimer = null; this.intervalTimer = null;
    this.addRibbonIcon("refresh-cw", "立即同步笔记", () => { this.runSync(true).catch(() => {}); });
    this.addCommand({ id: "sync-now", name: "立即同步笔记", callback: () => { this.runSync(true).catch(() => {}); } });
    this.registerObsidianProtocolHandler("vault-sync-bridge", parameters => this.handleProtocol(parameters));
    const changed = file => {
      if (!this.suppressEvents && file && file.path && file.path.toLowerCase().endsWith(".md")) this.queueSync();
    };
    this.registerEvent(this.app.vault.on("create", changed));
    this.registerEvent(this.app.vault.on("modify", changed));
    this.registerEvent(this.app.vault.on("delete", changed));
    this.registerEvent(this.app.vault.on("rename", changed));
    this.addSettingTab(new VaultSyncSettingTab(this.app, this));
    this.updateInterval();
    this.app.workspace.onLayoutReady(() => this.queueSync(0));
  }

  onunload() {
    if (this.debounceTimer) clearTimeout(this.debounceTimer);
    if (this.intervalTimer) clearInterval(this.intervalTimer);
  }

  async persist() { await this.saveData(this.settings); }

  async log(message) {
    const time = new Date().toLocaleString("zh-CN", { hour12: false });
    this.settings.logs = [{ time, message }, ...this.settings.logs].slice(0, 20);
    await this.persist();
  }

  updateInterval() {
    if (this.intervalTimer) clearInterval(this.intervalTimer);
    this.intervalTimer = null;
    if (this.settings.autoSync) {
      const milliseconds = Math.max(15, Number(this.settings.intervalSeconds) || 30) * 1000;
      this.intervalTimer = setInterval(() => { this.runSync(false).catch(() => {}); }, milliseconds);
      this.registerInterval(this.intervalTimer);
    }
  }

  queueSync(delay = 3000) {
    if (!this.settings.autoSync && delay !== 0) return;
    if (this.debounceTimer) clearTimeout(this.debounceTimer);
    this.debounceTimer = setTimeout(() => {
      this.debounceTimer = null; this.runSync(false).catch(() => {});
    }, delay);
  }

  async handleProtocol(parameters) {
    try {
      const server = valueOf(parameters.server), code = valueOf(parameters.code), space = valueOf(parameters.space);
      if (!server || !code) throw new Error("配对链接缺少服务器地址或一次性配对码");
      this.settings.serverUrl = server; this.settings.pairingCode = code;
      await this.pair(server, code, space);
      new Notice("Vault Sync Bridge 配对成功");
    } catch (error) {
      await this.log(`配对失败：${error.message}`);
      new Notice(`配对失败：${error.message}`);
    }
  }

  async pair(server, code, preferredSpace = "") {
    const serverUrl = safeServerUrl(server);
    const response = await requestUrl({
      url: `${serverUrl}/api/notes/sync-v2/pair`, method: "POST", throw: false,
      headers: { "Content-Type": "application/json" }, body: JSON.stringify({ code: code.trim() }),
    });
    if (response.status < 200 || response.status >= 300) throw new SyncHttpError(response.status, response.json);
    const data = response.json;
    if (!data.device_token || !data.payload_key || !data.device_id) throw new Error("服务器没有返回完整的配对凭据");
    this.settings.serverUrl = serverUrl;
    this.settings.deviceId = data.device_id;
    this.settings.deviceName = data.device_name || "已配对设备";
    this.settings.deviceToken = data.device_token;
    this.settings.payloadKey = data.payload_key;
    this.settings.pairingCode = "";
    this.settings.spaces = Array.isArray(data.spaces) ? data.spaces : [];
    const requested = this.settings.spaces.find(item => item.id === preferredSpace && item.enabled);
    const current = this.settings.spaces.find(item => item.id === this.settings.spaceId && item.enabled);
    const fallback = this.settings.spaces.find(item => item.enabled);
    this.settings.spaceId = (requested || current || fallback || {}).id || "";
    this.settings.states = {};
    await this.log(`设备「${this.settings.deviceName}」已安全配对`);
    if (this.settings.spaceId) await this.runSync(true);
  }

  async unpair() {
    Object.assign(this.settings, {
      pairingCode: "", deviceId: "", deviceName: "", deviceToken: "", payloadKey: "",
      spaceId: "", spaces: [], states: {},
    });
    await this.log("已解除本地绑定；服务器端设备可在网站中另行撤销");
  }

  async refreshSpaces() {
    if (!this.settings.deviceToken) return [];
    const response = await requestUrl({
      url: `${safeServerUrl(this.settings.serverUrl)}/api/notes/sync-v2/spaces`,
      method: "GET", throw: false, headers: { Authorization: `Bearer ${this.settings.deviceToken}` },
    });
    if (response.status < 200 || response.status >= 300) throw new SyncHttpError(response.status, response.json);
    this.settings.spaces = response.json.spaces || [];
    await this.persist();
    return this.settings.spaces;
  }

  async bindSpace(spaceId) {
    const response = await requestUrl({
      url: `${safeServerUrl(this.settings.serverUrl)}/api/notes/sync-v2/spaces/${encodeURIComponent(spaceId)}/bind`,
      method: "POST", throw: false, headers: { Authorization: `Bearer ${this.settings.deviceToken}` },
    });
    if (response.status < 200 || response.status >= 300) throw new SyncHttpError(response.status, response.json);
    this.settings.spaceId = spaceId;
    await this.refreshSpaces();
    await this.runSync(true);
  }

  aad(action) { return `${this.settings.deviceId}:${this.settings.spaceId}:${action}`; }
  key() { return base64Decode(this.settings.payloadKey); }

  async syncRequest(action, method, payload = null) {
    const headers = {
      Authorization: `Bearer ${this.settings.deviceToken}`,
      "Content-Type": "application/json",
      "X-Sync-Envelope": "v1",
    };
    const options = {
      url: `${safeServerUrl(this.settings.serverUrl)}/api/notes/sync-v2/spaces/${encodeURIComponent(this.settings.spaceId)}/${action}`,
      method, throw: false, headers,
    };
    if (payload !== null) options.body = JSON.stringify(encryptJson(this.key(), payload, this.aad(action)));
    const response = await requestUrl(options);
    let data = response.json;
    if (data && data.enc === "v1") data = decryptJson(this.key(), data, this.aad(action));
    if (response.status < 200 || response.status >= 300) throw new SyncHttpError(response.status, data);
    return data;
  }

  async runSync(showNotice = false) {
    if (this.syncing) { this.pendingSync = true; return this.syncing; }
    if (!this.settings.deviceToken || !this.settings.payloadKey || !this.settings.spaceId) {
      if (showNotice) new Notice("请先完成配对并选择知识库");
      return null;
    }
    this.suppressEvents = true;
    this.syncing = this.performSync().then(async summary => {
      await this.log(`同步完成：${summary}`);
      if (showNotice) new Notice(`同步完成：${summary}`);
      return summary;
    }).catch(async error => {
      await this.log(`同步失败：${error.message}`);
      if (showNotice) new Notice(`同步失败：${error.message}`);
      throw error;
    }).finally(() => {
      this.suppressEvents = false;
      this.syncing = null;
      if (this.pendingSync) { this.pendingSync = false; this.queueSync(0); }
    });
    return this.syncing;
  }

  state() {
    this.settings.states[this.settings.spaceId] ||= {};
    return this.settings.states[this.settings.spaceId];
  }

  async localFiles() {
    const result = new Map();
    for (const file of this.app.vault.getMarkdownFiles()) {
      const body = await this.app.vault.cachedRead(file);
      result.set(file.path, { file, body, hash: sha256Text(body) });
    }
    return result;
  }

  async ensureFolder(path) {
    const segments = normalizePath(path).split("/").slice(0, -1);
    let current = "";
    for (const segment of segments) {
      current = current ? `${current}/${segment}` : segment;
      if (!this.app.vault.getAbstractFileByPath(current)) await this.app.vault.createFolder(current);
    }
  }

  async writeRemote(note) {
    await this.ensureFolder(note.path);
    const existing = this.app.vault.getAbstractFileByPath(note.path);
    if (existing instanceof TFile) await this.app.vault.modify(existing, note.body);
    else await this.app.vault.create(note.path, note.body);
    this.state()[note.path] = { localHash: note.sha256, remoteHash: note.sha256, revision: note.revision };
  }

  async trashPath(path) {
    const file = this.app.vault.getAbstractFileByPath(path);
    if (file instanceof TFile) await this.app.vault.trash(file, false);
    delete this.state()[path];
  }

  async conflictCopy(path, body, label) {
    const suffix = ` (${label} ${timestamp()}).md`;
    const stem = path.slice(0, -3);
    let candidate = normalizePath(stem + suffix), number = 2;
    while (this.app.vault.getAbstractFileByPath(candidate)) candidate = normalizePath(`${stem}${suffix.slice(0, -3)}-${number++}.md`);
    await this.ensureFolder(candidate);
    await this.app.vault.create(candidate, body);
    return candidate;
  }

  async pull(paths) {
    for (let offset = 0; offset < paths.length; offset += 50) {
      const batch = paths.slice(offset, offset + 50);
      const result = await this.syncRequest("pull", "POST", { paths: batch });
      for (const note of result.notes || []) await this.writeRemote(note);
      for (const path of result.missing || []) await this.trashPath(path);
    }
  }

  async push(path, body, baseRevision) {
    try {
      const result = await this.syncRequest("push", "POST", { path, body, base_revision: baseRevision });
      this.state()[path] = { localHash: result.sha256, remoteHash: result.sha256, revision: result.revision };
      return "已上传";
    } catch (error) {
      if (!(error instanceof SyncHttpError) || error.status !== 409) throw error;
      await this.conflictCopy(path, body, `${this.settings.deviceName || "本设备"}冲突`);
      if (error.data.current) await this.writeRemote(error.data.current); else await this.trashPath(path);
      return "已保留冲突副本";
    }
  }

  async removeRemote(path, revision) {
    try {
      await this.syncRequest("delete", "POST", { path, base_revision: revision });
      delete this.state()[path];
      return "已删除";
    } catch (error) {
      if (!(error instanceof SyncHttpError) || error.status !== 409) throw error;
      if (error.data.current) await this.writeRemote(error.data.current);
      return "服务器版本较新，已恢复";
    }
  }

  async performSync() {
    const remoteResult = await this.syncRequest("manifest", "GET");
    const remote = new Map((remoteResult.notes || []).map(note => [note.path, note]));
    const local = await this.localFiles();
    const state = this.state();
    const paths = new Set([...local.keys(), ...remote.keys(), ...Object.keys(state)]);
    const pulls = [];
    const actions = [];
    for (const path of paths) {
      const localNote = local.get(path), remoteNote = remote.get(path), previous = state[path];
      if (!previous) {
        if (localNote && remoteNote && localNote.hash === remoteNote.sha256) {
          state[path] = { localHash: localNote.hash, remoteHash: remoteNote.sha256, revision: remoteNote.revision };
        } else if (localNote && remoteNote) {
          const copy = await this.conflictCopy(path, localNote.body, "本地冲突");
          actions.push(`保留 ${copy}`); pulls.push(path);
        } else if (remoteNote) pulls.push(path);
        else if (localNote) actions.push(await this.push(path, localNote.body, null));
        continue;
      }
      const localChanged = localNote ? localNote.hash !== previous.localHash : previous.localHash !== null;
      const remoteChanged = remoteNote
        ? remoteNote.sha256 !== previous.remoteHash || remoteNote.revision !== previous.revision
        : previous.remoteHash !== null;
      if (!localChanged && !remoteChanged) continue;
      if (remoteChanged && !localChanged) {
        if (remoteNote) pulls.push(path); else { await this.trashPath(path); actions.push("已同步服务器删除"); }
      } else if (localChanged && !remoteChanged) {
        if (localNote) actions.push(await this.push(path, localNote.body, previous.revision));
        else actions.push(await this.removeRemote(path, previous.revision));
      } else if (localNote && remoteNote && localNote.hash === remoteNote.sha256) {
        state[path] = { localHash: localNote.hash, remoteHash: remoteNote.sha256, revision: remoteNote.revision };
      } else if (localNote) {
        const copy = await this.conflictCopy(path, localNote.body, `${this.settings.deviceName || "本设备"}冲突`);
        actions.push(`保留 ${copy}`);
        if (remoteNote) pulls.push(path); else await this.trashPath(path);
      } else if (remoteNote) pulls.push(path);
      else delete state[path];
    }
    if (pulls.length) { await this.pull(pulls); actions.push(`拉取 ${pulls.length} 篇`); }
    await this.persist();
    return actions.length ? actions.join("；") : "已是最新状态";
  }
}

class VaultSyncSettingTab extends PluginSettingTab {
  constructor(app, plugin) {
    super(app, plugin); this.plugin = plugin; this.selectedSpace = plugin.settings.spaceId || "";
  }

  display() {
    const { containerEl } = this;
    containerEl.empty();
    containerEl.createEl("h2", { text: "Vault Sync Bridge" });
    const status = containerEl.createDiv({ cls: "vsb-status-card" });
    status.createEl("strong", { text: this.plugin.settings.deviceToken ? `已连接 · ${this.plugin.settings.deviceName}` : "尚未配对" });
    status.createEl("span", { text: this.plugin.settings.spaceId ? "知识库已选择，可安全同步" : "输入服务器地址与 30 分钟配对码以开始" });
    status.createEl("span", { cls: "vsb-encryption", text: "传输加密：HTTPS + 应用层密文 (v1)" });

    new Setting(containerEl).setName("服务器地址").setDesc("例如 https://notes.example.com")
      .addText(text => text.setPlaceholder("https://…").setValue(this.plugin.settings.serverUrl)
        .onChange(async value => { this.plugin.settings.serverUrl = value.trim(); await this.plugin.persist(); }));
    new Setting(containerEl).setName("一次性配对码").setDesc("配对码有效期为 30 分钟，成功后不会保留")
      .addText(text => { text.inputEl.type = "password"; text.setPlaceholder("粘贴配对码").setValue(this.plugin.settings.pairingCode)
        .onChange(value => { this.plugin.settings.pairingCode = value.trim(); }); });
    new Setting(containerEl).setName("设备绑定").setDesc(this.plugin.settings.deviceToken ? "解除绑定只清除本机凭据，不删除任何笔记" : "配对密钥只在本次交换中返回一次")
      .addButton(button => button.setButtonText("立即配对").setCta().setDisabled(Boolean(this.plugin.settings.deviceToken)).onClick(async () => {
        try { await this.plugin.pair(this.plugin.settings.serverUrl, this.plugin.settings.pairingCode); this.display(); new Notice("配对成功"); }
        catch (error) { new Notice(`配对失败：${error.message}`); }
      })).addButton(button => button.setButtonText("解除绑定").setWarning().setDisabled(!this.plugin.settings.deviceToken).onClick(async () => {
        await this.plugin.unpair(); this.display();
      }));

    const options = {};
    for (const space of this.plugin.settings.spaces) options[space.id] = `${space.name}${space.enabled ? "" : "（未绑定）"}`;
    if (!this.selectedSpace || !options[this.selectedSpace]) this.selectedSpace = this.plugin.settings.spaceId || Object.keys(options)[0] || "";
    new Setting(containerEl).setName("知识库").setDesc("选择后会在服务器确认绑定并立即执行一次同步")
      .addDropdown(dropdown => dropdown.addOptions(options).setValue(this.selectedSpace).setDisabled(!this.plugin.settings.deviceToken)
        .onChange(value => { this.selectedSpace = value; }))
      .addButton(button => button.setButtonText("绑定并立即同步").setCta().setDisabled(!this.plugin.settings.deviceToken || !this.selectedSpace).onClick(async () => {
        try { await this.plugin.bindSpace(this.selectedSpace); this.display(); }
        catch (error) { new Notice(`绑定失败：${error.message}`); }
      })).addButton(button => button.setButtonText("刷新列表").setDisabled(!this.plugin.settings.deviceToken).onClick(async () => {
        try { await this.plugin.refreshSpaces(); this.display(); } catch (error) { new Notice(`刷新失败：${error.message}`); }
      }));

    new Setting(containerEl).setName("立即同步").setDesc("执行三方对账；发生冲突时始终先保存本地副本")
      .addButton(button => button.setButtonText("立即同步").setCta().setDisabled(!this.plugin.settings.spaceId).onClick(() => {
        this.plugin.runSync(true).catch(() => {});
      }));
    new Setting(containerEl).setName("自动同步").setDesc("Markdown 变化后 3 秒同步，并按固定间隔兜底检查")
      .addToggle(toggle => toggle.setValue(this.plugin.settings.autoSync).onChange(async value => {
        this.plugin.settings.autoSync = value; await this.plugin.persist(); this.plugin.updateInterval();
      }));
    new Setting(containerEl).setName("自动检查间隔").setDesc("15–300 秒；默认 30 秒")
      .addSlider(slider => slider.setLimits(15, 300, 15).setDynamicTooltip().setValue(this.plugin.settings.intervalSeconds).onChange(async value => {
        this.plugin.settings.intervalSeconds = value; await this.plugin.persist(); this.plugin.updateInterval();
      }));

    containerEl.createEl("h3", { text: "最近 20 条同步日志" });
    const list = containerEl.createEl("ul", { cls: "vsb-log-list" });
    if (!this.plugin.settings.logs.length) list.createEl("li", { cls: "vsb-log-empty", text: "暂无同步记录" });
    for (const entry of this.plugin.settings.logs) {
      const item = list.createEl("li"); item.createEl("time", { text: entry.time }); item.createEl("span", { text: entry.message });
    }
  }
}

module.exports = VaultSyncBridge;
module.exports.__test = {
  base64Decode,
  base64Encode,
  decryptBytes,
  decryptJson,
  encryptBytes,
  encryptJson,
  sha256,
  sha256Text,
  utf8,
  decodeUtf8,
  VaultSyncBridge,
};
