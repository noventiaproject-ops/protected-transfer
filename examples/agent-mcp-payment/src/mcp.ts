// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Noventia
/**
 * A minimal client of the Noventia MCP server (JSON-RPC 2.0 over HTTP POST): initialize, list the tools, call one.
 * The key travels in the Authorization header and nowhere else: it is kept out of the URL, the logs and the errors.
 */

export interface ToolAnswer {
  /** The short text of the answer, verdict first. */
  text: string;
  /** The same body the HTTP route answers. */
  data: unknown;
}

export interface McpClient {
  /** Names of the tools the server lists for this key. */
  tools(): Promise<string[]>;
  call(tool: string, args: Record<string, unknown>): Promise<ToolAnswer>;
}

export function mcpClient(o: { url: string; apiKey: string; fetch?: typeof fetch; headers?: Record<string, string> }): McpClient {
  if (!o.apiKey) throw new Error("set NOVENTIA_API_KEY to your Noventia key");
  if (!/^https:\/\/|^http:\/\/(127\.0\.0\.1|localhost)[:/]/.test(o.url)) throw new Error("the MCP URL must be https, or http on this machine");
  const doFetch = o.fetch ?? fetch;
  let id = 0;
  let ready: Promise<void> | null = null;

  async function rpc(method: string, params: Record<string, unknown>): Promise<Record<string, unknown>> {
    const res = await doFetch(o.url, {
      method: "POST",
      headers: { ...o.headers, "content-type": "application/json", accept: "application/json", authorization: `Bearer ${o.apiKey}` },
      body: JSON.stringify({ jsonrpc: "2.0", id: ++id, method, params }),
    });
    let body: unknown = null;
    try { body = await res.json(); } catch { /* answered below */ }
    const b = (body !== null && typeof body === "object" ? body : {}) as { result?: unknown; error?: { message?: unknown } };
    if (b.error) throw new Error(`MCP ${method}: ${String(b.error.message ?? "error")}`);
    if (!res.ok || b.result === null || typeof b.result !== "object") throw new Error(`MCP ${method}: HTTP ${res.status}`);
    return b.result as Record<string, unknown>;
  }
  const init = () => (ready ??= rpc("initialize", { protocolVersion: "2025-06-18", capabilities: {}, clientInfo: { name: "agent-mcp-payment", version: "0.1.0" } }).then(() => undefined));

  return {
    async tools() {
      await init();
      const r = await rpc("tools/list", {});
      return (Array.isArray(r["tools"]) ? r["tools"] : []).map((t) => String((t as { name?: unknown }).name));
    },
    async call(tool, args) {
      await init();
      const r = await rpc("tools/call", { name: tool, arguments: args });
      const content = Array.isArray(r["content"]) ? (r["content"] as { type?: unknown; text?: unknown }[]) : [];
      const text = content.filter((c) => c.type === "text").map((c) => String(c.text)).join("\n");
      if (r["isError"] === true) throw new Error(`${tool}: ${text || "the tool refused the call"}`);
      return { text, data: r["structuredContent"] };
    },
  };
}
