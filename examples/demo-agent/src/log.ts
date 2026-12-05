/** JSON-lines decision log plus a one-line readable summary. Every line is redacted before it is written. */
import { appendFileSync } from "node:fs";
import { redact, redactString } from "./noventia.ts";

export interface LogSink {
  json(line: string): void;
  text(line: string): void;
}

export const consoleSink = (jsonFile?: string): LogSink => ({
  json: (l) => (jsonFile ? appendFileSync(jsonFile, l + "\n") : process.stdout.write(l + "\n")),
  text: (l) => process.stderr.write(l + "\n"),
});

export class DecisionLog {
  readonly #secrets: string[];
  readonly #sink: LogSink;
  constructor(sink: LogSink, secrets: string[]) {
    this.#sink = sink;
    this.#secrets = secrets.filter((s) => s.length > 0);
  }
  event(rec: Record<string, unknown>): void {
    const safe = redact({ ts: new Date().toISOString(), ...rec }, this.#secrets);
    this.#sink.json(JSON.stringify(safe, (_k, v) => (typeof v === "bigint" ? v.toString() : v)));
  }
  text(s: string): void {
    this.#sink.text(redactString(s, this.#secrets));
  }
}
