kind: fix

Stilt now reads and writes JSON with serde_json 1.0.157, which fixes three advisories (RUSTSEC-2026-0649, RUSTSEC-2026-0650 and RUSTSEC-2026-0659), one of them a stack overflow on deeply nested input. The language server, the engine and every `--json` report use it.
