<!--
SPDX-FileCopyrightText: 2026 Eric Allen
SPDX-License-Identifier: Apache-2.0
-->

# Engine conformance adapter

The development conformance runner invokes `engine-adapter` with its case, run index, engine pin, work directory, and output path. Use Python 3.14 or later: the adapter does not load on 3.13, the oldest version that the shared record codecs support.

Use the untouched v0.3.0 executable for the pin's `engine` role. Build the test reader at the `observerRevision` in [engine-v030-book.json](conformance/engine-v030-book.json) and use its executable for `engineReader`. Keep each executable and its own `reader-build.json` and `book.json` in its installation's `bin/` directory. Install the same pinned kernel and public book beside each `bin/` as `arta-kernel/` and `public-check-book/`. The engine pin carries the host paths and executable digests, with `engine-adapter` in the `adapter` role, and lists `conformance/engine_adapter.py`, `conformance/engine_observation.py`, and `conformance/engine-v030-book.json` in `adapterFiles`. The test reader is used only for development conformance.

The book manifest is pinned by the engine itself. The context and solution digests in [engine-v030-book.json](conformance/engine-v030-book.json) come from the v0.3.0 public-check-book archive after verification against the release's `SHA256SUMS`. The adapter uses the context to wrap a verbatim heading, or stages a complete authored page as written. It stages the published solution for export runs and the authored bytes for early proof rejection.

```sh
./engine-adapter --case cases/parallelogram-statement/case.json --run 1 \
  --pin "$engine_pin" --work "$work" --out "$work/record.json"
```

Use an existing private work directory. Each run keeps its staged operands and both processes' raw stdout and stderr there. The test reader also leaves its structural observation there where the native stage produces one. Published records use the diagnostic codes owned by `read_engine_native` in `conformance/record.py`, both for known causes in `ENGINE_CAUSES` and for unlisted stops (labeled by stage, for example `engine-arguments`).

An adapter error exits nonzero with a diagnostic on stderr. If `--out` already exists, an error preserves its previous contents. Read `--out` only after an exit of zero, which means the shared parser accepted the evidence and the adapter atomically replaced the output. The rename prevents partial reads. There is no `fsync` for crash durability.
