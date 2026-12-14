# The confined closer worker

`build.sh SRC OUT` builds `arta-worker` in the pinned Linux guest with the pinned toolchain,
Lean 4.36.0-rc1 (the commit `GITHASH` in `engine/runtime/build.py`, installed at
`/opt/lean-4.36.0-rc1`). The worker is an untrusted producer: it runs under the seven-syscall
filter (`../sandbox/filter.c`) with a one-worker task manager, and every term it returns is checked
again outside it, by the §5 verifier and the kernel of the unpatched pin. The C files supply what
the runtime needs without leaving the filter (`runtime.c`, `alloc.c`) and the sealed start
(`bootstrap.c`); `build.sh`'s header lists what the link changes.

## Stock inspection in a book view

For each proposed fact vector, `ArtaWorker.runEvident` installs the restricted book interface.
A selected definition brings its defining equation at the same dictionary specialization.
`ArtaCore.Pilot.evidentImpl` registers a synthetic book and the pinned producer chunk, puts
those equations in `evident_simp`, and runs the registered `Arta.Inspection.evalInspection`
at `False`. The winner cache and cost log are disabled during this call.

The scope check judges a bodyless numeric axiom by its own identity. Inspection admits the
projected symbols installed for this vector, including a dictionary when a proof uses one
of its fields. The verifier independently reconstructs the restricted signature and checks
the witness. The dispatcher restores it under the original telescope and checks it in the book.
The Ch6A comparison and controls (`validation/arta-engine/helper/evidence.md`)
exercise this path through the production launcher.

## The one rebuilt Lean object

The worker links its own copy of the pinned `libLean.a`, made by `patch-lean.sh`. It differs from
the pin in one archive member, `Environment.c.o.export`, rebuilt from `Lean/Environment.lean` with
`lean-replayconsts-sync.patch` applied. The trusted side (the checker, the dispatcher, the verifier,
the kernel) never links it and runs the pinned toolchain unchanged.

The patch is one line, `Lean/Environment.lean:2929` in `Environment.replayConsts`:

```
-          newEnv.checked.map fun newKEnv =>
+          newEnv.checked.map (sync := true) fun newKEnv =>
```

**Why.** Aesop copies the environment changes of its search back with
`Environment.replayConsts`, on success and on failure alike (`Aesop.copyEnvModifications`). The two
enclosing `bind`s are already `sync := true`; this `map` uses the default `sync := false`. With the
worker's task manager, a `sync := false` map over a finished task is queued to the pool, whose first
use starts a thread (`lean_task_map_core`, `object.cpp`), and the filter kills the worker on that
thread's first syscall. So every `aesop` call ended in SIGSYS: no verdict. With `sync := true` the
runtime applies the same function to the same finished value at once, on the calling thread. The
pin offers no option or call-site setting that does this, and `Environment`'s constructor and the
fields the function rebuilds are private, so the change cannot be made in Aesop or in the worker's
own code. The patch changes one line in one object linked only into the worker. Any other
queuing path must be reported separately.

**What `patch-lean.sh` checks before the build uses the archive.**

- The toolchain reports the pinned commit, and `Lean/Environment.lean` has the pinned sha256
  (`e7b97a02…`).
- Rebuilding the unpatched source (`lean -c`, then `leanc -c -O3 -DNDEBUG -DLEAN_EXPORTING`, the C
  file named `Environment.c`) reproduces the pinned member byte for byte (`434aacdd…`), so the
  rebuild itself changes nothing but the patch.
- The patched object differs, defines and references exactly the same symbols (2,090 entries),
  and changes the code of `l_Lean_Environment_replayConsts___lam__2` and its boxed wrapper only.
- The new archive equals the pinned one in every other member (`ar_members.py`: 1,251 members,
  1,250 identical).

`build.sh` then links with `-Wl,--trace` and fails unless the trace shows the worker's archive and
never the pinned one. `patch-lean.txt` in the build directory is the record.

`check_link.py` reads the rest of the link from what the linker resolved. The required calls for the worker
and the additional calls for its diagnostic build are declared there. The linker gets a
`--wrap` flag for each. The audit must define exactly those wrappers, with a relocation in
the program's code or data referring to each. The trace
must load none of the runtime members the
worker's C replaces (mimalloc's, and the runtime module's initializer, `REPLACED`), and a loaded
member may define a worker symbol only weakly. The link keeps its static relocations
(`--emit-relocs`), and `arta-worker` is that link with them removed (`objcopy`), so its loaded image
must equal the link's; the relocations then show every resolved reference: only the stock
stack-overflow initializer's own code, its call-frame data and debugging data may refer to it.

| | sha256 |
| --- | --- |
| `lean-replayconsts-sync.patch` | `d11188a658c8ea39ece3803e84a4417908c535bb0b240a0e2c4896e37b2fdb5c` |
| pinned `Environment.c.o.export` | `434aacdd194332a368fde05e1a38c0e4183bdf2ceecee633fe3040e417690908` |
| patched `Environment.c.o.export` | `eb0aaa9b5af9d9563e040b8098628ad786a696033942841354dc1a4f3040cfb6` |
| pinned `libLean.a` (linux aarch64 release) | `fc90d02c777dd617b5796893aabec1904425eb0eaab9d5ff86d691666e320361` |
| worker `libLean.a` | `f5b64a6c27f2b22e225c24b1ad81fc6aa286f6d4fb690330af11a5c079ab368f` |

The controls (Aesop closes its goals confined, with terms byte-identical to the unpatched
unconfined run; `Task.spawn` and an asynchronous map still die with SIGSYS; the six Aesop goals
queue no task; the trusted toolchains are byte-identical to the release archives) are in
`validation/arta-engine/closer-launcher/evidence.md`.

## Upgrading the toolchain

A new Lean pin changes `GITHASH` in `engine/runtime/build.py` and `pin_commit`, `source_sha` and
`member_sha` in `patch-lean.sh`. Check whether the new `replayConsts` still maps with
`sync := false`. If it no longer does, drop the patch
and the rebuilt archive. If it does, refresh the patch's context, confirm the unpatched rebuild
still reproduces the member, and rerun the diagnostic (`validation/arta-engine/closer-launcher/
aesop/diag.sh`) to see that no other call queues a task.
