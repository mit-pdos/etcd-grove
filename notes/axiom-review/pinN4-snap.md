# #94 N4: snap's names-only functions and methods over `opaque` bodies (2026-12-15, zeldovich-proving-2)

Same design as N1-N3 (coordinator-E 7742304004, 7742502006; option (a) 7742572960). The five
names-only entries of `go.etcd.io/etcd/server/v3/etcdserver/api/snap` the proofs name are goose `trusted`
(`Code/go_etcd_io/etcd/server/v3/etcdserver/api/snap.toml`): `snap.Assumptions` pin each entry to an
`opaque X.impl` (`TrustedCode/go_etcd_io/etcd/server/v3/etcdserver/api/snap.lean`; `FuncUnfold` for
`fsyncSnapDir` and `NewMessage`, `MethodUnfold (ptr Snapshotter)` for the three methods, in
`Snapshotter.TypeAssumptions`). Each of the four axioms is restated as `X.implOk : X.implSpec X.impl`
(`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/snap/ImplOk.lean`), with `X.implSpec impl` the old
`X.spec` with `impl` in place of the entry, and the same binders as the old axiom. `X.wp_proof : X.spec`
is now a theorem from it, taking `[snap.Assumptions]` (callers find it through
`etcdserver.Assumptions.import_snap_Assumption`). No statement a caller uses changed: no spec change, no
ledger entry.

None translates cheaply with its body, so each is pinned rather than proved: `DBFilePath`,
`ReleaseSnapDBs`, `SaveDBFrom` and `fsyncSnapDir` act on the file system (`fileutil.ReadDir`/`Exist`,
`os.Open`/`Readdirnames`/`Remove`, `os.CreateTemp`/`io.Copy`/`os.Link`, `fileutil.OpenDir`/`Fsync`) against
the directory invariant's claims, and `NewMessage` calls `proto.Size` of a raft message (no spec; the axiom
assumes it below `2^62`) and `ioutil.NewExactReadCloser`.

`fsyncSnapDir` has no axiom: the snapshotter's `fsyncDir` field holds it (`snapshotterRO`,
`Proof/.../snap/Defs.lean`), so the statements built on `isSnapshotter` name its table entry
(`functions snap.fsyncSnapDir []`). The four `bootstrap` axioms (`bootstrap.wp_proofOne`,
`wp_proofRestart`, `wp_proofUnserved`, `wp_proof_dist`) take `[snap.Assumptions]` (T class: an instance
binder only), which pins it.

| axiom (new) | was | Go (etcd fork `8b012706e4ed`, `server/etcdserver/api/snap`) | witness |
|---|---|---|---|
| `snap.NewMessage.implOk` | `.wp_proof` | `message.go:41-48`: `&Message{rs, ioutil.NewExactReadCloser(rc, rcSize), int64(proto.Size(rs)) + rcSize, make(chan bool, 1)}` | `implOk_witness`: the literal with `ReadCloser: rc` (rc's own `Close` returns `nil`, `io.rcCloseOk`, which is a `snap.closeErr`; its streams are rc's), `TotalSize: rcSize` (not negative, the premise) and a fresh `make(chan bool, 1)` made a bag of `True` |
| `snap.Snapshotter.DBFilePath.implOk` | `.wp_proof` | `db.go:102-123`: `fileutil.ReadDir(s.dir)`; `filepath.Join(s.dir, fmt.Sprintf("%016x.snap.db", id))` if `fileutil.Exist` | none: the post's only failure needs `¬ dirReadOk ss` (an opaque premise about the environment), so a model must return `snapDBPath sd id`, i.e. compute `%016x` of the index in GooseLang; the precondition has no `isPkgInit` of `fmt` (or `strconv`), so the model cannot call the translated `Sprintf`, and would need a hand-written hexadecimal formatter with its proof. A finding: the witness needs a shared model of `%016x` (Perennial's `fmt.hexPad`, `Proof/fmt/WalName.lean`, as GooseLang code callable without `fmt`'s initialization) |
| `snap.Snapshotter.ReleaseSnapDBs.implOk` | `.wp_proof` | `snapshotter.go:45-72`: list `s.dir`, remove the `.snap.db` entries below `snap.Metadata.GetIndex()` | `implOk_witness`: returns `nil` having removed nothing (the post gives back the metadata's points-tos; it says nothing of removals) |
| `snap.Snapshotter.SaveDBFrom.implOk` | `.wp_proof` | `db.go:39-98`: copy `r` into `os.CreateTemp(s.dir, "tmp")`, fsync, `os.Link` to `dbFilePath(id)`, sync the directory | `implOk_witness`: returns `(0, errors.New("snap: model"))` having read nothing (Go's `return 0, err` when `CreateTemp` fails, `db.go:42-45`); `http.errorString_errStrOk`, `Src r0` given back, the success clause vacuous. Over `[errors.Assumptions]` (the model calls `errors.New`) |

`ReleaseSnapDBs` and `SaveDBFrom` are "returns" witnesses (the histogram `Observe` precedent, E 7742767198):
the post is what the precondition lent back, plus a pure fact or an error the post allows unconditionally.
`NewMessage`'s witness produces the post's every resource (`msgIs`, the `TotalSize` cell, `msgCloseC`, the
channel's bag) from the model's own allocations.

## 2026-12-22 (#102 item 12): `DBFilePath`, `dbFilePath` and `fsyncSnapDir` proved; why the other three are not

`Snapshotter.DBFilePath`, `Snapshotter.dbFilePath` and `fsyncSnapDir` are translated with their bodies and proved over
`fileutil`'s, `os`'s, `filepath`'s and `fmt`'s specs: the axiom `snap.Snapshotter.DBFilePath.implOk` and the opaque bodies
`Snapshotter.DBFilePath.impl` and `fsyncSnapDir.impl` are gone. `DBFilePath.spec` takes `isPkgInit` of the package (ledger).
Go test of the real `DBFilePath`: `examples/axiomcx/snapdbfilepath`.
The remaining three, each with what stops its proof:

1. **`ReleaseSnapDBs`: the directory's invariant drops the claim of a saved and gone name.** `snapDirBody`
   (`rafthttp/Net.lean`) has the name's claim for an index with a file (`M`) or never saved (`F`); for an index saved and then
   taken by `OpenSnapshotBackend` or released (`E` less `M`) it keeps only the persistent `Rm i`. Go lists the directory and
   then unlinks each name it parsed below the index: at the unlink the name may be such an index, and nothing in the
   invariant lets the proof step `os.Remove` of it. **Proposal:** both `Release`s run on the apply loop,
   the thread that opens a snapshot (`server.go:1150`, `:2188` of the fork; `applySnapshot`), so an exclusive token
   `snapTaker γd` of that loop separates them: for `i` in `E` less `M` the invariant has either the whole claim of the name, or
   the token. A take puts the token in and `OpenSnapshotBackend`, its rename done, swaps it for the claim, the name absent;
   `ReleaseSnapDBs` takes the token and gives it back, which excludes the second arm while it lists and unlinks. It changes `snapDir_take*`,
   `snapHeld*`, `OpenSnapshotBackend` and their crash and restart users (`SnapDir*`, `InvRestart`, `crash/m1/Data*`).
2. **`SaveDBFrom`: `os.Link`.** The file extension has no `link(2)` (its environment text says no file is a hard link of
   another), and `os.Link` is not translated. It then also needs point 1 (a link onto the name of a saved and gone index).
   Proposed step (proposal only, not in the tree; it needs approval), which logs the new name as a create does:
   ```
   /- `link(2)` of a call: `(tok, #s, #t) ↦ #errno`. A new name `t` for the file `s` names; never replaces: `EEXIST` if and
   only if `t` is there. Another failure is with or without the effect. No effect unless both paths fit. -/
   | "Link" => ∃ (s t : GoString) (k start : Nat), v = PairV (osTokV k) (PairV (#s) (#t)) ∧
       st.TreeName s ∧ st.TreeName t ∧ st.SameRoot s t ∧ st.proc.calls !! k = some (start, s) ∧
       let st0 := st.metaEnd k
       ((PathFits s ∧ PathFits t ∧ ∃ i j b, st.lookup s = some (.file i) ∧ st.lookup t = none ∧
           st.parent t = some (j, b) ∧
           (st' = st0.metaDo (.create j b i) start ∧ e' = Val (#(0 : w64)) ∨
            ∃ e : w64, e ≠ 0 ∧ e ≠ EEXIST ∧ e' = Val (#e) ∧ st' = st0.metaDo (.create j b i) start)) ∨
        (PathFits s ∧ PathFits t ∧ st.lookup t ≠ none ∧ st' = st0 ∧ e' = Val (#EEXIST)) ∨
        (∃ e : w64, e ≠ 0 ∧ e ≠ EEXIST ∧ e' = Val (#e) ∧ st' = st0))
   ```
   with, in the environment text, "no file is a hard link of another" weakened to files whose names the program linked itself
   (a crash can keep both names), `EEXIST` (17) defined beside `ENOENT`, and `TreeWf`'s last clause (`Tree.lean`: each entry's
   node named once, "no hard links"), an invariant of the semantics the step breaks, weakened to directories: its uses for
   files, and every lemma that reads `MetaOp.create` as naming a fresh inode, are to be redone. Evidence,
   measured on configuration C: `examples/osfs/semantics/meta_link_{no_replace,crash,shared_inode}.go`, `meta_link_test.go`,
   `notes/axiom-review/fs-link/results.md`. The real function: `snap.Snapshotter.SaveDBFrom`, `db.go:62`.
3. **`NewMessage`: `backend.readerStreams` is opaque**, so that the exact-size reader streams what the reader it wraps does
   cannot be proved from its body. **Its axiom claims too much as well**: `TotalSize` not negative for every message the
   caller may read (`msgOwn`), where `proto.Size` can wrap for a message with a large entry repeated
   (`proto-size-wrap.md`). The caller, `createMergedSnapshotMessage`, holds the bound (`msgSzC`): the axiom should take it.

   **2026-12-28: a second obstacle, in the Go code.** The axiom gives the reader closer's `Close` at any time, so also while
   a `Read` runs, as `rafthttp`'s sender does. `exactReadCloser.Close` reads its byte count `br` with no synchronization
   while `Read` writes it (`issues/etcd-rafthttp-snapshot-close-races-body-read.md`, race confirmed with `-race`), and a
   racing read is undefined in Perennial's memory model: the body cannot meet the axiom, whatever `readerStreams` is. The
   issue's `fix.patch` (`br` an `atomic.Int64`) removes it. After the fix `readerStreams` can be defined (the reader's
   output so far, end of file giving the post), and the message's reader proved over the pieces that exist:
   `io.PipeExact.wp_pipe_exact`, `backend.SnapshotPipe`'s results, Perennial's `io.MultiReader.wp_proof`.

`dirReadOk` is an opaque proposition, a conjunct of the premise `storage.diskOk`, that nothing relates to the file system.
`DBFilePath`'s proof never uses its negation: at `backend.theFs` the calls do not fail. Once `ReleaseSnapDBs` is proved it can be
defined as `True`, as `storage.renameOk` was; before that, defining it would change what the axiom says.
