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
