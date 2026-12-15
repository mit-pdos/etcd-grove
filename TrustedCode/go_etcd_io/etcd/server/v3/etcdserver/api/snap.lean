/-
Trusted code for `go.etcd.io/etcd/server/v3/etcdserver/api/snap`, in namespace
`go_etcd_io.etcd.server.v3.etcdserver.api.snap` like the generated package
(`Code/go_etcd_io/etcd/server/v3/etcdserver/api/snap.toml`): the names-only functions and methods the
proofs name, as `opaque` bodies (etcd-grove#94 N4, 2026-12-15).

Each is goose `trusted`: an `opaque` body, the same in every semantics instance (it takes no
`GoLocalContext` and no `GoSemanticsFunctions`), to which the package's `Assumptions` pin the table entry
(`FuncUnfold`, `MethodUnfold (ptr Snapshotter)`). **Not models**: nothing here says what they do. The claim
made about each of `NewMessage`, `DBFilePath`, `ReleaseSnapDBs` and `SaveDBFrom` is its trust-boundary
axiom `X.implOk` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/snap/ImplOk.lean`); about
`fsyncSnapDir` no claim is made (the snapshotter's `fsyncDir` field holds it, `snapshotterRO`). Go source:
the etcd fork at `8b012706e4ed`.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace go_etcd_io.etcd.server.v3.etcdserver.api.snap

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `db.go:127-136` `func fsyncSnapDir(dir string) error`: `fileutil.OpenDir(dir)`, then
`fileutil.Fsync` of it (deferred `Close`). `snap.New` stores it in the snapshotter's `fsyncDir` field,
which `SaveDBFrom` calls on the directory. No claim (no axiom names it). -/
opaque fsyncSnapDir.impl [GooseExts] [GoGlobalContext] : val

/-- `message.go:41-48` `func NewMessage(rs *raftpb.Message, rc io.ReadCloser, rcSize int64) *Message`:
`&Message{Message: rs, ReadCloser: ioutil.NewExactReadCloser(rc, rcSize), TotalSize:
int64(proto.Size(rs)) + rcSize, closeC: make(chan bool, 1)}`. Claim: `snap.NewMessage.implOk`. -/
opaque NewMessage.impl [GooseExts] [GoGlobalContext] : val

/-- `db.go:102-119` `func (s *Snapshotter) DBFilePath(id uint64) (string, error)`: `fileutil.ReadDir(s.dir)`
(its error returned), then `s.dbFilePath(id)` (`filepath.Join(s.dir, fmt.Sprintf("%016x.snap.db", id))`)
if `fileutil.Exist` of it, else `ErrNoDBSnapshot` after a warning. Claim:
`snap.Snapshotter.DBFilePath.implOk`. -/
opaque Snapshotter.DBFilePath.impl [GooseExts] [GoGlobalContext] : val

/-- `snapshotter.go:45-72` `func (s *Snapshotter) ReleaseSnapDBs(snap *raftpb.Snapshot) error`: lists
`s.dir` (its errors returned) and removes each `.snap.db` entry whose hexadecimal prefix parses below
`snap.Metadata.GetIndex()`, a failed removal logged. Claim: `snap.Snapshotter.ReleaseSnapDBs.implOk`. -/
opaque Snapshotter.ReleaseSnapDBs.impl [GooseExts] [GoGlobalContext] : val

/-- `db.go:39-98` `func (s *Snapshotter) SaveDBFrom(r io.Reader, id uint64) (int64, error)`: copies `r` into
`os.CreateTemp(s.dir, "tmp")`, fsyncs it, `os.Link`s it to `s.dbFilePath(id)` (an existing file kept),
removes the temporary name and syncs the directory (`s.fsyncDir(s.dir)`). Claim:
`snap.Snapshotter.SaveDBFrom.implOk`. -/
opaque Snapshotter.SaveDBFrom.impl [GooseExts] [GoGlobalContext] : val

end code
end

end go_etcd_io.etcd.server.v3.etcdserver.api.snap

end Perennial
