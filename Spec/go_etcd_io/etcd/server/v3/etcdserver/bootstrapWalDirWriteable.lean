/-
**`fileutil.IsDirWriteable(cfg.WALDir())` at a restart** (`bootstrap.go`'s `haveWAL` branch, after
`bootstrapBackend`; bootstrap restart S5, gap G9, 2026-12-03, a named `?` law by the coordinator's decision):
on the restart's WAL area `a` (its files `walFilesRT`, nothing purged, maybe torn, and the area's share
`walAreaHeld`), `IsDirWriteable(a.dir)` (`client/pkg/fileutil/fileutil.go`: `os.WriteFile(dir/.touch, "",
PrivateFileMode)`, then `os.Remove(dir/.touch)`) returns some error, printable or nil (`fmtErrorOkOrNil`, as
`fileutil.IsDirWriteable.spec` gives; `bootstrap` wraps it with `%w`: G11, 2026-12-03), and leaves the files and
the share as they were. `bootstrap` returns on its error.

Why it is true of Go: `.touch` is not a WAL segment name (`*.wal`) nor the lock name; the files' state
(`walDiskAtI`: the segments and their bytes) records only the WAL's names, and a successful call removes the
`.touch` it wrote (a failed one may leave it, which no reader of the WAL looks at: `readWALNames` keeps only
`.wal` names). Not proved: the claim on `.touch` in the WAL directory is inside the WAL extension's ghost state
(the directory's claim the WAL invariant and the handles share, `walAreaRes`), so the proof is a WAL-level one
(`fileutil.IsDirWriteable.spec` at that claim, opened from the WAL's invariant), in the WAL proofs.
`?` in the server's link (`etc/link-lean-first-server.txt`). Lean-first.
-/
module

public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.fileutil
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.OpenWalDefs
public import Spec.fmt.ErrorOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev bootstrapWalDirWriteable.spec : Prop :=
  ∀ (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      walFilesRT a id cid σ Hs ∗ walAreaHeld a qp }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #a.dir))
  {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ walFilesRT a id cid σ Hs ∗ walAreaHeld a qp }}

end spec

end EtcdGrove
end Perennial
