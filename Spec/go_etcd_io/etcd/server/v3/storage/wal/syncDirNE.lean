/- Lean-first (no Rocq counterpart).

`wal.syncDir(p)` with no error (2026-12-11, `wal.Create.specNE`'s; `notes/specs-only/ledger.md`): `syncDir.spec`
where the file system does not fail (`FsNoErr`) and `p` fits: `nil`, the log committed.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.syncDir

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- See the file header. -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.syncDir.specNE : Prop :=
  ∀ (p : GoString) (R : Roots) (j : Ino) (dq : DFrac) (qc : Qp) (n : Nat),
  FsNoErr → PathFits p →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
      osInv (GF := GF) ∗ osSharedInv (GF := GF) R ∗ osPathS (GF := GF) R p dq j ∗
      osCallPerm (GF := GF) (callKey R p) qc ∗ osLogLb (GF := GF) n }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.syncDir)) (Val #p))
  {{ RET #interface.nil; osPathS R p dq j ∗ osCallPerm (callKey R p) qc ∗ osCommitLb n }}

end spec

end EtcdGrove
end Perennial
