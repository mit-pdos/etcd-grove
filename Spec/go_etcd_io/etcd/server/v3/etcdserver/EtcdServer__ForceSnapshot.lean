/-
`s.ForceSnapshot()` (`server.go`): `s.Backend().ForceCommit()` (etcd-io/etcd#21574, 2026-11-27; until
then `s.forceDiskSnapshot = true`). Lean-first (no Rocq counterpart); D14i (2026-10-17): the applier's
`SnapshotServer`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `s.ForceSnapshot()` commits the current backend's batch transaction (`s.Backend().ForceCommit()`),
under the applier's right `srvFSA s γbe` (given back): a reader slot of `s.bemu`, and the apply
thread's part of the current backend lent with it (so `Backend` returns that backend, open, and a
write-back token of it is bought with a Go step's receipt). (etcd-io/etcd#21574; until then it set
`s.forceDiskSnapshot` under `srvFS s`, the field.) -/
abbrev EtcdServer.ForceSnapshot.spec : Prop :=
  ∀ (s : Loc) (γbe : GName),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvFSA s γbe }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"ForceSnapshot")) (Val #()))
  {{ RET #(); srvFSA s γbe }}

end spec

end EtcdGrove
end Perennial
