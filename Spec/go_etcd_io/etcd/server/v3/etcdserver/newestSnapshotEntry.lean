/-
`newestSnapshotEntry(walSnaps)` (`bootstrap.go:494-502` at the etcd pin `be2e2542`), with its body since the
bootstrap restart's S0 (2026-11-29, #34's plan). Lean-first. Its vocabulary:
`Proof/.../etcdserver/RestartLeaves.lean` (`newestSnapIdx`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartLeaves
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`newestSnapshotEntry(walSnaps)`** of the WAL's snapshot records of indexes and terms `snaps` (frozen
`*walpb.Snapshot`s, `walSnapsAt`, as `wal.ValidSnapshotEntries` gives them): the position `newestSnapIdx snaps`,
a record of the highest index (`newestSnapIdx_max`; `0` for none). -/
abbrev newestSnapshotEntry.spec : Prop :=
  ∀ (sl : GoSlice) (ps : List Loc) (snaps : List (w64 × w64)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      sl ↦*□ ps ∗ walSnapsAt ps snaps }}
    (App (Val (@! newestSnapshotEntry)) (Val #sl))
  {{ RET #(W64 (newestSnapIdx snaps : Int)); True }}

end spec

end EtcdGrove
end Perennial
