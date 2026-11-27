/-
`s.shouldSnapshotToDisk(ep)` (`server.go`). Lean-first (no Rocq counterpart); the request path's
unit 4b (2026-10-13).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplyAll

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

/-- `s.shouldSnapshotToDisk(ep)`: whether a disk snapshot is due (etcd-io/etcd#21574: not at the
applied index, or more than `SnapshotCount` entries since the last; until then forced and not at
the applied index, or more than `SnapshotCount`; some boolean: the apply loop's proof needs no
more). -/
abbrev EtcdServer.shouldSnapshotToDisk.spec : Prop :=
  ∀ (s ep : Loc) (ai d sc : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      epAppliedIAddr ep ↦ ai ∗ epDiskSnapAddr ep ↦ d ∗
      srvCfgFieldAddr s go!"SnapshotCount" ↦□ sc }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"shouldSnapshotToDisk")) (Val #ep))
  {{ (r : Bool), RET #r;
      epAppliedIAddr ep ↦ ai ∗ epDiskSnapAddr ep ↦ d ∗
      -- (D19i part 1) due only past the disk snapshot's index
      ⌜r = true → ai ≠ d⌝ }}

end spec

end EtcdGrove
end Perennial
