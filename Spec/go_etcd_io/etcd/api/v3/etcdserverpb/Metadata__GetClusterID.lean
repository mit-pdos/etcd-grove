/-
`etcdserverpb.Metadata.GetClusterID()` (`api/etcdserverpb/etcdserver.pb.go`, translated for `openWALFromSnapshot`'s
read of the WAL metadata, bootstrap restart S2, 2026-11-30). Lean-first (no Rocq counterpart).
-/
module

public import GeneratedProof.go_etcd_io.etcd.api.v3.etcdserverpb
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- `m.GetClusterID()` of a non-nil metadata whose `ClusterID` field points to `v`: `v` (`if x != nil &&
x.ClusterID != nil { return *x.ClusterID }`), the cells given back. -/
abbrev Metadata.GetClusterID.spec : Prop :=
  ∀ (l pf : Loc) (dq dq' : DFrac) (v : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ ⌜l ≠ null⌝ ∗
      l.[etcdserverpb.Metadata, go!"ClusterID"] ↦{dq} pf ∗ pf ↦{dq'} v }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.Metadata.ty @!! go!"GetClusterID")) (Val #()))
  {{ RET #v; l.[etcdserverpb.Metadata, go!"ClusterID"] ↦{dq} pf ∗ pf ↦{dq'} v }}

end spec

end EtcdGrove
end Perennial
