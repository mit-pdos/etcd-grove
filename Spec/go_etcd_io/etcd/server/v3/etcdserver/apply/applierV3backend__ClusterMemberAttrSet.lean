/-
`apply.applierV3backend.ClusterMemberAttrSet` (backend.go). Lean-first (no Rocq counterpart); the vocabulary is
`Proof/go_etcd_io/etcd/server/v3/etcdserver/apply/Chain.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Chain

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **`a.ClusterMemberAttrSet(r, shouldApplyV3)`** of a member of the rest state's `mem` (the cluster's `UpdateAttributes` panics on an id neither a member nor removed; the cluster-rows stage, 2026-11-02): the cluster's `UpdateAttributes` with the member's name and client URLs (a critical section, or none). (T10 step 2) Its no-lock
outcome's fact: the rest state unchanged (`mPostV`'s `φ`). -/
abbrev apply.applierV3backend.ClusterMemberAttrSet.spec : Prop :=
  ∀ (E : AEnv GF) (Ch : apply.KChan GF) (p r : Loc) (v3 : Bool) (log : mvcc.Log) (Pre Q Post : IProp GF)
    (mm : MemberAttrModel) (rs : apply.RestM)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ apply.backendIs E Ch p ∗
      apply.memberAttrSetIs r mm ∗ ⌜(rs.mem.lookup mm.memberID).isSome = true⌝ ∗
      apply.mPreV v3 E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post
        (apply.clusterClV v3 E (.attr mm) rs Q Post) ∗
      E.RO rs }}
    (App (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"ClusterMemberAttrSet")) (Val #r)) (Val #v3))
  {{ RET #(); apply.mPostV v3 E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Post
      (apply.restUpdateAttrs v3 mm rs = rs) ∗
      E.RO (apply.restUpdateAttrs v3 mm rs) }}

end spec

end EtcdGrove
end Perennial
