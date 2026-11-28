/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/requestid/FromContext.lean` (etcd#21401).
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.requestid.FromContext

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.requestid.Assumptions]

theorem requestid.FromContext.wp_proof : requestid.FromContext.spec (GF := GF) (hG := hG) := by
  intro ctx R hR
  wp_start as #Hv
  wp_auto
  iunfold context.valueAt at Hv
  wp_apply Hv
  iintro %v %Hrv
  wp_auto
  rcases hR v Hrv with rfl | ⟨x, rfl⟩
  · wp_auto
    iapply HΦ
    ipureintro
    exact ⟨_, Hrv, Or.inl ⟨rfl, rfl⟩⟩
  · wp_auto
    iapply HΦ
    ipureintro
    exact ⟨_, Hrv, Or.inr rfl⟩

end proof

end EtcdGrove
end Perennial
