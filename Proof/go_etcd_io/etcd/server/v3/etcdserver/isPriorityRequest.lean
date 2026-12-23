/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/isPriorityRequest.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.isPriorityRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.UberLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.DispatchLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem isPriorityRequest.wp_proof : isPriorityRequest.spec (GF := GF) (hG := hG) := by
  intro p rq
  wp_start as Hirr
  ihave ⟨%v, Hl, %Hv, Hclose⟩ := irrReqOwn_struct p rq $$ Hirr
  obtain ⟨Hpn, Hv⟩ := Hv
  have hb : rq.leaseRevoke.isSome = !decide (v.LeaseRevoke' = null) := by
    unfold irrPtrsOf at Hv; simp only [Hv]
  iStructNamed Hl
  wp_auto
  wp_if_destruct
  · exact absurd (by simpa using Hif) Hpn
  · rw [← hb]
    iapply HΦ
    iapply Hclose
    iapply typedPointsto_combine _ _ _ Hpn
    simp only [TypedPointsto.typedPointstoDef]
    iframe

end proof

end EtcdGrove
end Perennial
