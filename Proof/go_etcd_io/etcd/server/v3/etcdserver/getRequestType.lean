/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/getRequestType.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.getRequestType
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

set_option maxHeartbeats 4000000 in
theorem getRequestType.wp_proof : getRequestType.spec (GF := GF) (hG := hG) := by
  intro p rq
  generalize hn : reqTypeName rq = n
  wp_start as Hirr
  ihave ⟨%v, Hl, %Hv, Hclose⟩ := irrReqFull_struct p rq $$ Hirr
  obtain ⟨Hpn, Hv⟩ := Hv
  unfold irrPtrsOf at Hv
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29⟩ := Hv
  iStructNamed Hl
  wp_auto
  repeat' wp_if_destruct
  all_goals (try wp_auto)
  all_goals (
    simp only [reqTypeName, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29] at hn
    clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29
    simp only [@eq_comm Bool true, Bool.not_eq_true', decide_eq_false_iff_not,
      Bool.not_eq_false', decide_eq_true_eq, Classical.not_not, Bool.not_eq_eq_eq_not, Bool.not_true] at *
    simp [*] at hn
    subst hn
    iapply HΦ
    iapply Hclose
    iapply typedPointsto_combine _ _ _ Hpn
    simp only [TypedPointsto.typedPointstoDef]
    iframe)

end proof

end EtcdGrove
end Perennial
