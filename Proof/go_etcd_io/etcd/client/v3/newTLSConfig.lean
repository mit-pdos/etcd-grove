/- Proof of `Spec/go_etcd_io/etcd/client/v3/newTLSConfig.lean` (#102 item 3, 2026-12-28). Lean-first. -/
module

public import Spec.go_etcd_io.etcd.client.v3.newTLSConfig

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem newTLSConfig.wp_proof : newTLSConfig.spec (GF := GF) (hG := hG) := by
  intro s lg dq
  wp_start as Hs
  iunfold noTLSAt at Hs
  icases Hs with (%Hs | ⟨%v, Hs, %Hv⟩)
  · subst Hs
    wp_auto
    iapply HΦ
    unfold noTLSAt
    ileft; ipureintro; rfl
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Hv
    ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hs
    iStructNamedSuffix Hs "S"
    wp_auto
    rw [decide_eq_false Hnn]
    wp_auto
    rw [h1, h2, h3, h4]
    wp_auto
    rw [h5]
    wp_auto
    rw [h6]
    wp_auto
    iapply HΦ
    unfold noTLSAt
    iright
    iexists v
    isplitl
    · iapply typedPointsto_combine _ _ _ Hnn
      simp only [TypedPointsto.typedPointstoDef, h1, h2, h3, h4, h5, h6]
      iframe
    ipureintro; exact ⟨h1, h2, h3, h4, h5, h6⟩

end proof

end EtcdGrove
end Perennial
