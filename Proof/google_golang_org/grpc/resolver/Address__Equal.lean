/-
The proof of `resolver.Address.Equal` of addresses with no attributes and no metadata
(`Spec/google_golang_org/grpc/resolver/Address__Equal.lean`), over `(*attributes.Attributes).Equal`'s spec.
-/
module

public import Spec.google_golang_org.grpc.resolver.Address__Equal
public import Spec.google_golang_org.grpc.attributes.Attributes__Equal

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
variable [package_sem : google_golang_org.grpc.resolver.Assumptions]
variable [attributes_sem : google_golang_org.grpc.attributes.Assumptions]

theorem resolver.Address.Equal.wp_proof
    (wp_AttrEqual : attributes.Attributes.Equal.spec (GF := GF) (hG := hG)) :
    resolver.Address.Equal.spec (GF := GF) (hG := hG) := by
  intro a o
  wp_start as ⟨%Ha1, %Ho1, %Ha2, %Ho2, %Ha3, %Ho3⟩
  ihave #Hattr : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.attributes $$ []
  · iPkgInit
  wp_auto
  iStructNamedPrefix a "a"
  iStructNamedPrefix o "o"
  wp_if_destruct
  · wp_if_destruct
    · rw [Ha1, Ho1]
      wp_apply wp_AttrEqual
      · ipureintro; exact ⟨rfl, rfl⟩
      rw [Ha2, Ho2]
      wp_apply wp_AttrEqual
      · ipureintro; exact ⟨rfl, rfl⟩
      rw [Ha3, Ho3]
      dsimp only
      wp_auto
      rw [show decide (a.Addr' = o.Addr' ∧ a.ServerName' = o.ServerName') = true from
        decide_eq_true ⟨‹a.Addr' = o.Addr'›, Hif⟩]
      iapply HΦ
      itrivial
    · rw [show decide (a.Addr' = o.Addr' ∧ a.ServerName' = o.ServerName') = false from
        decide_eq_false (fun h => Hif h.2)]
      iapply HΦ
      itrivial
  · rw [show decide (a.Addr' = o.Addr' ∧ a.ServerName' = o.ServerName') = false from
      decide_eq_false (fun h => Hif h.1)]
    iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial
