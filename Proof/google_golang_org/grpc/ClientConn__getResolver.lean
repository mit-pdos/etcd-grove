/-
The proof of `(*ClientConn).getResolver` (`Spec/google_golang_org/grpc/ClientConn__getResolver.lean`).
-/
module

public import Spec.google_golang_org.grpc.ClientConn__getResolver
public import Spec.google_golang_org.grpc.resolver.Get

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.ClientConn.getResolver.wp_proof
    (wp_Get : resolver.Get.spec (GF := GF) (hG := hG)) :
    grpc.ClientConn.getResolver.spec (GF := GF) (hG := hG) := by
  refine ⟨?_, ?_⟩
  rotate_left
  · intro cc d dq sch M
    wp_start as ⟨Hd, Hrbs, #Hreg⟩
    ihave %Hl := ownSlice_len _ _ _ $$ Hrbs
    obtain ⟨Hl1, Hl2⟩ := Hl
    ihave #Hres : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.resolver $$ []
    · iPkgInit
    wp_auto
    have hlen : ¬ sint.Z (W64 0) < sint.Z d.resolvers'.len := by
      simp only [List.length_nil] at Hl1; word
    ihave IH : (∃ (rv : GoInterface), "i" ∷ i_ptr ↦ W64 0 ∗ "rb" ∷ rb_ptr ↦ rv : IProp GF) $$ [i rb]
    · iexists _
      simp only [named]
      iframe
    wp_for IH
    simp only [hlen, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_apply (wp_Get sch M) $$ [Hreg]
    · iexact Hreg
    try wp_auto
    iapply HΦ
    iframe
  intro cc d dq rbs rb ii sch S
  wp_start as ⟨Hd, Hrbs, %Hr, HS, Hsch⟩
  obtain ⟨Hne, Hall, Hii⟩ := Hr
  subst Hii
  ihave %Hl := ownSlice_len _ _ _ $$ Hrbs
  obtain ⟨Hl1, Hl2⟩ := Hl
  obtain ⟨r0, rs, rfl⟩ : ∃ r0 rs, rbs = r0 :: rs := by
    cases rbs with
    | nil => exact absurd rfl Hne
    | cons a l => exact ⟨a, l, rfl⟩
  have Hr0 : r0 = GoInterface.ok ii := Hall r0 List.mem_cons_self
  subst Hr0
  wp_auto
  have hlen : sint.Z (W64 0) < sint.Z d.resolvers'.len := by
    simp only [List.length_cons] at Hl1; word
  iunfold builderSchemeOk at Hsch
  ihave IH : (∃ (rv : GoInterface), "i" ∷ i_ptr ↦ W64 0 ∗ "rb" ∷ rb_ptr ↦ rv : IProp GF) $$ [i rb]
  · iexists _
    simp only [named]
    iframe
  wp_for IH
  simp only [hlen, _root_.decide_true, ↓reduceIte]
  wp_auto
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, hlen⟩)]
  wp_apply (wp_load_slice_index (V := GoInterface) d.resolvers' (sint.Z (W64 0)) (GoInterface.ok ii :: rs)
    dq (GoInterface.ok ii) (by decide)) $$ [$Hrbs] as Hrbs
  · ipureintro; rfl
  try wp_auto
  wp_apply Hsch $$ [$HS] as HS
  try wp_auto
  iapply wp_for_post_return
  wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
