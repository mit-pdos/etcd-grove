/-
The proof of `grpc.readFrameKind` (`Spec/google_golang_org/grpc/readFrameKind.lean`): `readFull` of
the one-byte array `k` as the slice `k[:]`.
-/
module

public import Spec.google_golang_org.grpc.readFrameKind
public import Spec.google_golang_org.grpc.readFull

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]
variable [_root_.Perennial.io.Assumptions] [net.Assumptions]

theorem grpc.readFrameKind.wp_proof (wp_readFull : grpc.readFull.spec (GF := GF) (hG := hG)) :
    grpc.readFrameKind.spec (GF := GF) (hG := hG) := by
  intro t cn s a la ra P F eof ueof ed
  wp_start as ⟨#Hc, #Hio, #Heof, #Hueof, #Hed, HP, #Hacc⟩
  wp_auto
  ihave Hk := grpcArray_slice0 k_ptr 1 _ (by decide) $$ k
  wp_apply wp_readFull t cn s a la ra _ _ P F eof ueof ed $$ [$Hc $Hk $Hio $Heof $Hueof $Hed $HP $Hacc]
    as %err ⟨%got, %bs', HP, Hk, %Hbs, Hres⟩
  icases Hres with (%Hok | ⟨%Hne, #HE, HF⟩)
  · obtain ⟨rfl, rfl⟩ := Hok
    have hl : got.length = 1 := by rw [Hbs.1]; rfl
    obtain ⟨b, rfl⟩ : ∃ b, got = [b] := by
      rcases got with _ | ⟨b, _ | ⟨c, l⟩⟩ <;> simp at hl ⊢
    ihave Hk := grpcSlice0_array k_ptr 1 [b] ⟨by decide, by decide⟩ $$ Hk
    wp_auto
    wp_apply grpc_wp_load_arr k_ptr 1 _ _ (sint.Z (W64 0)) ⟨by decide, by decide⟩ $$ Hk as Hk
    (try wp_auto)
    iapply HΦ
    ileft
    isplitr
    · ipureintro; rfl
    rw [show [b].getD 0 0 = b from rfl]
    iexact HP
  · ihave %Hnn := wireReadErr_ne_nil la ra eof ueof ed err $$ [$Hio $Heof $Hueof $HE]
    have hl : bs'.length = 1 := by rw [Hbs.1]; rfl
    have hg : got = [] := by
      obtain ⟨tl, htl⟩ := Hbs.2
      rcases got with _ | ⟨x, _ | ⟨y, l⟩⟩
      · rfl
      · exfalso; apply Hne; subst htl; simp at hl; simp [hl]
      · subst htl; simp at hl
    subst hg
    cases err with
    | nil => exact absurd rfl Hnn
    | ok e =>
      wp_auto
      iapply HΦ
      iright
      iframe HP HE HF
      ipureintro; exact Hnn

end proof

end EtcdGrove
end Perennial
