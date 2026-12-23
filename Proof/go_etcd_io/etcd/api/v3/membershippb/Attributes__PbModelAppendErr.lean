/-
The proof of `Spec/go_etcd_io/etcd/api/v3/membershippb/Attributes__PbModelAppendErr.lean`: `Name`, if not empty, then each of `ClientUrls`
(the loop: those before the current one are valid) is appended and checked; the first that is not valid UTF-8 returns the
error, and one is not.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelAppendErr
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendString
public import Net.Spec.models_lab.pbcodec.ValidString
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Proof.go_etcd_io.raft.v3.PbEncLoop

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.membershippb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 20000000 in
theorem Attributes.PbModelAppend.wp_proofErr
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG)) :
    Attributes.PbModelAppend.specErr (GF := GF) (hG := hG) := by
  intro l c b bs cached hbad _
  simp only [attrsStrValid] at hbad
  wp_start as ⟨#Hro, -, Hb, Hcap⟩
  iunfold attrsRoC at Hro
  icases Hro with ⟨%Hl, #Hc, -, -⟩
  iunfold attrsCells at Hc
  icases Hc with ⟨%s1, #Hc, #HS⟩
  iunfold attrsFields at Hc
  icases Hc with ⟨#HF0, #HF1⟩
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  -- `Name`: checked if not empty; the error if it is not valid UTF-8
  all_goals (
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
    wp_if_destruct
    focus (
      wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
      ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
      wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
      ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
      wp_apply wp_ValidString
      cases hv0 : models_lab.pbcodec.utf8Valid c.name
      · try rw [hv0]
        wp_auto
        wp_alloc pe as Hpe
        imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hpe with #Hpe
        try wp_auto
        iapply HΦ
        isplitl [Hb Hcap]
        · iexists _; iframe
        iframe Hkp
        iunfold pbUtf8Err
        iexists pe
        iframe Hpe
        itrivial
      try rw [hv0]
      try wp_auto)
    rotate_right 1
    focus
      have hv0 : models_lab.pbcodec.utf8Valid c.name = true := by
        rw [List.eq_nil_of_length_eq_zero (show c.name.length = 0 by word)]; rfl)
  -- `ClientUrls`
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (bs' : List w8) (ev : GoString), "i1" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e1" ∷ e_ptr ↦ ev ∗ "%Hj" ∷ ⌜j ≤ c.clientUrls.length⌝ ∗
        "%Hok" ∷ ⌜∀ s ∈ c.clientUrls.take j, models_lab.pbcodec.utf8Valid s = true⌝ ∗
        "Hb" ∷ bc ↦* bs' ∗ "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e Hb Hcap Hkp]
    · iexists 0, _, _, _
      iframe
      isplitr
      · ipureintro; exact Nat.zero_le _
      first
        | (ipureintro; simp; done)
        | (isplitr
           · ipureintro; simp
           iexact Hkp)
    wp_for HI
    by_cases hj : j < c.clientUrls.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s1.len Hsl.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨en, hen⟩ : ∃ en, c.clientUrls[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := GoString) s1 (sint.Z (W64 (j : Int))) c.clientUrls DFrac.discard en h0) $$ [] as -
      · iframe HS; ipureintro; rw [hsj]; exact hen
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendString $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_ValidString
      cases hv : models_lab.pbcodec.utf8Valid en
      · try rw [hv]
        try wp_auto
        wp_alloc pe as Hpe
        imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hpe with #Hpe
        try wp_auto
        wp_for_post
        try wp_auto
        iapply HΦ
        isplitl [Hb Hcap]
        · iexists _; iframe
        iframe Hk
        iunfold pbUtf8Err
        iexists pe
        iframe Hpe
        itrivial
      try rw [hv]
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, _, en
      rw [hw]
      iframe
      isplitr
      · ipureintro; exact hj
      ipureintro
      intro s hs
      rw [List.take_add_one, hen, List.mem_append] at hs
      rcases hs with hs | hs
      · exact Hok s hs
      · obtain rfl : s = en := by simpa using hs
        exact hv
    -- every element was valid
    exfalso
    have hjl : j = c.clientUrls.length := by omega
    rw [hjl, List.take_length] at Hok
    exact hbad ⟨hv0, Hok⟩

end proof

end EtcdGrove
end Perennial
