/-
The proof of `Spec/go_etcd_io/etcd/api/v3/membershippb/Attributes__PbModelAppend.lean`: `Name`, if non-empty, its
tag, length and bytes (`AppendString`), its UTF-8 check passing (`ValidString`); a range loop over `ClientUrls` (each
element's tag, length and bytes, its check passing); then the unknown fields; `attrsEnc_unfold`.
(`etcdserverpb.Member`'s proof without the `ID` and `IsLearner` blocks and the `ClientURLs` loop.)
-/
module

public import Spec.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendString
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Spec.models_lab.pbcodec.ValidString
public import Net.Spec.models_lab.pbcodec.EncodeBool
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

/-- The bytes before the elements: `Name`'s. -/
def attrsPre (c : AttrsC) : List w8 :=
  (if c.name = [] then [] else Wire.tag 1 2 ++ (varintEnc c.name.length ++ c.name))

set_option maxHeartbeats 400000000 in
theorem Attributes.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG)) :
    Attributes.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq d1 du s1 us c b bs cached Hl hutf
  wp_start as ⟨Hf, HS, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  iunfold attrsFields at Hf
  icases Hf with ⟨HF2, HF3⟩
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hn3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have hn4 : uint.nat (W64 4) < 2 ^ 61 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨e, kl, u⟩
  unfold attrsStrValid at hutf
  obtain ⟨hu2, hu3⟩ := hutf
  simp only at hu2 hu3 Hsl ⊢
  -- `Name` (valid UTF-8: the check passes)
  all_goals wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  wp_apply wp_ValidString
                  rw [hu2]
                  try wp_auto))
  -- `ClientUrls`
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : GoString), "i1" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e1" ∷ e_ptr ↦ ev ∗ "HS" ∷ s1 ↦*{d1} kl ∗ "%Hj" ∷ ⌜j ≤ kl.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ attrsPre rc ++ (kl.take j).flatMap (bytesRec 2)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e HS Hb Hcap Hkp]
    · iexists 0, _, _
      subst hrc
      simp only [attrsPre, List.take_zero, List.flatMap_nil, List.append_nil, List.append_assoc]
      try (have he : ¬ e = [] := by
             have : e.length ≠ 0 := by have := ‹sint.Z (W64 0) < sint.Z (W64 ↑e.length)›; word
             intro h; rw [h] at this; exact this rfl
           rw [if_neg he])
      try (have he : e = [] := by
             have : e.length = 0 := by have := ‹¬sint.Z (W64 0) < sint.Z (W64 ↑e.length)›; word
             exact List.eq_nil_of_length_eq_zero this
           rw [if_pos he])
      try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
        show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 0) = 0 from rfl, show uint.nat (W64 2) = 2 from rfl]
      iframe
      first
        | (ipureintro; omega)
        | (isplitr
           · ipureintro; omega
           iexact Hkp)
    wp_for HI
    by_cases hj : j < kl.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s1.len Hsl.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨en, hen⟩ : ∃ en, kl[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := GoString) s1 (sint.Z (W64 (j : Int))) kl d1 en h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hen
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendString $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_ValidString
      have hv : models_lab.pbcodec.utf8Valid en = true := hu3 en (List.mem_of_getElem? hen)
      rw [hv]
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, en
      rw [hw]
      have hlist : bs ++ attrsPre rc ++ (kl.take (j + 1)).flatMap (bytesRec 2) =
          bs ++ attrsPre rc ++ (kl.take j).flatMap (bytesRec 2) ++ Wire.tag 2 2 ++ Wire.FVal.payload (.len en) := by
        rw [flatMap_bytesRec_take_succ 2 kl j en hen]
        simp only [bytesRec, Wire.FVal.payload, List.append_assoc]
      rw [hlist]
      try simp only [show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 2) = 2 from rfl]
      iframe
      ipureintro; exact hj
    have hc := rangeIdx_end j s1.len Hsl.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = kl.length := by omega
    subst hjl
    rw [List.take_length]
    clear Hj hj hc
    try wp_auto
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
    ihave Hk := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hk $Hk1']
    try wp_auto
    iapply HΦ
    subst hrc
    iunfold attrsFields
    rw [attrsEnc_unfold]
    simp only [attrsPre]
    try (have he : ¬ e = [] := by
           have : e.length ≠ 0 := by have := ‹sint.Z (W64 0) < sint.Z (W64 ↑e.length)›; word
           intro h; rw [h] at this; exact this rfl
         rw [if_neg he])
    try (have he : e = [] := by
           have : e.length = 0 := by have := ‹¬sint.Z (W64 0) < sint.Z (W64 ↑e.length)›; word
           exact List.eq_nil_of_length_eq_zero this
         rw [if_pos he])
    simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
      show uint.nat (W64 0) = 0 from rfl, show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 2) = 2 from rfl,
      show uint.nat (W64 5) = 5 from rfl, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte]
    iframe

end proof

end EtcdGrove
end Perennial
