/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/ConfChangeV2__PbModelAppend.lean`: `Transition` appended as its
tag and varint; then, for each change (frozen, `ccsPtsC` at `discard`), its size `k`
(`ConfChangeSingle.PbModelSize(cached)`), its tag, `k` as a varint, its encoding
(`ConfChangeSingle.PbModelAppend`), and the check that the encoding has `k` bytes: uncached, `k` is the
change's size (below `2^63` by the premise), so the check passes; cached, `k` is whatever the cache held,
and the method may return the size-mismatch error (then nothing is claimed but the error), else the
check has shown `k` the encoding's length, so the prefix is right; cached with each change's witness
(`cc2PtsCF … true`, #37 S5), `k` is the change's size, so the check passes. `Context` as a length-delimited
record, then the unknown fields: `cc2EncC` (`cc2EncC_unfold`). The loop's invariant is the prefix
written so far (`ccsChangesEnc` of the changes done). As `ConfChange`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.ConfChangeV2__PbModelAppend
public import Spec.go_etcd_io.raft.v3.raftpb.ConfChangeSingle__PbModelSize
public import Spec.go_etcd_io.raft.v3.raftpb.ConfChangeSingle__PbModelAppend
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Spec.models_lab.pbcodec.AppendBytes

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 4000000 in
theorem raftpb.ConfChangeV2.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendBytes : models_lab.pbcodec.AppendBytes.spec (GF := GF) (hG := hG))
    (wp_SizeS : raftpb.ConfChangeSingle.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_AppendS : raftpb.ConfChangeSingle.PbModelAppend.spec (GF := GF) (hG := hG)) :
    raftpb.ConfChangeV2.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq c b bs cached fr hsz
  rcases c with ⟨tr, chs, ctx, u⟩
  wp_start as ⟨Hm, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hk := sliceKeep_refl (V := w8) b Hwf
  iunfold cc2PtsCF at Hm
  icases Hm with ⟨%pt, %sc, %ls, %cs, %Hl, HT, #HTc, HS, Hs, #Hch, #Hfr, HC, #HCc, #Hpb⟩
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨#Hinv, ⟨%us, #HU, #HUs⟩, %Huf⟩
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hch
  ihave %Hsl := ownSlice_len _ _ _ $$ Hs
  simp only at Huf Hll hsz
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  -- `Transition`
  rcases htr : tr with _ | t
  all_goals ihave #HTc' := HTc
  all_goals (iunfold optCell at HTc'; try simp only)
  all_goals first
    | (icases HTc' with %Hpt; subst Hpt; wp_auto)
    | (ihave %Hpt := typedPointsto_not_null pt _ _ $$ HTc'
       simp only [decide_eq_false Hpt, Bool.not_false]
       wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1])
  -- the changes
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "Hs" ∷ sc ↦*{dq} ls ∗ "%Hj" ∷ ⌜j ≤ chs.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ cc2TrEnc tr ++ ccsChangesEnc (chs.take j)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e Hs Hb Hcap Hk]
    · iexists 0, _, _
      subst htr
      simp only [cc2TrEnc, List.take_zero, ccsChangesEnc, List.map_nil, List.flatten_nil,
        List.append_nil, List.append_assoc]
      try rw [show uint.nat (W64 (sint.Z t)) = enumVarint t from enumNat_eq t]
      iframe
      first
        | (ipureintro; omega)
        | (isplitr
           · ipureintro; omega
           iexact Hk)
    wp_for HI
    by_cases hj : j < chs.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j sc.len Hsl.2 (by omega)
      simp only [decide_eq_true hc]
      try simp only [↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, ls[j]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨ch, hch⟩ : ∃ ch, chs[j]? = some ch := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => ccsPtsC (GF := GF) a DFrac.discard b) hx
        hch $$ Hch
      wp_apply (wp_load_slice_index (V := Loc) sc (sint.Z (W64 (j : Int))) ls dq x h0) $$ [Hs] as Hs
      · iframe; ipureintro; rw [hsj]; exact hx
      try wp_auto
      -- (#37 S5) the change's witness, if the caller holds them: then its cached size is exact
      ihave #Hfx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => ccsFreshIf (GF := GF) fr a b) hx hch $$ Hfr
      wp_apply (wp_SizeS x DFrac.discard ch _ fr) $$ [$Hx] as %k ⟨-, %Hkk, -⟩
      · iunfold ccsFreshIf at Hfx; iexact Hfx
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      wp_apply (wp_AppendS x DFrac.discard ch b2 _ _) $$ [$Hx $Hb $Hcap] as %b3 ⟨-, Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      -- the change's size, below `2^63` (uncached, `k` is it)
      have hle := cc2ChSize_take_le chs (j + 1)
      rw [cc2ChSize_take_succ chs j ch hch] at hle
      have hbs : cc2Size ⟨tr, chs, ctx, u⟩ = optVarintSize (tr.map enumVarint) + cc2ChSize chs +
          optLenSize ctx + u.length := rfl
      have hlb : sint.Z b2.len + (ccsEncC ch).length = sint.Z b3.len := by
        obtain ⟨h2, h2'⟩ := Hb2l
        obtain ⟨h3, h3'⟩ := Hb3l
        simp only [List.length_append] at h2 h3
        have e2 : ((sint.nat b2.len : Nat) : Int) = sint.Z b2.len := Int.toNat_of_nonneg h2'
        have e3 : ((sint.nat b3.len : Nat) : Int) = sint.Z b3.len := Int.toNat_of_nonneg h3'
        omega
      by_cases hm : b3.len - b2.len = k
      · -- the change has `k` bytes: its prefix is right
        have huk := lenCheck b3.len b2.len k _ hlb Hb2l.2 hm
        simp only [hm, _root_.decide_true, Bool.not_true]
        wp_auto
        wp_for_post
        iframe
        iexists (j + 1), _, x
        rw [hw]
        have hlist : bs ++ cc2TrEnc tr ++ ccsChangesEnc (chs.take (j + 1)) =
            bs ++ cc2TrEnc tr ++ ccsChangesEnc (List.take j chs) ++ Wire.tag 2 2 ++
              varintEnc (uint.nat k) ++ ccsEncC ch := by
          rw [List.take_add_one, hch, Option.toList_some, ccsChangesEnc_snoc, huk]
          simp only [List.append_assoc]
        rw [hlist]
        iframe
        ipureintro; exact hj
      · -- a mismatch: only cached
        simp only [hm, _root_.decide_false, Bool.not_false]
        wp_auto
        wp_alloc er as Her
        wp_auto
        wp_for_post
        iapply HΦ
        isplitl [HT HS Hs HC]
        · subst htr
          iapply (cc2PtsCF_fold l dq (⟨_, chs, ctx, u⟩ : CC2C) fr _ sc ls cs Hl) $$ HT HTc HS Hs Hch Hfr HC
            HCc Hpb
        iright
        ipureintro
        have hne : ¬ (cached = false ∨ fr = true) := by
          intro hc
          have hk := Hkk hc (by omega)
          exact hm (lenCheck_ne b3.len b2.len k _ hlb Hb2l.2 (by rw [ccsEncC_length]; exact hk))
        refine ⟨?_, ?_, by simp [interface.mkOk]⟩
        · cases cached
          · exact absurd (Or.inl rfl) hne
          · rfl
        · cases fr
          · rfl
          · exact absurd (Or.inr rfl) hne
    · have hc := rangeIdx_end j sc.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = chs.length := by omega
      subst hjl
      rw [List.take_length]
      -- `Context`
      rcases ctx with _ | d
      all_goals ihave #HCc' := HCc
      all_goals (try (iunfold bytesC at HCc'; simp only))
      all_goals first
        | (icases HCc' with %Hcs; subst Hcs; wp_auto)
        | (icases HCc' with ⟨%Hcs, #Hd⟩
           wp_auto
           simp only [Hcs, _root_.decide_false, Bool.not_false]
           wp_auto
           wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b7 ⟨Hb, Hcap, Hk1⟩
           ihave Hk := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hk $Hk1]
           wp_apply wp_AppendBytes $$ [$Hb $Hcap $Hd] as %b8 ⟨Hb, Hcap, -, Hk1⟩
           ihave Hk := sliceKeep_trans b _ b8 Hwf.1 $$ [$Hk $Hk1])
      -- the unknown fields, then the result
      all_goals
        wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b9 ⟨Hb, Hcap, -, Hk1⟩
        ihave Hk := sliceKeep_trans b _ b9 Hwf.1 $$ [$Hk $Hk1]
        iapply HΦ
        isplitl [HT HS Hs HC]
        · subst htr
          iapply (cc2PtsCF_fold l dq (⟨_, chs, _, u⟩ : CC2C) fr _ sc ls _ Hl) $$ HT HTc HS Hs Hch Hfr HC HCc Hpb
        ileft
        subst htr
        rw [cc2EncC_unfold]
        simp only [cc2TrEnc, Wire.tag, Wire.FVal.payload, List.append_assoc, List.nil_append,
          List.append_nil]
        iframe

end proof

end EtcdGrove
end Perennial
