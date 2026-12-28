/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/AuthRoleListResponse__PbModelAppend.lean`: for each present
sub-message, its size (`PbModelSize(cached)`, exact: uncached, or under its witness), its tag and length
prefix, its encoding (its `PbModelAppend`, of that length: the size check passes); then a range loop over
`Roles` (as `LeaseTimeToLiveResponse`'s over `Keys`, the elements Go strings as QuePaxa's `DecideRequest`'s):
each role's tag and its bytes with their length (`AppendString`), its UTF-8 check passing (the premise), the
bytes so far `bs`, the prefix and `bytesRec 2` of the roles so far; then the unknown fields;
`authRoleListRespEnc_parts`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Spec.models_lab.pbcodec.AppendString
public import Net.Spec.models_lab.pbcodec.ValidString
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Proof.github_com.mit_pdos.etcd_grove.ClearPropsLenient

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
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [package_sem' : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

theorem authRoleListRespSubFresh_hdr2 (ph : Loc) (h : HdrC) (ks : List (List w8)) (u : List w8) (fr : Bool) :
    (if fr then authRoleListRespSubFresh (GF := GF) ph ⟨some h, ks, u⟩ else True) ⊢
      (if fr then hdrFresh ph h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold authRoleListRespSubFresh; iintro H; iexact H

instance authRoleListResp_ite_persistent2 (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem authRoleListResp_uint_nat_of_sint (X : w64) (n : Nat) (h : sint.Z X = n) : uint.nat X = n := by word

/-- The bytes before the roles: `Header`'s. -/
def authRoleListRespPrefix (c : AuthRoleListRespC) : List w8 :=
  (match c.header with
    | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h))

theorem authRoleListRespEnc_parts (c : AuthRoleListRespC) :
    authRoleListRespEnc c = authRoleListRespPrefix c ++ c.roles.flatMap (bytesRec 2) ++ c.uf := by
  rw [authRoleListRespEnc_unfold]; rfl

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem AuthRoleListResponse.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_HdrAppend : ResponseHeader.PbModelAppend.spec (GF := GF) (hG := hG)) :
    AuthRoleListResponse.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq dr du ph rs us c b bs cached Hl hutf hbnd
  wp_start as ⟨HH, HK, HS, #Hh, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨_ | h, kl, u⟩
  all_goals simp only [optHdr, authRoleListRespSize, EtcdPb.optLenSize, Option.map] at hbnd hutf Hsl ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hhf := authRoleListRespSubFresh_hdr2 ph _ _ _ cached $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_HdrSize ph h cached cached) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, -⟩
       have hk1 : sint.Z k1 = hdrSize h := Hk1 (by cases cached <;> simp) (by omega)
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       iunfold hdrRoC at Hh
       icases Hh with ⟨-, #Hhc, #Hhpb, -⟩
       iunfold hdrCells at Hhc
       iunfold pbMsg at Hhpb
       icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
       wp_apply (wp_HdrAppend ph DFrac.discard DFrac.discard hus h b2 _ cached Hphn)
         $$ [$Hhc $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (hdrEnc h).length = hdrSize h := by first | exact hdrEnc_length _ | exact kvEnc_length _
       simp only [List.length_append, hlen] at Hb2l Hb3l
       wp_if_destruct
       rotate_left
       · (exfalso; (clear_props_except? [Hwf, Hbl, hbnd, Hsl, hk1, hlen, Hb2l, Hb3l, Hif]; word))
       all_goals (try wp_auto))
  -- `Roles`
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : GoString), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ rs ↦*{dr} kl ∗ "%Hj" ∷ ⌜j ≤ kl.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ authRoleListRespPrefix rc ++ (kl.take j).flatMap (bytesRec 2)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e HS Hb Hcap Hkp]
    · iexists 0, _, _
      subst hrc
      simp only [authRoleListRespPrefix, List.take_zero, List.flatMap_nil, List.append_nil, List.append_assoc]
      try rw [authRoleListResp_uint_nat_of_sint _ _ hk1]
      try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
        show uint.nat (W64 2) = 2 from rfl, show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 4) = 4 from rfl,
        show uint.nat (W64 0) = 0 from rfl]
      iframe
      first
        | (ipureintro; omega)
        | (isplitr
           · ipureintro; omega
           iexact Hkp)
    wp_for HI
    by_cases hj : j < kl.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j rs.len Hsl.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨en, hen⟩ : ∃ en, kl[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := GoString) rs (sint.Z (W64 (j : Int))) kl dr en h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hen
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendString $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_ValidString
      have hv : models_lab.pbcodec.utf8Valid en = true := hutf en (List.mem_of_getElem? hen)
      rw [hv]
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, en
      rw [hw]
      have hlist : bs ++ authRoleListRespPrefix rc ++ (kl.take (j + 1)).flatMap (bytesRec 2) =
          bs ++ authRoleListRespPrefix rc ++ (kl.take j).flatMap (bytesRec 2) ++ Wire.tag 2 2 ++
            Wire.FVal.payload (.len en) := by
        rw [flatMap_bytesRec_take_succ 2 kl j en hen]
        simp only [bytesRec, Wire.FVal.payload, List.append_assoc]
      rw [hlist]
      iframe
      ipureintro; exact hj
    · have hc := rangeIdx_end j rs.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = kl.length := by omega
      subst hjl
      rw [List.take_length]
      try wp_auto
      -- the unknown fields, then the result
      wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
      ihave Hk := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hk $Hk1']
      try wp_auto
      iapply HΦ
      subst hrc
      rw [authRoleListRespEnc_parts]
      simp only [List.append_assoc]
      iframe

/-! ## At every size (`specExact`): the same path, a sub-message's size known only once compared with what was appended -/

set_option maxHeartbeats 400000000 in
theorem AuthRoleListResponse.PbModelAppend.wp_proofExact
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_HdrAppend : ResponseHeader.PbModelAppend.spec (GF := GF) (hG := hG)) :
    AuthRoleListResponse.PbModelAppend.specExact (GF := GF) (hG := hG) := by
  intro l dq dr du ph rs us c b bs cached Hl
  wp_start as ⟨HH, HK, HS, #Hh, HU, HUs, Hb, Hcap⟩
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨_ | h, kl, u⟩
  all_goals simp only [optHdr, Option.map] at Hsl ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_HdrSize ph h cached false) $$ [$Hpkg $Hh] as %k1 ⟨-, -⟩
       · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
       obtain ⟨kv1, hkv1⟩ : ∃ x, x = k1 := ⟨_, rfl⟩
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       iunfold hdrRoC at Hh
       icases Hh with ⟨-, #Hhc, #Hhpb, -⟩
       iunfold hdrCells at Hhc
       iunfold pbMsg at Hhpb
       icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
       wp_apply (wp_HdrAppend ph DFrac.discard DFrac.discard hus h b2 _ cached Hphn)
         $$ [$Hhc $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (hdrEnc h).length = hdrSize h := by first | exact hdrEnc_length _ | exact kvEnc_length _
       simp only [List.length_append, hlen] at Hb2l Hb3l
       wp_if_destruct
       rotate_left
       · wp_alloc pe as Hpe
         try wp_auto
         iapply HΦ
         iframe
         iintro %He
         simp [interface.mkOk] at He
       have hk1 : sint.Z kv1 = hdrSize h := by
         clear_props_except? [hkv1, Hwf, Hbl, hlen, Hb2l, Hb3l, Hif]; word
       all_goals (try wp_auto))
  -- `Roles`
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : GoString), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ rs ↦*{dr} kl ∗ "%Hj" ∷ ⌜j ≤ kl.length ∧ ∀ s ∈ kl.take j, models_lab.pbcodec.utf8Valid s = true⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ authRoleListRespPrefix rc ++ (kl.take j).flatMap (bytesRec 2)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e HS Hb Hcap Hkp]
    · iexists 0, _, _
      subst hrc
      simp only [authRoleListRespPrefix, List.take_zero, List.flatMap_nil, List.append_nil, List.append_assoc]
      try rw [← hkv1, authRoleListResp_uint_nat_of_sint _ _ hk1]
      try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
        show uint.nat (W64 2) = 2 from rfl, show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 4) = 4 from rfl,
        show uint.nat (W64 0) = 0 from rfl]
      iframe
      first
        | (ipureintro; exact ⟨by omega, by simp⟩)
        | (isplitr
           · ipureintro; exact ⟨by omega, by simp⟩
           iexact Hkp)
    wp_for HI
    obtain ⟨Hj, Hv⟩ := Hj
    by_cases hj : j < kl.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j rs.len Hsl.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨en, hen⟩ : ∃ en, kl[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := GoString) rs (sint.Z (W64 (j : Int))) kl dr en h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hen
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendString $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_ValidString
      cases hv : models_lab.pbcodec.utf8Valid en
      · try rw [hv]
        try wp_auto
        wp_alloc pe as Hpe
        try wp_auto
        wp_for_post
        iapply HΦ
        iframe
        iintro %He
        simp [interface.mkOk] at He
      try rw [hv]
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, en
      rw [hw]
      have hlist : bs ++ authRoleListRespPrefix rc ++ (kl.take (j + 1)).flatMap (bytesRec 2) =
          bs ++ authRoleListRespPrefix rc ++ (kl.take j).flatMap (bytesRec 2) ++ Wire.tag 2 2 ++
            Wire.FVal.payload (.len en) := by
        rw [flatMap_bytesRec_take_succ 2 kl j en hen]
        simp only [bytesRec, Wire.FVal.payload, List.append_assoc]
      rw [hlist]
      iframe
      ipureintro
      refine ⟨hj, fun s hs => ?_⟩
      rw [List.take_add_one, hen] at hs
      rcases List.mem_append.1 hs with hs | hs
      · exact Hv s hs
      · rw [List.mem_singleton.1 hs]; exact hv
    · have hc := rangeIdx_end j rs.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = kl.length := by omega
      subst hjl
      rw [List.take_length]
      try wp_auto
      -- the unknown fields, then the result
      wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
      ihave Hk := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hk $Hk1']
      try wp_auto
      iapply HΦ
      iframe HH HK HS HU HUs
      iintro -
      subst hrc
      rw [authRoleListRespEnc_parts]
      simp only [List.append_assoc]
      isplitl [Hb]
      · iexact Hb
      isplitl [Hcap]
      · iexact Hcap
      ipureintro
      intro s hs
      exact Hv s (by rw [List.take_length]; exact hs)

end proof

end EtcdGrove
end Perennial
