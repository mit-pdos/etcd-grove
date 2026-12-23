/-
The proof of `Spec/go_etcd_io/etcd/api/v3/authpb/User__PbModelAppend.lean`: `Name` and `Password` (tag, length
and bytes, if not empty), every role (its UTF-8 check passes: the premise), then `Options` if present: its size
(`PbModelSize(cached)`, exact: uncached, or under its witness), its tag and length prefix, its encoding (its
`PbModelAppend`, of that length: the size check passes), then the unknown fields; `authUserEnc_unfold`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.authpb.User__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Spec.models_lab.pbcodec.AppendBytes
public import Net.Spec.models_lab.pbcodec.AppendString
public import Net.Spec.models_lab.pbcodec.ValidString
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Proof.github_com.mit_pdos.etcd_grove.OmegaOnly

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

/-- A byte field's record as the encoder writes it. -/
def authUserLenRec (n : Nat) (e : List w8) : List w8 :=
  if e = [] then [] else Wire.tag n 2 ++ (varintEnc e.length ++ e)

/-- The sub-message's record as the encoder writes it. -/
def authUserOptRec (o : Option UserAddOptsC) : List w8 :=
  match o with | none => [] | some o => Wire.tag 4 2 ++ (varintEnc (userAddOptsSize o) ++ userAddOptsEnc o)

theorem authUserEnc_recs (c : AuthUserC) :
    authUserEnc c = authUserLenRec 1 c.name ++ authUserLenRec 2 c.password ++ c.roles.flatMap (bytesRec 3) ++
      authUserOptRec c.options ++ c.uf := authUserEnc_unfold c

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.authpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

theorem authUserSubFresh_uao2 (po : Loc) (c : AuthUserC) (o : UserAddOptsC) (hc : c.options = some o)
    (b : Bool) :
    (if b then authUserSubFresh (GF := GF) po c else True) ⊢ (if b then userAddOptsFresh po o else True) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold authUserSubFresh; rw [hc]

theorem authUser_uint_nat_of_sint (X : w64) (n : Nat) (h : sint.Z X = n) : uint.nat X = n := by word

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem User.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendBytes : models_lab.pbcodec.AppendBytes.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG))
    (wp_UaoSize : UserAddOptions.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_UaoAppend : UserAddOptions.PbModelAppend.spec (GF := GF) (hG := hG)) :
    User.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq r c b bs cached Hl hm hbnd
  wp_start as ⟨Hf, Hd, Hsf0, Hb, Hcap⟩
  iunfold authUserFields at Hf
  icases Hf with ⟨Hv, HU⟩
  iunfold authUserVis at Hv
  icases Hv with ⟨HN, HW, HR, HO⟩
  iunfold authUserData at Hd
  icases Hd with ⟨⟨%d1, B1⟩, ⟨%d2, B2⟩, ⟨%d3, B3⟩, #Hh, ⟨%du, HUs⟩⟩
  ihave %HL1 := ownSlice_len _ _ _ $$ B1
  ihave %HL2 := ownSlice_len _ _ _ $$ B2
  ihave %HL3 := ownSlice_len _ _ _ $$ B3
  ihave #Hsf : (if cached = true then authUserSubFresh (GF := GF) r.options c else True) $$ [Hsf0]
  · cases cached
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    · simp only [↓reduceIte]; iexact Hsf0
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  have hu1 : uint.nat (W64 1) = 1 := rfl
  have hu2 : uint.nat (W64 2) = 2 := rfl
  have hu3 : uint.nat (W64 3) = 3 := rfl
  have hu4 : uint.nat (W64 4) = 4 := rfl
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  -- `Name`; each field's bytes joined (`wp_join`) into the bytes so far
  wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "b" ∷ b_ptr ↦ bc ∗
      "HN" ∷ l.[authpb.User, go!"Name"] ↦{dq} r.name ∗ "B1" ∷ r.name ↦*{d1} c.name ∗
      "Hb" ∷ bc ↦* (bs ++ authUserLenRec 1 c.name) ∗
      "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hkp" ∷ sliceKeep w8 b bc)
    at next with [m b HN B1 Hb Hcap Hkp] as ⟨%bc1, m, b, HN, B1, Hb, Hcap, Hkp⟩
  · try wp_auto
    wp_if_destruct
    · have he : ¬ c.name = [] := by intro h; rw [h] at HL1; simp at HL1; word
      wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
      ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
      wp_apply wp_AppendBytes $$ [$Hb $Hcap $B1] as %b5 ⟨Hb, Hcap, B1, Hk5⟩
      ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
      try wp_auto
      wp_join_done
      iexists _
      unfold authUserLenRec
      rw [if_neg he]
      simp only [Wire.FVal.payload, List.append_assoc, hu1, hu2]
      iframe
      try iexact Hkp
    · have he : c.name = [] := List.eq_nil_of_length_eq_zero (by word)
      try wp_auto
      wp_join_done
      iexists _
      unfold authUserLenRec
      rw [if_pos he, List.append_nil]
      iframe
      try iexact Hkp
  -- `Password`
  wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "b" ∷ b_ptr ↦ bc ∗
      "HW" ∷ l.[authpb.User, go!"Password"] ↦{dq} r.password ∗ "B2" ∷ r.password ↦*{d2} c.password ∗
      "Hb" ∷ bc ↦* (bs ++ authUserLenRec 1 c.name ++ authUserLenRec 2 c.password) ∗
      "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hkp" ∷ sliceKeep w8 b bc)
    at next with [m b HW B2 Hb Hcap Hkp] as ⟨%bc2, m, b, HW, B2, Hb, Hcap, Hkp⟩
  · try wp_auto
    wp_if_destruct
    · have he : ¬ c.password = [] := by intro h; rw [h] at HL2; simp at HL2; word
      wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
      ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
      wp_apply wp_AppendBytes $$ [$Hb $Hcap $B2] as %b5 ⟨Hb, Hcap, B2, Hk5⟩
      ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
      try wp_auto
      wp_join_done
      iexists _
      rw [show authUserLenRec 2 c.password = Wire.tag 2 2 ++ (varintEnc c.password.length ++ c.password) from
        if_neg he]
      simp only [Wire.FVal.payload, List.append_assoc, hu2]
      iframe
      try iexact Hkp
    · have he : c.password = [] := List.eq_nil_of_length_eq_zero (by word)
      try wp_auto
      wp_join_done
      iexists _
      rw [show authUserLenRec 2 c.password = [] from if_pos he, List.append_nil]
      iframe
      try iexact Hkp
  -- `Roles` (valid UTF-8: every check passes)
  ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : GoString), "i1" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
      "e1" ∷ e_ptr ↦ ev ∗ "B3" ∷ r.roles ↦*{d3} c.roles ∗ "%Hj" ∷ ⌜j ≤ c.roles.length⌝ ∗
      "Hb" ∷ bc ↦* (bs ++ authUserLenRec 1 c.name ++ authUserLenRec 2 c.password ++
        (c.roles.take j).flatMap (bytesRec 3)) ∗
      "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
      $$ [i b e B3 Hb Hcap Hkp]
  · iexists 0, _, _
    simp only [List.take_zero, List.flatMap_nil, List.append_nil]
    iframe
    first
      | (ipureintro; omega)
      | (isplitr
         · ipureintro; omega
         iexact Hkp)
  wp_for HI
  by_cases hj : j < c.roles.length
  · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j r.roles.len HL3.2 (by omega)
    try simp only [decide_eq_true hc, ↓reduceIte]
    try simp only [_root_.decide_true, ↓reduceIte]
    wp_auto
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    obtain ⟨en, hen⟩ : ∃ en, c.roles[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index (V := GoString) r.roles (sint.Z (W64 (j : Int))) c.roles _ en h0) $$ [B3] as B3
    · iframe; ipureintro; rw [hsj]; exact hen
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
    ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
    wp_apply wp_AppendString $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
    ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
    wp_apply wp_ValidString
    have hv : models_lab.pbcodec.utf8Valid en = true := hm en (List.mem_of_getElem? hen)
    rw [hv]
    try wp_auto
    wp_for_post
    iframe
    iexists (j + 1), _, en
    rw [hw]
    have hlist : bs ++ authUserLenRec 1 c.name ++ authUserLenRec 2 c.password ++
          (c.roles.take (j + 1)).flatMap (bytesRec 3) =
        bs ++ authUserLenRec 1 c.name ++ authUserLenRec 2 c.password ++
          (c.roles.take j).flatMap (bytesRec 3) ++ Wire.tag 3 2 ++ Wire.FVal.payload (.len en) := by
      rw [flatMap_bytesRec_take_succ 3 c.roles j en hen]
      simp only [bytesRec, Wire.FVal.payload, List.append_assoc]
    rw [hlist]
    try simp only [hu3, hu2]
    iframe
    ipureintro; exact hj
  have hc := rangeIdx_end j r.roles.len HL3.2 (by omega) (by omega)
  simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
  have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
  try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
  have hjl : j = c.roles.length := by omega
  subst hjl
  rw [List.take_length]
  clear Hj hj hc
  try wp_auto
  -- `Options`
  wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "b" ∷ b_ptr ↦ bc ∗
      "HO" ∷ l.[authpb.User, go!"Options"] ↦{dq} r.options ∗
      "Hb" ∷ bc ↦* (bs ++ authUserLenRec 1 c.name ++ authUserLenRec 2 c.password ++
        c.roles.flatMap (bytesRec 3) ++ authUserOptRec c.options) ∗
      "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hkp" ∷ sliceKeep w8 b bc)
    at next with [m cached b HO Hb Hcap Hk] as ⟨%bc3, m, b, HO, Hb, Hcap, Hkp⟩
  · cases hcx : c.options with
    | none =>
      ihave %Hph : ⌜r.options = null⌝ $$ [Hh]
      · try rw [hcx]
        iunfold optUao at Hh; iexact Hh
      try wp_auto
      rw [Hph]
      try wp_auto
      wp_join_done
      iexists _
      simp only [authUserOptRec, List.append_nil]
      iframe
      try iexact Hk
    | some o =>
      ihave #Hx : userAddOptsRoC r.options o $$ [Hh]
      · try rw [hcx]
        iunfold optUao at Hh; iexact Hh
      ihave %Hphn : ⌜r.options ≠ null⌝ $$ [Hx]
      · iunfold userAddOptsRoC at Hx; icases Hx with ⟨%H, -⟩; ipureintro; exact H
      ihave #Hhf := authUserSubFresh_uao2 r.options c o hcx cached $$ Hsf
      have hbnd' := hbnd
      simp only [authUserSize, hcx, EtcdPb.optLenSize, Option.map] at hbnd'
      try wp_auto
      try simp only [decide_eq_false Hphn, Bool.not_false]
      try wp_auto
      wp_apply (wp_UaoSize r.options o cached cached) $$ [$Hpkg $Hx $Hhf] as %k1 ⟨%Hk1, -⟩
      have hk1 : sint.Z k1 = userAddOptsSize o := Hk1 (by cases cached <;> simp) (by omega)
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1']
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1']
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      iunfold userAddOptsRoC at Hx
      icases Hx with ⟨-, #Hhc, #Hhpb, -⟩
      iunfold userAddOptsCells at Hhc
      iunfold pbMsg at Hhpb
      icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
      wp_apply (wp_UaoAppend r.options DFrac.discard DFrac.discard hus o b2 _ cached Hphn)
        $$ [$Hhc $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, Hb, Hcap, Hk1'⟩
      ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1']
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlen : (userAddOptsEnc o).length = userAddOptsSize o := userAddOptsEnc_length _
      rw [List.length_append, hlen] at Hb3l
      have hdiff : b3.len - b2.len = k1 := by
        have h3 := Hb3l.1
        have h2 := Hb2l.1
        (clear_props_except [h2, h3, hk1, Hb2l, Hb3l, hbnd']; word)
      try rw [hdiff]
      wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_join_done
           iexists _
           rw [authUser_uint_nat_of_sint _ _ hk1]
           simp only [authUserOptRec, List.append_assoc, hu2, hu4]
           iframe
           try iexact Hk)
        | exact absurd rfl Hif
        | exact absurd hdiff Hif
  -- the unknown fields, then the result
  try wp_auto
  wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
  ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1']
  iapply HΦ
  rw [authUserEnc_recs]
  simp only [List.append_assoc]
  unfold authUserFields authUserVis authUserData
  iframe HN HW HR HO HU Hh Hb Hcap Hkp
  isplitl [B1]
  · iexists d1; iexact B1
  isplitl [B2]
  · iexists d2; iexact B2
  isplitl [B3]
  · iexists d3; iexact B3
  iexists du; iexact HUs

end proof

end EtcdGrove
end Perennial
