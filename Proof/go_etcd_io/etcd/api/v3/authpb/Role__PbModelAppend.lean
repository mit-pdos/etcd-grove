/-
The proof of `Spec/go_etcd_io/etcd/api/v3/authpb/Role__PbModelAppend.lean`: `Name`'s record if not empty, then a range
loop over `KeyPermission` as `AuthRoleGetResponse`'s: each permission's tag, its size (its `PbModelSize(cached)`, under
its witness when cached: so exact) and its encoding (its `PbModelAppend`), whose length is that size, so the size
check passes; then the unknown fields; `authRoleEnc_unfold`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.authpb.Role__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Spec.models_lab.pbcodec.AppendBytes
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Spec.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelAppend
public import Proof.go_etcd_io.raft.v3.PbEncLoop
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
variable [package_sem : go_etcd_io.etcd.api.v3.authpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

theorem authRoleSubFresh_kv2 (ps : List Loc) (c : AuthRoleC) (j : Nat) (p : Loc) (k : PermC)
    (hp : ps[j]? = some p) (hk : c.perm[j]? = some k) (fr : Bool) :
    (if fr then authRoleSubFresh (GF := GF) ps c else True) ⊢ (if fr then permFresh p k else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold authRoleSubFresh
    iintro #H
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => permFresh (GF := GF) a b) hp hk)
    iexact H

instance authRole_ite_persistent2 (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem authRole_uint_nat_of_sint (X : w64) (n : Nat) (h : sint.Z X = n) : uint.nat X = n := by word

/-- `Name`'s bytes. -/
def authRoleNamePart (nm : List w8) : List w8 :=
  if nm = [] then [] else Wire.tag 1 2 ++ (varintEnc nm.length ++ nm)

theorem authRoleNamePart_ne (nm : List w8) (h : ¬ nm = []) :
    authRoleNamePart nm = Wire.tag 1 2 ++ (Wire.FVal.len nm).payload := by
  simp [authRoleNamePart, h, Wire.FVal.payload]

theorem authRoleEnc_parts (c : AuthRoleC) :
    authRoleEnc c = authRoleNamePart c.name ++
      c.perm.flatMap (permRec 2) ++ c.uf := by
  rw [authRoleEnc_unfold]; rfl

theorem authRole_permRecSize_bound (c : AuthRoleC) (j : Nat) (k : PermC) (hk : c.perm[j]? = some k) (n : Nat)
    (hb : n + authRoleSize c < 2 ^ 48) : permSize k < 2 ^ 48 := by
  have := permRepSize_mem_le c.perm k (List.mem_of_getElem? hk)
  unfold permRecSize at this
  unfold authRoleSize at hb
  omega

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem Role.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendBytes : models_lab.pbcodec.AppendBytes.spec (GF := GF) (hG := hG))
    (wp_PermissionSize : Permission.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_PermissionAppend : Permission.PbModelAppend.spec (GF := GF) (hG := hG)) :
    Role.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq dn ds du nm ss us ps c b bs cached Hl hbnd
  wp_start as ⟨HF, HN, HP, HS, #Hks, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hnl := ownSlice_len _ _ _ $$ HN
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  -- `Name`
  wp_if_destruct
  all_goals first
    | (have hNm : ¬ c.name = [] := by
         intro h; rw [h] at Hnl; simp only [List.length_nil] at Hnl; word
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendBytes $$ [$Hb $Hcap $HN] as %b2 ⟨Hb, Hcap, HN, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave Hb : (b2 ↦* (bs ++ authRoleNamePart c.name) : IProp GF) $$ [Hb]
       · rw [authRoleNamePart_ne _ hNm, ← List.append_assoc]; iexact Hb
       try wp_auto)
    | (have hNm : c.name = [] := List.eq_nil_of_length_eq_zero (by word)
       ihave Hb : (b ↦* (bs ++ authRoleNamePart c.name) : IProp GF) $$ [Hb]
       · simp only [authRoleNamePart, hNm, ↓reduceIte, List.append_nil]; iexact Hb
       try wp_auto)
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗ "%Hj" ∷ ⌜j ≤ c.perm.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ authRoleNamePart c.name ++
          (c.perm.take j).flatMap (permRec 2)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e HS Hb Hcap Hkp]
    · iexists 0, _, _
      simp only [List.take_zero, List.flatMap_nil, List.append_nil]
      iframe
      first
        | (ipureintro; omega)
        | (isplitr
           · ipureintro; omega
           iexact Hkp)
    wp_for HI
    by_cases hj : j < c.perm.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, c.perm[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      have hkb : permSize en < 2 ^ 48 := authRole_permRecSize_bound c j en hen bs.length hbnd
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => permRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxf := authRoleSubFresh_kv2 ps c j p en hp hen cached $$ Hsf
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_PermissionSize p en cached cached) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, -⟩
      have hkw : sint.Z kw = permSize en := Hkw (by cases cached <;> simp) (by omega)
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      ihave #Hx2 := Hx
      iunfold permRoC at Hx2
      icases Hx2 with ⟨%Hpn, #Hkc, #Hkpb, -⟩
      iunfold permCells at Hkc
      icases Hkc with ⟨%ks2, %ks3, #Hkf, #HkB2, #HkB3⟩
      iunfold pbMsg at Hkpb
      icases Hkpb with ⟨-, ⟨%kus, #HkU, #HkUs⟩, -⟩
      wp_apply (wp_PermissionAppend p DFrac.discard DFrac.discard DFrac.discard DFrac.discard ks2 ks3 kus en b2 _
          cached Hpn)
        $$ [$Hkf $HkB2 $HkB3 $HkU $HkUs $Hb $Hcap] as %b3 ⟨-, -, -, -, -, Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlen : (permEnc en).length = permSize en := permEnc_length _
      simp only [List.length_append, hlen] at Hb2l Hb3l
      rw [authRole_uint_nat_of_sint _ _ hkw]
      wp_if_destruct
      rotate_left
      · (exfalso; (clear_props_except? [Hwf, hc, h0, hkb, hkw, hlen, Hb2l, Hb3l, Hif, Hbl, hbnd]; word))
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      have hlist : bs ++ authRoleNamePart c.name ++
            (c.perm.take (j + 1)).flatMap (permRec 2) =
          bs ++ authRoleNamePart c.name ++
            (c.perm.take j).flatMap (permRec 2) ++ Wire.tag 2 2 ++ varintEnc (permSize en) ++ permEnc en := by
        rw [flatMap_permRec_take_succ 2 c.perm j en hen]
        simp only [permRec, List.append_assoc]
      rw [hlist]
      iframe
      ipureintro; exact hj
    · have hc := rangeIdx_end j ss.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = c.perm.length := by omega
      subst hjl
      rw [List.take_length]
      try wp_auto
      -- the unknown fields, then the result
      wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
      ihave Hk := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hk $Hk1']
      try wp_auto
      iapply HΦ
      rw [authRoleEnc_parts]
      simp only [List.append_assoc]
      iframe

end proof

end EtcdGrove
end Perennial
