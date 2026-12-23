/-
The proof of `Spec/go_etcd_io/etcd/api/v3/authpb/Role__PbModelSize.lean`: `AuthRoleGetResponse`'s on an owned message
with its `Header` replaced by the byte field `Name`: `Name`'s record if not empty, then a range loop over
`KeyPermission` (`PbEncLoop.lean`'s `sizeStep`), each permission's size by its `PbModelSize(cached)` (under its witness
when cached), the running sum `permRepSize` of the permissions so far and, uncached, their witnesses collected; the
cache stored into the struct.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.authpb.Role__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32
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
variable [package_sem : go_etcd_io.etcd.api.v3.authpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

instance authRole_ite_persistent' (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem authRole_iteT (P : IProp GF) : P ⊢ if true = true then P else True := by
  simp only [↓reduceIte]; exact .rfl

theorem authRole_iteF (P : IProp GF) : ⊢ if false = true then P else True := by
  simp only [Bool.false_eq_true, ↓reduceIte]; exact true_intro

theorem authRoleSubFresh_kv (ps : List Loc) (c : AuthRoleC) (j : Nat) (p : Loc) (k : PermC)
    (hp : ps[j]? = some p) (hk : c.perm[j]? = some k) (fr : Bool) :
    (if fr then authRoleSubFresh (GF := GF) ps c else True) ⊢ (if fr then permFresh p k else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold authRoleSubFresh
    iintro #H
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => permFresh (GF := GF) a b) hp hk)
    iexact H

/-- The collected witnesses, one element more. -/
theorem authRole_permFresh_step (ps : List Loc) (ks : List PermC) (j : Nat) (p : Loc) (k : PermC) (P : Prop)
    (hp : ps[j]? = some p) (hk : ks[j]? = some k) (hP : P → permSize k < 2 ^ 63) :
    (⌜P⌝ -∗ [∗list] q;e ∈ ps.take j;ks.take j, permFresh (GF := GF) q e) -∗
      (⌜P⌝ -∗ permFresh p k) -∗
      (⌜P⌝ -∗ [∗list] q;e ∈ ps.take (j + 1);ks.take (j + 1), permFresh q e) := by
  iintro Hacc Hel %h
  ihave A := Hacc $$ %h
  ihave B := Hel $$ %h
  rw [List.take_add_one, List.take_add_one, hp, hk]
  simp only [Option.toList_some]
  iapply BigSepL2.bigSepL2_snoc.2
  iframe

theorem authRole_permRecSize_le (ks : List PermC) (j : Nat) (k : PermC) (hk : ks[j]? = some k) :
    permRecSize k ≤ permRepSize ks :=
  permRepSize_mem_le ks k (List.mem_of_getElem? hk)

theorem authRole_permRepSize_take_le (ks : List PermC) (j : Nat) : permRepSize (ks.take j) ≤ permRepSize ks := by
  unfold permRepSize
  conv => rhs; rw [← List.take_append_drop j ks]
  rw [List.map_append, List.sum_append]; omega

/-- The size before the loop: `Name`'s part. -/
abbrev authRolePre (c : AuthRoleC) : Nat := EtcdPb.lenSize c.name

theorem authRoleSize_eq (c : AuthRoleC) :
    authRoleSize c = authRolePre c + permRepSize c.perm + c.uf.length := rfl

/-- One element's size added to the running sum. -/
theorem authRole_loopStep (c : AuthRoleC) (j : Nat) (k : PermC) (hk : c.perm[j]? = some k)
    (nv kw : w64) (hn : authRoleSize c < 2 ^ 63 → sint.Z nv = (authRolePre c + permRepSize (c.perm.take j) : Nat))
    (hkw : permSize k < 2 ^ 63 → sint.Z kw = permSize k) :
    authRoleSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat kw) : Int) + kw) =
        (authRolePre c + permRepSize (c.perm.take (j + 1)) : Nat) := by
  intro hb
  have hle := authRole_permRepSize_take_le c.perm (j + 1)
  rw [permRepSize_take_succ c.perm j k hk] at hle ⊢
  have hs := authRoleSize_eq c
  have hkr : permRecSize k = 1 + varintSize (permSize k) + permSize k := rfl
  rw [hkr] at hle ⊢
  have hn' : sint.Z nv = ((authRolePre c + permRepSize (c.perm.take j) : Nat) : Int) := hn hb
  rw [sizeStep nv kw _ _ hn' (hkw (by omega)) (by omega)]
  push_cast; omega

/-- The size after the loop and the unknown fields. -/
theorem authRole_loopEnd (c : AuthRoleC) (nv : w64) (L : w64) (hL : uint.nat L = c.uf.length)
    (hn : authRoleSize c < 2 ^ 63 → sint.Z nv = (authRolePre c + permRepSize c.perm : Nat)) :
    authRoleSize c < 2 ^ 63 → sint.Z (nv + L) = authRoleSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  rw [sizeAdd nv _ _ (hn hb) (by rw [authRoleSize_eq] at hb; omega)]
  rw [authRoleSize_eq]
  push_cast; omega

/-- The size before the loop, `Name` empty or not. -/
theorem authRole_pre0 (c : AuthRoleC) (h : c.name = []) :
    sint.Z (W64 0) = (authRolePre c + permRepSize (c.perm.take 0) : Nat) := by
  simp [authRolePre, EtcdPb.lenSize, permRepSize, h]

theorem authRole_preN (c : AuthRoleC) (h : ¬ c.name = []) (L : w64) (hL : sint.Z L = c.name.length)
    (hb : authRoleSize c < 2 ^ 63) :
    sint.Z (W64 0 + W64 1 + W64 (varintSize (uint.nat L) : Int) + L) =
      (authRolePre c + permRepSize (c.perm.take 0) : Nat) := by
  rw [authRoleSize_eq] at hb
  have e : authRolePre c = 1 + varintSize c.name.length + c.name.length := by
    simp only [authRolePre, EtcdPb.lenSize, h, ↓reduceIte]
  rw [e] at hb ⊢
  rw [sizeStep (W64 0) L 0 c.name.length rfl hL (by omega)]
  simp [permRepSize]

/-- The owned call's freshness premise split: the cache's value and the sub-messages' witnesses. -/
theorem authRoleOwnPre_split (sc : w32) (ps : List Loc) (c : AuthRoleC) (cached : Bool) :
    (if cached then ⌜sc = cacheStore (authRoleSize c)⌝ ∗ authRoleSubFresh (GF := GF) ps c
      else True) ⊢
      ⌜cached = true → sc = cacheStore (authRoleSize c)⌝ ∗
        (if cached then authRoleSubFresh ps c else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem Role.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_PermissionSize : Permission.PbModelSize.spec (GF := GF) (hG := hG)) :
    Role.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c sc nm ss us ps cached
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hsf⟩ := authRoleOwnPre_split sc ps c cached $$ Hpre
  iunfold authRoleOwnP at Hown
  icases Hown with ⟨%st, Hl, #HN, #HS, #HUs, #Hks⟩
  ihave %Hnl := ownSlice_len _ _ _ $$ HN
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  iStructNamed Hl
  try (irename : ("_" ∷ True : IProp GF) => Htriv; iclear Htriv)
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl0]; wp_auto)
  rotate_left
  -- cached: the size cache (the size: the caller's premise)
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
  iintro Hclose
  inext
  iexists sc
  iframe sizeCache
  iintro sizeCache
  imod Hclose with -
  imodintro
  wp_auto
  wp_if_destruct
  · have hsc := Hsc0 rfl
    iapply HΦ
    iexists sc
    isplitl
    · unfold authRoleOwnP
      iexists st
      iframe HN HS HUs Hks
      iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro
      intro hsz
      refine ⟨?_, hsc⟩
      subst hsc
      unfold cacheStore at Hif ⊢
      split
      · rename_i hgt
        simp only [hgt, ↓reduceIte] at Hif
        exact absurd Hif (by simp)
      · rename_i hle
        simp only [hle, ↓reduceIte] at Hif
        word
    · iintro %_; iexact Hsf
  -- the size: `Name`'s, each permission's, then the unknown fields'
  -- `Name`
  all_goals wp_if_destruct
  all_goals first
    | (wp_apply wp_SizeVarint
       try wp_auto
       have hNm : ¬ c.name = [] := by
         intro h; rw [h] at Hnl; simp only [List.length_nil] at Hnl; word
       have hpre : authRoleSize c < 2 ^ 63 →
           sint.Z (W64 0 + W64 1 + W64 (varintSize (uint.nat nm.len) : Int) + nm.len) =
             (authRolePre c + permRepSize (c.perm.take 0) : Nat) :=
         fun hb => authRole_preN c hNm nm.len (by word) hb)
    | (have hNm : c.name = [] := List.eq_nil_of_length_eq_zero (by word)
       have hpre : authRoleSize c < 2 ^ 63 →
           sint.Z (W64 0) = (authRolePre c + permRepSize (c.perm.take 0) : Nat) :=
         fun _ => authRole_pre0 c hNm
       try wp_auto)
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "Hacc" ∷ (⌜authRoleSize c < 2 ^ 63⌝ -∗
          [∗list] q;e ∈ ps.take j;c.perm.take j, permFresh q e) ∗
        "%Hj" ∷ ⌜j ≤ c.perm.length⌝ ∗
        "%Hn" ∷ ⌜authRoleSize c < 2 ^ 63 →
          sint.Z nv = (authRolePre c + permRepSize (c.perm.take j) : Nat)⌝ : IProp GF) $$ [i n e]
    · iexists 0, _, _
      iframe
      isplitr
      · iintro -
        simp only [List.take_zero]
        iapply BigSepL2.bigSepL2_nil.2; itrivial
      ipureintro
      exact ⟨by omega, hpre⟩
    wp_for HI
    by_cases hj : j < c.perm.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, c.perm[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => permRoC (GF := GF) a b) hp hen $$ Hks
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps DFrac.discard p h0) as Hs
      · isplitr
        · iexact HS
        ipureintro; rw [hsj]; exact hp
      try wp_auto
      first
        | ihave #Hxf := authRoleSubFresh_kv ps _ j p en hp hen _ $$ Hsf
        | (ihave #Hsf' := Hsf
           iunfold authRoleSubFresh at Hsf'
           ihave #H' := (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => permFresh (GF := GF) a b) hp hen) $$ Hsf'
           ihave #Hxf := authRole_iteT _ $$ H')
        | ihave #Hxf := authRole_iteF (permFresh (GF := GF) p en)
      wp_apply (wp_PermissionSize p en _ _) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hkb : authRoleSize c < 2 ^ 63 → permSize en < 2 ^ 63 := by
        intro hb
        have := authRole_permRecSize_le c.perm j en hen
        rw [authRoleSize_eq] at hb
        unfold permRecSize at this; omega
      isplitl [Hacc Hkwf]
      · iapply (authRole_permFresh_step ps c.perm j p en _ hp hen hkb) $$ Hacc
        iintro %h
        first
          | (iapply Hkwf; ipureintro; first | exact ⟨rfl, hkb h⟩ | exact ⟨trivial, hkb h⟩ | exact hkb h)
          | (simp only [↓reduceIte]; iexact Hxf)
      ipureintro
      refine ⟨hj, ?_⟩
      exact authRole_loopStep c j en hen nv kw Hn
        (fun hb => by first | exact Hkw (Or.inl rfl) hb | exact Hkw (Or.inr rfl) hb | exact Hkw trivial hb | exact Hkw hb)
    · have hc := rangeIdx_end j ss.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = c.perm.length := by omega
      subst hjl
      have hpl : ps.length = c.perm.length := Hll
      have e1 : ps.take c.perm.length = ps := by rw [← hpl, List.take_length]
      have e2 : c.perm.take c.perm.length = c.perm := List.take_length
      simp only [e1, e2]
      rw [List.take_length] at Hn
      have hul : uint.nat us.len = c.uf.length := models_lab.pbcodec.uintOfSint _ _ Hul
      have key := authRole_loopEnd c nv us.len hul Hn
      try wp_auto
      wp_if_destruct
      all_goals
        first
          | obtain ⟨M, hM⟩ := w64_name_lt Hif
          | obtain ⟨M, hM⟩ := w64_name_nlt Hif
        rw [← hM] at key
        rw [← hM] at Hif ⊢
        wp_apply (wp_StoreInt32 _ _)
        iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
        iintro Hclose
        inext
        iexists _
        iframe sizeCache
        iintro sizeCache
        imod Hclose with -
        imodintro
        wp_auto
        iapply HΦ
        iexists _
        isplitl [state Name KeyPermission unknownFields sizeCache]
        · unfold authRoleOwnP
          iexists st
          iframe HN HS HUs Hks
          iapply typedPointsto_combine _ _ _ Hl0
          simp only [TypedPointsto.typedPointstoDef]
          iframe
        isplitr
        · ipureintro
          intro hsz
          exact ⟨key hsz, cacheStore_of_sum M _ _
            (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩
        · iintro %Hc
          first
            | iexact Hsf
            | (unfold authRoleSubFresh
               iapply Hacc
               ipureintro; exact Hc)

end proof

end EtcdGrove
end Perennial
