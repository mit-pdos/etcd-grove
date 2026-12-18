/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/MemberAddResponse__PbModelSize.lean`: as
`DeleteRangeResponse`'s without its varint (the `Header` by its own `PbModelSize(cached)`, under its witness
when cached), then a range loop over `Members` (as `raftpb.ConfChangeV2`'s, `PbEncLoop.lean`'s
`sizeStep`): each element's size by `Member`'s `PbModelSize(cached)` (under its witness when cached),
the running sum `memberRepSize` of the elements so far, and, uncached, their witnesses collected; the cache
stored into the level's invariant (frozen) or struct (owned).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Member__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32
public import Proof.go_etcd_io.raft.v3.PbEncLoop

@[expose] public section

-- Build speed: the unused-variables linter cost 0.6s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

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
variable [models_lab.pbcodec.Assumptions]

instance memberAddResp_ite_persistent' (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem memberAddResp_iteT (P : IProp GF) : P ⊢ if true = true then P else True := by
  simp only [↓reduceIte]; exact .rfl

theorem memberAddResp_iteF (P : IProp GF) : ⊢ if false = true then P else True := by
  simp only [Bool.false_eq_true, ↓reduceIte]; exact true_intro

/-- The parent's witness split: its own flag and its sub-messages' witnesses. -/
theorem memberAddRespFresh_split (l : Loc) (c : MemberAddRespC) (ph pm : Loc) (ss : GoSlice) (ps : List Loc)
    (fr : Bool) :
    (l.[etcdserverpb.MemberAddResponse, go!"Header"] ↦□ ph : IProp GF) -∗
      l.[etcdserverpb.MemberAddResponse, go!"Member"] ↦□ pm -∗
      l.[etcdserverpb.MemberAddResponse, go!"Members"] ↦□ ss -∗ ss ↦*□ ps -∗
      (if fr then memberAddRespFresh l c else True) -∗
      (if fr then pbFresh etcdserverpb.MemberAddResponse l c.uf (memberAddRespSize c) else True) ∗
      (if fr then memberAddRespSubFresh ph pm ps c else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - - - - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    unfold memberAddRespFresh
    iintro #HH #HM #HP #HS ⟨#Hpf, %ph', %pm', %ss', %ps', #HH', #HM', #HP', #HS', #Hsf⟩
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    ihave %em := typedPointsto_agree_wand _ _ _ _ _ $$ HM HM'
    ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
    subst e1 em e2
    ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
    subst e3
    iframe Hpf Hsf

theorem memberAddRespSubFresh_hdr (ph pm : Loc) (ps : List Loc) (h : HdrC) (om : Option MemberC) (ks : List MemberC)
    (u : List w8) (fr : Bool) :
    (if fr then memberAddRespSubFresh (GF := GF) ph pm ps ⟨some h, om, ks, u⟩ else True) ⊢
      (if fr then hdrFresh ph h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold memberAddRespSubFresh; iintro ⟨H, -, -⟩; iexact H

theorem memberAddRespSubFresh_mem (ph pm : Loc) (ps : List Loc) (oh : Option HdrC) (m : MemberC) (ks : List MemberC)
    (u : List w8) (fr : Bool) :
    (if fr then memberAddRespSubFresh (GF := GF) ph pm ps ⟨oh, some m, ks, u⟩ else True) ⊢
      (if fr then memberFresh pm m else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold memberAddRespSubFresh; iintro ⟨-, H, -⟩; iexact H

theorem memberAddRespSubFresh_kv (ph pm : Loc) (ps : List Loc) (c : MemberAddRespC) (j : Nat) (p : Loc) (k : MemberC)
    (hp : ps[j]? = some p) (hk : c.members[j]? = some k) (fr : Bool) :
    (if fr then memberAddRespSubFresh (GF := GF) ph pm ps c else True) ⊢ (if fr then memberFresh p k else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold memberAddRespSubFresh
    iintro ⟨-, -, #H⟩
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => memberFresh (GF := GF) a b) hp hk)
    iexact H

/-- The size before the loop: `Header`'s and `Member`'s parts. -/
abbrev memberAddRespPre (c : MemberAddRespC) : Nat :=
  EtcdPb.optLenSize (c.header.map hdrSize) + EtcdPb.optLenSize (c.member.map memberSize)

theorem memberAddRespSize_eq (c : MemberAddRespC) :
    memberAddRespSize c = memberAddRespPre c + memberRepSize c.members + c.uf.length := rfl

/-- One element's size added to the running sum. -/
theorem memberAddResp_loopStep (c : MemberAddRespC) (j : Nat) (k : MemberC) (hk : c.members[j]? = some k)
    (nv kw : w64) (hn : memberAddRespSize c < 2 ^ 63 → sint.Z nv = (memberAddRespPre c + memberRepSize (c.members.take j) : Nat))
    (hkw : memberSize k < 2 ^ 63 → sint.Z kw = memberSize k) :
    memberAddRespSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat kw) : Int) + kw) =
        (memberAddRespPre c + memberRepSize (c.members.take (j + 1)) : Nat) := by
  intro hb
  have hle := memberRepSize_take_le c.members (j + 1)
  rw [memberRepSize_take_succ c.members j k hk] at hle ⊢
  have hs := memberAddRespSize_eq c
  have hkr : memberRecSize k = 1 + varintSize (memberSize k) + memberSize k := rfl
  rw [hkr] at hle ⊢
  have hn' : sint.Z nv = ((memberAddRespPre c + memberRepSize (c.members.take j) : Nat) : Int) := hn hb
  rw [sizeStep nv kw _ _ hn' (hkw (by omega)) (by omega)]
  push_cast; omega

/-- The size after the loop and the unknown fields. -/
theorem memberAddResp_loopEnd (c : MemberAddRespC) (nv : w64) (L : w64) (hL : uint.nat L = c.uf.length)
    (hn : memberAddRespSize c < 2 ^ 63 → sint.Z nv = (memberAddRespPre c + memberRepSize c.members : Nat)) :
    memberAddRespSize c < 2 ^ 63 → sint.Z (nv + L) = memberAddRespSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  rw [sizeAdd nv _ _ (hn hb) (by rw [memberAddRespSize_eq] at hb; omega)]
  rw [memberAddRespSize_eq]
  push_cast; omega

/-- The size before the loop, in each of its four forms. -/
theorem memberAddResp_pre00 (u : List w8) (ks : List MemberC) :
    sint.Z (W64 0) = (memberAddRespPre ⟨none, none, ks, u⟩ + memberRepSize (ks.take 0) : Nat) := by
  simp [memberAddRespPre, EtcdPb.optLenSize, memberRepSize]

theorem memberAddResp_preH0 (h : HdrC) (u : List w8) (ks : List MemberC) (k1 : w64)
    (hk1 : sint.Z k1 = hdrSize h) (hb : memberAddRespSize ⟨some h, none, ks, u⟩ < 2 ^ 63) :
    sint.Z (W64 0 + W64 1 + W64 (varintSize (uint.nat k1) : Int) + k1) =
      (memberAddRespPre ⟨some h, none, ks, u⟩ + memberRepSize (ks.take 0) : Nat) := by
  rw [memberAddRespSize_eq] at hb
  simp only [memberAddRespPre, EtcdPb.optLenSize, Option.map_some, Option.map_none] at hb ⊢
  rw [sizeStep (W64 0) k1 0 (hdrSize h) rfl hk1 (by omega)]
  simp [memberRepSize]

theorem memberAddResp_pre0M (m : MemberC) (u : List w8) (ks : List MemberC) (km : w64)
    (hkm : sint.Z km = memberSize m) (hb : memberAddRespSize ⟨none, some m, ks, u⟩ < 2 ^ 63) :
    sint.Z (W64 0 + W64 1 + W64 (varintSize (uint.nat km) : Int) + km) =
      (memberAddRespPre ⟨none, some m, ks, u⟩ + memberRepSize (ks.take 0) : Nat) := by
  rw [memberAddRespSize_eq] at hb
  simp only [memberAddRespPre, EtcdPb.optLenSize, Option.map_some, Option.map_none] at hb ⊢
  rw [sizeStep (W64 0) km 0 (memberSize m) rfl hkm (by omega)]
  simp [memberRepSize]

theorem memberAddResp_preHM (h : HdrC) (m : MemberC) (u : List w8) (ks : List MemberC) (k1 km : w64)
    (hk1 : sint.Z k1 = hdrSize h) (hkm : sint.Z km = memberSize m)
    (hb : memberAddRespSize ⟨some h, some m, ks, u⟩ < 2 ^ 63) :
    sint.Z (W64 0 + W64 1 + W64 (varintSize (uint.nat k1) : Int) + k1 + W64 1 +
        W64 (varintSize (uint.nat km) : Int) + km) =
      (memberAddRespPre ⟨some h, some m, ks, u⟩ + memberRepSize (ks.take 0) : Nat) := by
  rw [memberAddRespSize_eq] at hb
  simp only [memberAddRespPre, EtcdPb.optLenSize, Option.map_some] at hb ⊢
  have h1 := sizeStep (W64 0) k1 0 (hdrSize h) rfl hk1 (by omega)
  rw [sizeStep _ km (0 + (1 + varintSize (hdrSize h) + hdrSize h)) (memberSize m) h1 hkm (by omega)]
  simp [memberRepSize]

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem MemberAddResponse.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_MemberSize : Member.PbModelSize.spec (GF := GF) (hG := hG)) :
    MemberAddResponse.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr hcf
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := memberAddRespRoC_cells l c $$ Hro
  iunfold memberAddRespRoC at Hro
  icases Hro with ⟨%Hl, #Hsubs, #Hpb, %Huf⟩
  iunfold memberAddRespSubs at Hsubs
  icases Hsubs with ⟨%ph, %pm, %ss, %ps, #HH, #HM, #HP, #HS, #Hh, #Hm, #Hks⟩
  ihave ⟨Hpf, #Hsf⟩ := memberAddRespFresh_split l c ph pm ss ps fr $$ HH HM HP HS Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.MemberAddResponse l c.uf (memberAddRespSize c) fr $$ Hpb Hpf
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  iunfold pbCacheInv at Hinv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached (so under the witness): the size cache, from the invariant
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.MemberAddResponse l c.uf γ sc o (memberAddRespSize c) fr $$ Ho Hset
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
  iintro Hclose2
  inext
  iexists sc
  iframe Hsc
  iintro Hsc
  imod Hclose2 with -
  imod Hclose $$ [Hst Hsc Ho] with -
  · inext; iexists st, sc, o; iframe
  imodintro
  wp_auto
  wp_if_destruct
  · iapply HΦ
    isplitr
    · ipureintro
      intro hsz
      obtain ⟨hsc, -⟩ := Hfsc (hcf rfl)
      subst hsc
      unfold cacheStore at Hif ⊢
      split
      · rename_i hgt
        simp only [hgt, ↓reduceIte] at Hif
        exact absurd Hif (by simp)
      · rename_i hle
        simp only [hle, ↓reduceIte] at Hif
        word
    · iintro %h; cases h.1
  -- the size: `Header`'s, each element's, then the unknown fields'
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨_ | h, _ | m, ks, u⟩
  all_goals simp only [optHdr, optMember] at Huf Hul Hll ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave Hhf := memberAddRespSubFresh_hdr ph pm ps _ _ _ _ fr $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_HdrSize ph _ _ fr) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, Hhfr⟩
       wp_apply wp_SizeVarint
       try wp_auto)
  -- `Member`
  all_goals first
    | (icases Hm with %Hpm
       subst Hpm
       try wp_auto)
    | (ihave %Hpmn : ⌜pm ≠ null⌝ $$ [Hm]
       · iunfold memberRoC at Hm; icases Hm with ⟨%H, -⟩; ipureintro; exact H
       ihave Hmf := memberAddRespSubFresh_mem _ pm ps _ _ _ _ fr $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hpmn, Bool.not_false]
       try wp_auto
       wp_apply (wp_MemberSize pm _ _ fr) $$ [$Hpkg $Hm $Hmf] as %km ⟨%Hkm, Hmfr⟩
       wp_apply wp_SizeVarint
       try wp_auto)
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "Hacc" ∷ (⌜rc.members = ks ∧ memberAddRespSize rc < 2 ^ 63⌝ -∗
          [∗list] q;e ∈ ps.take j;ks.take j, memberFresh q e) ∗
        "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hn" ∷ ⌜memberAddRespSize rc < 2 ^ 63 →
          sint.Z nv = (memberAddRespPre rc + memberRepSize (rc.members.take j) : Nat)⌝ : IProp GF) $$ [i n e]
    · iexists 0, _, _
      iframe
      isplitr
      · iintro -
        simp only [List.take_zero]
        iapply BigSepL2.bigSepL2_nil.2; itrivial
      ipureintro
      refine ⟨by omega, ?_⟩
      intro hb
      subst hrc
      first
        | exact memberAddResp_pre00 u ks
        | exact memberAddResp_preH0 _ u ks k1 (Hk1 (by first | exact Or.inl rfl | exact Or.inr (hcf rfl))
            (by rw [memberAddRespSize_eq] at hb; simp [memberAddRespPre, EtcdPb.optLenSize] at hb; omega)) hb
        | exact memberAddResp_pre0M _ u ks km (Hkm (by first | exact Or.inl rfl | exact Or.inr (hcf rfl))
            (by rw [memberAddRespSize_eq] at hb; simp [memberAddRespPre, EtcdPb.optLenSize] at hb; omega)) hb
        | exact memberAddResp_preHM _ _ u ks k1 km
            (Hk1 (by first | exact Or.inl rfl | exact Or.inr (hcf rfl))
              (by rw [memberAddRespSize_eq] at hb; simp [memberAddRespPre, EtcdPb.optLenSize] at hb; omega))
            (Hkm (by first | exact Or.inl rfl | exact Or.inr (hcf rfl))
              (by rw [memberAddRespSize_eq] at hb; simp [memberAddRespPre, EtcdPb.optLenSize] at hb; omega)) hb
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => memberRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxf := memberAddRespSubFresh_kv _ _ ps _ j p en hp hen fr $$ Hsf
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps DFrac.discard p h0) as Hs
      · isplitr
        · iexact HS
        ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_MemberSize p en _ fr) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hen' : rc.members[j]? = some en := by subst hrc; exact hen
      have hkb : memberAddRespSize rc < 2 ^ 63 → memberSize en < 2 ^ 63 := by
        intro hb
        have := memberRecSize_of_mem_le rc.members j en hen'
        rw [memberAddRespSize_eq] at hb
        unfold memberRecSize at this; omega
      isplitl [Hacc Hkwf]
      · iapply (memberFresh_acc_step ps ks j p en _ hp hen (fun h => hkb h.2)) $$ Hacc
        iintro %h
        first
          | (iapply Hkwf; ipureintro; first | exact ⟨rfl, hkb h.2⟩ | exact ⟨trivial, hkb h.2⟩ | exact hkb h.2)
          | (have hfr := hcf rfl; subst hfr; simp only [↓reduceIte]; iexact Hxf)
      ipureintro
      refine ⟨hj, ?_⟩
      exact memberAddResp_loopStep rc j en hen' nv kw Hn
        (fun hb => by first | exact Hkw (Or.inl rfl) hb | exact Hkw (Or.inr (hcf rfl)) hb | exact Hkw trivial hb | exact Hkw hb)
    · have hc := rangeIdx_end j ss.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = ks.length := by omega
      subst hjl
      have hpl : ps.length = ks.length := Hll
      have e1 : ps.take ks.length = ps := by rw [← hpl, List.take_length]
      have e2 : ks.take ks.length = ks := List.take_length
      simp only [e1, e2]
      have hrk : rc.members = ks := by subst hrc; rfl
      rw [hrk, List.take_length] at Hn
      have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
      have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
      have Hn' : memberAddRespSize rc < 2 ^ 63 → sint.Z nv = (memberAddRespPre rc + memberRepSize rc.members : Nat) := by
        rw [hrk]; exact Hn
      have key := memberAddResp_loopEnd rc nv us.len hul' Hn'
      try wp_auto
      wp_if_destruct
      all_goals
        first
          | obtain ⟨M, hM⟩ := w64_name_lt Hif
          | obtain ⟨M, hM⟩ := w64_name_nlt Hif
        rw [← hM] at key
        rw [← hM] at Hif ⊢
        subst hrc
        wp_apply (wp_StoreInt32 _ _)
        iinv Hinv with >Hi Hclose
        all_goals (try (show (_ : CoPset) ⊆ _; first | solve_ndisj | simp | trace_state))
        icases Hi with ⟨%st', %sc', %o', Hst, Hsc, Ho⟩
        iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
        iintro Hclose2
        inext
        iexists sc'
        iframe Hsc
        iintro Hsc
        imod Hclose2 with -
        imod pbCacheSt_store_set etcdserverpb.MemberAddResponse l _ γ sc' o' _ _
            (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
              (key hsz)) $$ Ho Hcells with ⟨%o'', Ho, Hrf⟩
        imod Hclose $$ [Hst Hsc Ho] with -
        · inext; iexists st', _, o''; iframe
        imodintro
        wp_auto
        iapply HΦ
        isplitr
        · ipureintro; exact key
        · iintro %Hc
          first
            | (exfalso; revert Hc; simp; done)
            | (unfold memberAddRespFresh
               isplitl [Hrf]
               · unfold pbFresh pbCacheInv
                 iexists γ
                 iframe Hinv
                 iapply Hrf
                 ipureintro; exact Hc.2
               iexists _, _, _, _
               iframe HH HM HP HS
               unfold memberAddRespSubFresh
               simp only
               have hbd := Hc.2
               rw [memberAddRespSize_eq] at hbd
               simp only [memberAddRespPre, EtcdPb.optLenSize, Option.map] at hbd
               first
                 | (isplitl [Hhfr]
                    · iapply Hhfr
                      ipureintro
                      first | exact ⟨rfl, by omega⟩ | exact ⟨trivial, by omega⟩ | omega)
                 | (isplitr
                    · itrivial)
               first
                 | (isplitl [Hmfr]
                    · iapply Hmfr
                      ipureintro
                      first | exact ⟨rfl, by omega⟩ | exact ⟨trivial, by omega⟩ | omega)
                 | (isplitr
                    · itrivial)
               iapply Hacc
               ipureintro; first | exact ⟨rfl, Hc.2⟩ | exact ⟨trivial, Hc.2⟩ | exact Hc.2)

/-- The owned call's freshness premise split: the cache's value and the sub-messages' witnesses. -/
theorem memberAddRespOwnPre_split (sc : w32) (ph pm : Loc) (ps : List Loc) (c : MemberAddRespC) (cached : Bool) :
    (if cached then ⌜sc = cacheStore (memberAddRespSize c)⌝ ∗ memberAddRespSubFresh (GF := GF) ph pm ps c
      else True) ⊢
      ⌜cached = true → sc = cacheStore (memberAddRespSize c)⌝ ∗
        (if cached then memberAddRespSubFresh ph pm ps c else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option maxHeartbeats 400000000 in
theorem MemberAddResponse.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_MemberSize : Member.PbModelSize.spec (GF := GF) (hG := hG)) :
    MemberAddResponse.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc ph pm ss ps cached
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hsf⟩ := memberAddRespOwnPre_split sc ph pm ps c cached $$ Hpre
  iunfold memberAddRespOwnP at Hown
  icases Hown with ⟨%sv, Hl, %Hv, #Hh, #Hm, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
  obtain ⟨hph, hpm, hss, hsc, Huf⟩ := Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases sv with ⟨st, PH, PM, SS, us, S⟩
  simp only at hph hpm hss hsc Hul ⊢
  subst PH PM SS S
  iStructNamed Hl
  irename : ("_" ∷ True : IProp GF) => Htriv
  iclear Htriv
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
    · unfold memberAddRespOwnP
      iexists (etcdserverpb.MemberAddResponse.mk st ph pm ss us _)
      isplitl [state Header Member Members unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
      iframe Hh Hm Hks
      isplitl [HS]
      · iexists ds; iexact HS
      iexists du; iexact HUs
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
  -- the size: `Header`'s, each element's, then the unknown fields'
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨_ | h, _ | m, ks, u⟩
  all_goals simp only [optHdr, optMember] at Huf Hul Hll ⊢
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
       first
         | ihave #Hhf := memberAddRespSubFresh_hdr ph pm ps _ _ _ _ _ $$ Hsf
         | (ihave #Hsf0 := Hsf
            iunfold memberAddRespSubFresh at Hsf0
            icases Hsf0 with ⟨#H, -, -⟩
            ihave #Hhf := memberAddResp_iteT _ $$ H)
         | ihave #Hhf := memberAddResp_iteF (hdrFresh (GF := GF) ph h)
       wp_apply (wp_HdrSize ph h _ _) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, Hhfr⟩
       wp_apply wp_SizeVarint
       try wp_auto)
  -- `Member`
  all_goals first
    | (icases Hm with %Hpm
       subst Hpm
       try wp_auto)
    | (ihave %Hpmn : ⌜pm ≠ null⌝ $$ [Hm]
       · iunfold memberRoC at Hm; icases Hm with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hpmn, Bool.not_false]
       try wp_auto
       first
         | ihave #Hmf := memberAddRespSubFresh_mem _ pm ps _ _ _ _ _ $$ Hsf
         | (ihave #Hsf0 := Hsf
            iunfold memberAddRespSubFresh at Hsf0
            icases Hsf0 with ⟨-, #H, -⟩
            ihave #Hmf := memberAddResp_iteT _ $$ H)
         | ihave #Hmf := memberAddResp_iteF (memberFresh (GF := GF) pm m)
       wp_apply (wp_MemberSize pm m _ _) $$ [$Hpkg $Hm $Hmf] as %km ⟨%Hkm, Hmfr⟩
       wp_apply wp_SizeVarint
       try wp_auto)
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗
        "Hacc" ∷ (⌜rc.members = ks ∧ memberAddRespSize rc < 2 ^ 63⌝ -∗
          [∗list] q;e ∈ ps.take j;ks.take j, memberFresh q e) ∗
        "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hn" ∷ ⌜memberAddRespSize rc < 2 ^ 63 →
          sint.Z nv = (memberAddRespPre rc + memberRepSize (rc.members.take j) : Nat)⌝ : IProp GF) $$ [i n e HS]
    · iexists 0, _, _
      iframe
      isplitr
      · iintro -
        simp only [List.take_zero]
        iapply BigSepL2.bigSepL2_nil.2; itrivial
      ipureintro
      refine ⟨by omega, ?_⟩
      intro hb
      subst hrc
      first
        | exact memberAddResp_pre00 u ks
        | exact memberAddResp_preH0 _ u ks k1 (Hk1 (by first | exact Or.inl rfl | exact Or.inr rfl)
            (by rw [memberAddRespSize_eq] at hb; simp [memberAddRespPre, EtcdPb.optLenSize] at hb; omega)) hb
        | exact memberAddResp_pre0M _ u ks km (Hkm (by first | exact Or.inl rfl | exact Or.inr rfl)
            (by rw [memberAddRespSize_eq] at hb; simp [memberAddRespPre, EtcdPb.optLenSize] at hb; omega)) hb
        | exact memberAddResp_preHM _ _ u ks k1 km
            (Hk1 (by first | exact Or.inl rfl | exact Or.inr rfl)
              (by rw [memberAddRespSize_eq] at hb; simp [memberAddRespPre, EtcdPb.optLenSize] at hb; omega))
            (Hkm (by first | exact Or.inl rfl | exact Or.inr rfl)
              (by rw [memberAddRespSize_eq] at hb; simp [memberAddRespPre, EtcdPb.optLenSize] at hb; omega)) hb
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => memberRoC (GF := GF) a b) hp hen $$ Hks
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      first
        | ihave #Hxf := memberAddRespSubFresh_kv _ _ ps _ j p en hp hen _ $$ Hsf
        | (ihave #Hsf' := Hsf
           iunfold memberAddRespSubFresh at Hsf'
           icases Hsf' with ⟨-, -, #H⟩
           ihave #H' := (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => memberFresh (GF := GF) a b) hp hen) $$ H
           ihave #Hxf := memberAddResp_iteT _ $$ H')
        | ihave #Hxf := memberAddResp_iteF (memberFresh (GF := GF) p en)
      wp_apply (wp_MemberSize p en _ _) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hen' : rc.members[j]? = some en := by subst hrc; exact hen
      have hkb : memberAddRespSize rc < 2 ^ 63 → memberSize en < 2 ^ 63 := by
        intro hb
        have := memberRecSize_of_mem_le rc.members j en hen'
        rw [memberAddRespSize_eq] at hb
        unfold memberRecSize at this; omega
      isplitl [Hacc Hkwf]
      · iapply (memberFresh_acc_step ps ks j p en _ hp hen (fun h => hkb h.2)) $$ Hacc
        iintro %h
        first
          | (iapply Hkwf; ipureintro; first | exact ⟨rfl, hkb h.2⟩ | exact ⟨trivial, hkb h.2⟩ | exact hkb h.2)
          | (simp only [↓reduceIte]; iexact Hxf)
      ipureintro
      refine ⟨hj, ?_⟩
      exact memberAddResp_loopStep rc j en hen' nv kw Hn
        (fun hb => by first | exact Hkw (Or.inl rfl) hb | exact Hkw (Or.inr rfl) hb | exact Hkw trivial hb | exact Hkw hb)
    · have hc := rangeIdx_end j ss.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = ks.length := by omega
      subst hjl
      have hpl : ps.length = ks.length := Hll
      have e1 : ps.take ks.length = ps := by rw [← hpl, List.take_length]
      have e2 : ks.take ks.length = ks := List.take_length
      simp only [e1, e2]
      have hrk : rc.members = ks := by subst hrc; rfl
      rw [hrk, List.take_length] at Hn
      have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
      have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
      have Hn' : memberAddRespSize rc < 2 ^ 63 → sint.Z nv = (memberAddRespPre rc + memberRepSize rc.members : Nat) := by
        rw [hrk]; exact Hn
      have key := memberAddResp_loopEnd rc nv us.len hul' Hn'
      try wp_auto
      wp_if_destruct
      all_goals
        first
          | obtain ⟨M, hM⟩ := w64_name_lt Hif
          | obtain ⟨M, hM⟩ := w64_name_nlt Hif
        rw [← hM] at key
        rw [← hM] at Hif ⊢
        subst hrc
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
        isplitl [state Header Member Members unknownFields sizeCache HUs HS]
        · unfold memberAddRespOwnP
          iexists (etcdserverpb.MemberAddResponse.mk st _ _ _ us _)
          isplitl [state Header Member Members unknownFields sizeCache]
          · iapply typedPointsto_combine _ _ _ Hl0
            simp only [TypedPointsto.typedPointstoDef]
            iframe
          isplitr
          · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
          simp only [optHdr, optMember]
          try iframe #
          isplitl [HS]
          · iexists ds; iexact HS
          iexists du; iexact HUs
        isplitr
        · ipureintro
          intro hsz
          exact ⟨key hsz, cacheStore_of_sum M _ _
            (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩
        · iintro %Hc
          first
            | iexact Hsf
            | (unfold memberAddRespSubFresh
               simp only
               have hbd := Hc
               rw [memberAddRespSize_eq] at hbd
               simp only [memberAddRespPre, EtcdPb.optLenSize, Option.map] at hbd
               first
                 | (isplitl [Hhfr]
                    · iapply Hhfr
                      ipureintro
                      first | exact ⟨rfl, by omega⟩ | omega)
                 | (isplitr
                    · itrivial)
               first
                 | (isplitl [Hmfr]
                    · iapply Hmfr
                      ipureintro
                      first | exact ⟨rfl, by omega⟩ | omega)
                 | (isplitr
                    · itrivial)
               iapply Hacc
               ipureintro; first | exact ⟨rfl, Hc⟩ | exact ⟨trivial, Hc⟩ | exact Hc)

end proof

end EtcdGrove
end Perennial
