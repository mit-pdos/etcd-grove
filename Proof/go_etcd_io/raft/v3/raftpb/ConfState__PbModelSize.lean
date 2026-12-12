/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/ConfState__PbModelSize.lean`: cached, the size cache is loaded
from the conf state's `protobuf` invariant (`pbMsg`; the caller's witness's invariant, `pbFresh_opt`, if it
holds one, whose flag says the cache holds the size) and, if above 0, returned less one; otherwise each
element of the four lists adds its tag and varint (a loop each, whose invariant is the sum so far, claimed
under the size bound), `AutoLeave` its tag and varint, then the unknown fields' length: `csSize`; the cache
is stored into the invariant, which keeps the flag's claim (the fields at `dq` agree with any carrier,
`csFieldsAt_agree`) and, when the conf state is frozen, sets it (`pbCacheSt_store`). As
`ConfChangeSingle`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Spec.models_lab.pbcodec.EncodeBool
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32
public import Proof.go_etcd_io.raft.v3.PbCsOwn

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
variable [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 4000000 in
theorem raftpb.ConfState.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    raftpb.ConfState.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l dq c al cached fr
  obtain ⟨Q, hQ⟩ : ∃ Q : Prop, Q = True := ⟨_, rfl⟩
  have hq0 : Q := by rw [hQ]; trivial
  wp_start as ⟨Hm, Hfr⟩
  iunfold csPtsCC at Hm
  icases Hm with ⟨%sv, %sl, %so, %sn, %pa, %Hl, HV, Hv, HL, Hl2, HO, Ho, HN, Hn2, HA, #HAc, %Hal, #Hpb⟩
  -- the invariant this call uses: the caller's witness's, if it holds one, else the conf state's own
  iunfold csFresh at Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt raftpb.ConfState l c.uf (csSize c) fr $$ Hpb Hfr
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨-, ⟨%us, #HU, #HUs⟩, %Huf⟩
  iunfold pbCacheInv at Hinv
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached: the size cache, from the invariant (the size, for a caller holding the witness)
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Hg⟩
  ihave ⟨Hg, %Hfsc⟩ := pbCacheSt_opt raftpb.ConfState l c.uf γ sc o (csSize c) fr $$ Hg Hset
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
  iintro Hclose2
  inext
  iexists sc
  iframe Hsc
  iintro Hsc
  imod Hclose2 with -
  imod Hclose $$ [Hst Hsc Hg] with -
  · inext; iexists st, sc, o; iframe
  imodintro
  wp_auto
  wp_if_destruct
  · iapply HΦ
    isplitl
    · iapply (csPtsCC_fold l dq c al sv sl so sn pa Hl Hal) $$ HV Hv HL Hl2 HO Ho HN Hn2 HA HAc Hpb
    isplitr
    · ipureintro
      intro h hsz
      have hfr : fr = true := by
        rcases h with h | h
        · cases h
        · exact h
      obtain ⟨hsc, -⟩ := Hfsc hfr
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
  -- the size, list by list (both the uncached call and a cached one whose cache is 0)
  all_goals have Hn0 : Q → csSize c < 2 ^ 63 → sint.Z (W64 0) = ((0 : Nat) : Int) := fun _ _ => rfl
  -- `voters`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : w64), "i1" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e1" ∷ e_ptr ↦ ev ∗ "Hv" ∷ sv ↦*{dq} c.voters ∗ "%Hj" ∷ ⌜j ≤ c.voters.length⌝ ∗
        "%Hn" ∷ ⌜Q → csSize c < 2 ^ 63 →
          sint.Z nv = ((0 : Nat) : Int) + repW64Size (c.voters.take j)⌝ : IProp GF) $$ [i n e Hv]
    · iexists 0, _, _
      iframe
      ipureintro
      refine ⟨by omega, ?_⟩
      intro hq hb
      rw [List.take_zero, show repW64Size [] = 0 from rfl]
      first | (simp; done) | (rw [Hn0 hq hb]; push_cast; omega)
    wp_for HI
    ihave %Hsl := ownSlice_len _ _ _ $$ Hv
    by_cases hj : j < c.voters.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j sv.len Hsl.2 (by omega)
      simp only [decide_eq_true hc]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, c.voters[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := w64) sv (sint.Z (W64 (j : Int))) c.voters dq x h0) $$ [Hv] as Hv
      · iframe; ipureintro; rw [hsj]; exact hx
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, x
      rw [hw]
      iframe
      ipureintro
      refine ⟨hj, ?_⟩
      intro hq hb
      have hle := repW64Size_take_le c.voters (j + 1)
      rw [repW64Size_take_succ c.voters j x hx] at hle ⊢
      have hn := Hn hq hb
      have hcs : csSize c = repW64Size c.voters + repW64Size c.learners + repW64Size c.votersOutgoing +
          repW64Size c.learnersNext + optBoolSize c.autoLeave + c.uf.length := rfl
      rw [sizeStep1 nv x ((0 : Nat) + repW64Size (c.voters.take j)) (by rw [hn]; push_cast; rfl)
        (by omega)]
      push_cast; omega
    have hc := rangeIdx_end j sv.len Hsl.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl := rangeIdx_eq j c.voters.length Hj hj
    subst hjl
    rw [List.take_length] at Hn
    clear Hsl hj hc
    have Hn0 := Hn
    clear Hn Hj
    try wp_auto
  -- `learners`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : w64), "i2" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e2" ∷ e_ptr ↦ ev ∗ "Hl2" ∷ sl ↦*{dq} c.learners ∗ "%Hj" ∷ ⌜j ≤ c.learners.length⌝ ∗
        "%Hn" ∷ ⌜Q → csSize c < 2 ^ 63 →
          sint.Z nv = ((repW64Size c.voters : Nat) : Int) + repW64Size (c.learners.take j)⌝ : IProp GF) $$ [i n e Hl2]
    · iexists 0, _, _
      iframe
      ipureintro
      refine ⟨by omega, ?_⟩
      intro hq hb
      rw [List.take_zero, show repW64Size [] = 0 from rfl]
      first | (simp; done) | (rw [Hn0 hq hb]; push_cast; omega)
    wp_for HI
    ihave %Hsl := ownSlice_len _ _ _ $$ Hl2
    by_cases hj : j < c.learners.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j sl.len Hsl.2 (by omega)
      simp only [decide_eq_true hc]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, c.learners[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := w64) sl (sint.Z (W64 (j : Int))) c.learners dq x h0) $$ [Hl2] as Hl2
      · iframe; ipureintro; rw [hsj]; exact hx
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, x
      rw [hw]
      iframe
      ipureintro
      refine ⟨hj, ?_⟩
      intro hq hb
      have hle := repW64Size_take_le c.learners (j + 1)
      rw [repW64Size_take_succ c.learners j x hx] at hle ⊢
      have hn := Hn hq hb
      have hcs : csSize c = repW64Size c.voters + repW64Size c.learners + repW64Size c.votersOutgoing +
          repW64Size c.learnersNext + optBoolSize c.autoLeave + c.uf.length := rfl
      rw [sizeStep1 nv x ((repW64Size c.voters : Nat) + repW64Size (c.learners.take j)) (by rw [hn]; push_cast; rfl)
        (by omega)]
      push_cast; omega
    have hc := rangeIdx_end j sl.len Hsl.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl := rangeIdx_eq j c.learners.length Hj hj
    subst hjl
    rw [List.take_length] at Hn
    clear Hsl hj hc
    have Hn0 := Hn
    clear Hn Hj
    try wp_auto
  -- `votersOutgoing`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : w64), "i3" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e3" ∷ e_ptr ↦ ev ∗ "Ho" ∷ so ↦*{dq} c.votersOutgoing ∗ "%Hj" ∷ ⌜j ≤ c.votersOutgoing.length⌝ ∗
        "%Hn" ∷ ⌜Q → csSize c < 2 ^ 63 →
          sint.Z nv = ((repW64Size c.voters + repW64Size c.learners : Nat) : Int) + repW64Size (c.votersOutgoing.take j)⌝ : IProp GF) $$ [i n e Ho]
    · iexists 0, _, _
      iframe
      ipureintro
      refine ⟨by omega, ?_⟩
      intro hq hb
      rw [List.take_zero, show repW64Size [] = 0 from rfl]
      first | (simp; done) | (rw [Hn0 hq hb]; push_cast; omega)
    wp_for HI
    ihave %Hsl := ownSlice_len _ _ _ $$ Ho
    by_cases hj : j < c.votersOutgoing.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j so.len Hsl.2 (by omega)
      simp only [decide_eq_true hc]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, c.votersOutgoing[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := w64) so (sint.Z (W64 (j : Int))) c.votersOutgoing dq x h0) $$ [Ho] as Ho
      · iframe; ipureintro; rw [hsj]; exact hx
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, x
      rw [hw]
      iframe
      ipureintro
      refine ⟨hj, ?_⟩
      intro hq hb
      have hle := repW64Size_take_le c.votersOutgoing (j + 1)
      rw [repW64Size_take_succ c.votersOutgoing j x hx] at hle ⊢
      have hn := Hn hq hb
      have hcs : csSize c = repW64Size c.voters + repW64Size c.learners + repW64Size c.votersOutgoing +
          repW64Size c.learnersNext + optBoolSize c.autoLeave + c.uf.length := rfl
      rw [sizeStep1 nv x ((repW64Size c.voters + repW64Size c.learners : Nat) + repW64Size (c.votersOutgoing.take j)) (by rw [hn]; push_cast; rfl)
        (by omega)]
      push_cast; omega
    have hc := rangeIdx_end j so.len Hsl.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl := rangeIdx_eq j c.votersOutgoing.length Hj hj
    subst hjl
    rw [List.take_length] at Hn
    clear Hsl hj hc
    have Hn0 := Hn
    clear Hn Hj
    try wp_auto
  -- `learnersNext`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : w64), "i4" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e4" ∷ e_ptr ↦ ev ∗ "Hn2" ∷ sn ↦*{dq} c.learnersNext ∗ "%Hj" ∷ ⌜j ≤ c.learnersNext.length⌝ ∗
        "%Hn" ∷ ⌜Q → csSize c < 2 ^ 63 →
          sint.Z nv = ((repW64Size c.voters + repW64Size c.learners + repW64Size c.votersOutgoing : Nat) : Int) + repW64Size (c.learnersNext.take j)⌝ : IProp GF) $$ [i n e Hn2]
    · iexists 0, _, _
      iframe
      ipureintro
      refine ⟨by omega, ?_⟩
      intro hq hb
      rw [List.take_zero, show repW64Size [] = 0 from rfl]
      first | (simp; done) | (rw [Hn0 hq hb]; push_cast; omega)
    wp_for HI
    ihave %Hsl := ownSlice_len _ _ _ $$ Hn2
    by_cases hj : j < c.learnersNext.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j sn.len Hsl.2 (by omega)
      simp only [decide_eq_true hc]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, c.learnersNext[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := w64) sn (sint.Z (W64 (j : Int))) c.learnersNext dq x h0) $$ [Hn2] as Hn2
      · iframe; ipureintro; rw [hsj]; exact hx
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, x
      rw [hw]
      iframe
      ipureintro
      refine ⟨hj, ?_⟩
      intro hq hb
      have hle := repW64Size_take_le c.learnersNext (j + 1)
      rw [repW64Size_take_succ c.learnersNext j x hx] at hle ⊢
      have hn := Hn hq hb
      have hcs : csSize c = repW64Size c.voters + repW64Size c.learners + repW64Size c.votersOutgoing +
          repW64Size c.learnersNext + optBoolSize c.autoLeave + c.uf.length := rfl
      rw [sizeStep1 nv x ((repW64Size c.voters + repW64Size c.learners + repW64Size c.votersOutgoing : Nat) + repW64Size (c.learnersNext.take j)) (by rw [hn]; push_cast; rfl)
        (by omega)]
      push_cast; omega
    have hc := rangeIdx_end j sn.len Hsl.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl := rangeIdx_eq j c.learnersNext.length Hj hj
    subst hjl
    rw [List.take_length] at Hn
    clear Hsl hj hc
    have Hn0 := Hn
    clear Hn Hj
    try wp_auto
  -- `AutoLeave`
  all_goals rcases hal : c.autoLeave with _ | bl
  all_goals ihave #HAc' := HAc
  all_goals (iunfold optCell at HAc'; try simp only [hal])
  all_goals first
    | (icases HAc' with %Hpa; subst Hpa; wp_auto)
    | (ihave %Hpa := typedPointsto_not_null pa _ _ $$ HAc'
       simp only [decide_eq_false Hpa, Bool.not_false]
       wp_auto
       wp_apply wp_EncodeBool
       wp_apply wp_SizeVarint)
  all_goals ihave %Hul := ownSlice_len _ _ _ $$ HUs
  -- the cache stored (into the invariant, which keeps the flag's claim, and sets it when the conf state
  -- is frozen), the size returned
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    -- the size computed: `csSize`, list by list, when it fits an `int`
    have key : csSize c < 2 ^ 63 → sint.Z M = csSize c := by
      intro hsz
      have hn := Hn0 hq0 hsz
      subst hM
      try clear Hif
      have hcs : csSize c = repW64Size c.voters + repW64Size c.learners + repW64Size c.votersOutgoing +
          repW64Size c.learnersNext + optBoolSize c.autoLeave + c.uf.length := rfl
      rw [hal] at hcs
      simp only [optBoolSize] at hcs
      rw [hcs] at hsz ⊢
      rw [models_lab.pbcodec.w64OfNat us.len c.uf.length (models_lab.pbcodec.uintOfSint _ _ Hul)]
      first
        | (rw [sizeAdd nv _ c.uf.length (by rw [hn]; push_cast; rfl) (by omega)]; push_cast; omega)
        | (rw [sizeAdd _ (repW64Size c.voters + repW64Size c.learners + repW64Size c.votersOutgoing +
              repW64Size c.learnersNext + 2) c.uf.length
              (sizeStepBool nv _ bl (by rw [hn]; push_cast; rfl) (by omega)) (by omega)]
           push_cast; omega)
    rw [← hM] at Hif ⊢
    first
      | (ihave #HAc2 : optCell pa c.autoLeave $$ []
         · rw [hal]; iexact HAc
         ihave HR : csFieldsAt l dq sv sl so sn pa c $$ [HV Hv HL Hl2 HO Ho HN Hn2 HA]
         · unfold csFieldsAt
           iframe HV Hv HL Hl2 HO Ho HN Hn2 HA HAc2
           iexists us
           iframe HU HUs)
      | (ihave #HAc2 : optCell null c.autoLeave $$ []
         · rw [hal]; iexact HAc
         ihave HR : csFieldsAt l dq sv sl so sn null c $$ [HV Hv HL Hl2 HO Ho HN Hn2 HA]
         · unfold csFieldsAt
           iframe HV Hv HL Hl2 HO Ho HN Hn2 HA HAc2
           iexists us
           iframe HU HUs)
    wp_apply (wp_StoreInt32 _ _)
    iinv Hinv with >Hi Hclose
    try (exact CoPset.subseteq_top)
    icases Hi with ⟨%st', %sc', %o', Hst, Hsc, Hg⟩
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
    iintro Hclose2
    inext
    iexists sc'
    iframe Hsc
    iintro Hsc
    imod Hclose2 with -
    imod pbCacheSt_store raftpb.ConfState l _ γ sc' o' _ _
        (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
          (key hsz))
        _ (csFieldsAt_agree l dq _ _ _ _ _ c) (dq = DFrac.discard)
        (fun h => by subst h; exact csFieldsAt_cells l _ _ _ _ _ c) $$ Hg HR with ⟨⟨%o'', Hg⟩, HR, Hrf⟩
    imod Hclose $$ [Hst Hsc Hg] with -
    · inext; iexists st', _, o''; iframe
    imodintro
    wp_auto
    iunfold csFieldsAt at HR
    icases HR with ⟨HV, Hv, HL, Hl2, HO, Ho, HN, Hn2, HA, -, -⟩
    iapply HΦ
    isplitl [HV Hv HL Hl2 HO Ho HN Hn2 HA]
    · iapply (csPtsCC_fold l dq c al sv sl so sn _ Hl Hal) $$ HV Hv HL Hl2 HO Ho HN Hn2 HA HAc2 Hpb
    isplitr
    · ipureintro
      intro _ hsz
      exact key hsz
    · iintro %Hc
      unfold csFresh pbFresh pbCacheInv
      iexists γ
      iframe Hinv
      iapply Hrf
      ipureintro; exact ⟨Hc.2.1, Hc.2.2⟩

set_option maxHeartbeats 4000000 in
/-- **On an owned conf state** (`specOwned`, 2026-12-12, pbfrac): the frozen proof's loops at `1`; the cache
loaded and stored through its own points-to. -/
theorem raftpb.ConfState.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    raftpb.ConfState.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc cached
  obtain ⟨Q, hQ⟩ : ∃ Q : Prop, Q = True := ⟨_, rfl⟩
  have hq0 : Q := by rw [hQ]; trivial
  wp_start as ⟨Hm, %Hsc0⟩
  iunfold csOwnP at Hm
  icases Hm with ⟨%st, %sv, %sl, %so, %sn, %us, %pa, %Hl, Hst, HV, Hv, HL, Hl2, HO, Ho, HN, Hn2, HA, #HAc,
    HU, HUs, Hsc, %Huf⟩
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached: the size cache, the caller's `cacheStore` of the size
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
  iintro Hclose
  inext
  iexists sc
  iframe Hsc
  iintro Hsc
  imod Hclose with -
  imodintro
  wp_auto
  wp_if_destruct
  · have hsc := Hsc0 rfl
    iapply HΦ
    iexists sc
    isplitl
    · unfold csOwnP
      iexists st, sv, sl, so, sn, us, pa
      iframe
      isplitr
      · ipureintro; exact Hl
      isplitr
      · iexact HAc
      ipureintro; exact Huf
    ipureintro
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
  -- the size, list by list (both the uncached call and a cached one whose cache is 0)
  all_goals have Hn0 : Q → csSize c < 2 ^ 63 → sint.Z (W64 0) = ((0 : Nat) : Int) := fun _ _ => rfl
  -- `voters`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : w64), "i1" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e1" ∷ e_ptr ↦ ev ∗ "Hv" ∷ sv ↦* c.voters ∗ "%Hj" ∷ ⌜j ≤ c.voters.length⌝ ∗
        "%Hn" ∷ ⌜Q → csSize c < 2 ^ 63 →
          sint.Z nv = ((0 : Nat) : Int) + repW64Size (c.voters.take j)⌝ : IProp GF) $$ [i n e Hv]
    · iexists 0, _, _
      iframe
      ipureintro
      refine ⟨by omega, ?_⟩
      intro hq hb
      rw [List.take_zero, show repW64Size [] = 0 from rfl]
      first | (simp; done) | (rw [Hn0 hq hb]; push_cast; omega)
    wp_for HI
    ihave %Hsl := ownSlice_len _ _ _ $$ Hv
    by_cases hj : j < c.voters.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j sv.len Hsl.2 (by omega)
      simp only [decide_eq_true hc]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, c.voters[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := w64) sv (sint.Z (W64 (j : Int))) c.voters (DFrac.own 1) x h0) $$ [Hv] as Hv
      · iframe; ipureintro; rw [hsj]; exact hx
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, x
      rw [hw]
      iframe
      ipureintro
      refine ⟨hj, ?_⟩
      intro hq hb
      have hle := repW64Size_take_le c.voters (j + 1)
      rw [repW64Size_take_succ c.voters j x hx] at hle ⊢
      have hn := Hn hq hb
      have hcs : csSize c = repW64Size c.voters + repW64Size c.learners + repW64Size c.votersOutgoing +
          repW64Size c.learnersNext + optBoolSize c.autoLeave + c.uf.length := rfl
      rw [sizeStep1 nv x ((0 : Nat) + repW64Size (c.voters.take j)) (by rw [hn]; push_cast; rfl)
        (by omega)]
      push_cast; omega
    have hc := rangeIdx_end j sv.len Hsl.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl := rangeIdx_eq j c.voters.length Hj hj
    subst hjl
    rw [List.take_length] at Hn
    clear Hsl hj hc
    have Hn0 := Hn
    clear Hn Hj
    try wp_auto
  -- `learners`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : w64), "i2" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e2" ∷ e_ptr ↦ ev ∗ "Hl2" ∷ sl ↦* c.learners ∗ "%Hj" ∷ ⌜j ≤ c.learners.length⌝ ∗
        "%Hn" ∷ ⌜Q → csSize c < 2 ^ 63 →
          sint.Z nv = ((repW64Size c.voters : Nat) : Int) + repW64Size (c.learners.take j)⌝ : IProp GF) $$ [i n e Hl2]
    · iexists 0, _, _
      iframe
      ipureintro
      refine ⟨by omega, ?_⟩
      intro hq hb
      rw [List.take_zero, show repW64Size [] = 0 from rfl]
      first | (simp; done) | (rw [Hn0 hq hb]; push_cast; omega)
    wp_for HI
    ihave %Hsl := ownSlice_len _ _ _ $$ Hl2
    by_cases hj : j < c.learners.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j sl.len Hsl.2 (by omega)
      simp only [decide_eq_true hc]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, c.learners[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := w64) sl (sint.Z (W64 (j : Int))) c.learners (DFrac.own 1) x h0) $$ [Hl2] as Hl2
      · iframe; ipureintro; rw [hsj]; exact hx
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, x
      rw [hw]
      iframe
      ipureintro
      refine ⟨hj, ?_⟩
      intro hq hb
      have hle := repW64Size_take_le c.learners (j + 1)
      rw [repW64Size_take_succ c.learners j x hx] at hle ⊢
      have hn := Hn hq hb
      have hcs : csSize c = repW64Size c.voters + repW64Size c.learners + repW64Size c.votersOutgoing +
          repW64Size c.learnersNext + optBoolSize c.autoLeave + c.uf.length := rfl
      rw [sizeStep1 nv x ((repW64Size c.voters : Nat) + repW64Size (c.learners.take j)) (by rw [hn]; push_cast; rfl)
        (by omega)]
      push_cast; omega
    have hc := rangeIdx_end j sl.len Hsl.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl := rangeIdx_eq j c.learners.length Hj hj
    subst hjl
    rw [List.take_length] at Hn
    clear Hsl hj hc
    have Hn0 := Hn
    clear Hn Hj
    try wp_auto
  -- `votersOutgoing`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : w64), "i3" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e3" ∷ e_ptr ↦ ev ∗ "Ho" ∷ so ↦* c.votersOutgoing ∗ "%Hj" ∷ ⌜j ≤ c.votersOutgoing.length⌝ ∗
        "%Hn" ∷ ⌜Q → csSize c < 2 ^ 63 →
          sint.Z nv = ((repW64Size c.voters + repW64Size c.learners : Nat) : Int) + repW64Size (c.votersOutgoing.take j)⌝ : IProp GF) $$ [i n e Ho]
    · iexists 0, _, _
      iframe
      ipureintro
      refine ⟨by omega, ?_⟩
      intro hq hb
      rw [List.take_zero, show repW64Size [] = 0 from rfl]
      first | (simp; done) | (rw [Hn0 hq hb]; push_cast; omega)
    wp_for HI
    ihave %Hsl := ownSlice_len _ _ _ $$ Ho
    by_cases hj : j < c.votersOutgoing.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j so.len Hsl.2 (by omega)
      simp only [decide_eq_true hc]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, c.votersOutgoing[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := w64) so (sint.Z (W64 (j : Int))) c.votersOutgoing (DFrac.own 1) x h0) $$ [Ho] as Ho
      · iframe; ipureintro; rw [hsj]; exact hx
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, x
      rw [hw]
      iframe
      ipureintro
      refine ⟨hj, ?_⟩
      intro hq hb
      have hle := repW64Size_take_le c.votersOutgoing (j + 1)
      rw [repW64Size_take_succ c.votersOutgoing j x hx] at hle ⊢
      have hn := Hn hq hb
      have hcs : csSize c = repW64Size c.voters + repW64Size c.learners + repW64Size c.votersOutgoing +
          repW64Size c.learnersNext + optBoolSize c.autoLeave + c.uf.length := rfl
      rw [sizeStep1 nv x ((repW64Size c.voters + repW64Size c.learners : Nat) + repW64Size (c.votersOutgoing.take j)) (by rw [hn]; push_cast; rfl)
        (by omega)]
      push_cast; omega
    have hc := rangeIdx_end j so.len Hsl.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl := rangeIdx_eq j c.votersOutgoing.length Hj hj
    subst hjl
    rw [List.take_length] at Hn
    clear Hsl hj hc
    have Hn0 := Hn
    clear Hn Hj
    try wp_auto
  -- `learnersNext`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : w64), "i4" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e4" ∷ e_ptr ↦ ev ∗ "Hn2" ∷ sn ↦* c.learnersNext ∗ "%Hj" ∷ ⌜j ≤ c.learnersNext.length⌝ ∗
        "%Hn" ∷ ⌜Q → csSize c < 2 ^ 63 →
          sint.Z nv = ((repW64Size c.voters + repW64Size c.learners + repW64Size c.votersOutgoing : Nat) : Int) + repW64Size (c.learnersNext.take j)⌝ : IProp GF) $$ [i n e Hn2]
    · iexists 0, _, _
      iframe
      ipureintro
      refine ⟨by omega, ?_⟩
      intro hq hb
      rw [List.take_zero, show repW64Size [] = 0 from rfl]
      first | (simp; done) | (rw [Hn0 hq hb]; push_cast; omega)
    wp_for HI
    ihave %Hsl := ownSlice_len _ _ _ $$ Hn2
    by_cases hj : j < c.learnersNext.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j sn.len Hsl.2 (by omega)
      simp only [decide_eq_true hc]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, c.learnersNext[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := w64) sn (sint.Z (W64 (j : Int))) c.learnersNext (DFrac.own 1) x h0) $$ [Hn2] as Hn2
      · iframe; ipureintro; rw [hsj]; exact hx
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, x
      rw [hw]
      iframe
      ipureintro
      refine ⟨hj, ?_⟩
      intro hq hb
      have hle := repW64Size_take_le c.learnersNext (j + 1)
      rw [repW64Size_take_succ c.learnersNext j x hx] at hle ⊢
      have hn := Hn hq hb
      have hcs : csSize c = repW64Size c.voters + repW64Size c.learners + repW64Size c.votersOutgoing +
          repW64Size c.learnersNext + optBoolSize c.autoLeave + c.uf.length := rfl
      rw [sizeStep1 nv x ((repW64Size c.voters + repW64Size c.learners + repW64Size c.votersOutgoing : Nat) + repW64Size (c.learnersNext.take j)) (by rw [hn]; push_cast; rfl)
        (by omega)]
      push_cast; omega
    have hc := rangeIdx_end j sn.len Hsl.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl := rangeIdx_eq j c.learnersNext.length Hj hj
    subst hjl
    rw [List.take_length] at Hn
    clear Hsl hj hc
    have Hn0 := Hn
    clear Hn Hj
    try wp_auto
  -- `AutoLeave`
  all_goals rcases hal : c.autoLeave with _ | bl
  all_goals ihave #HAc' := HAc
  all_goals (iunfold optCell at HAc'; try simp only [hal])
  all_goals first
    | (icases HAc' with %Hpa; subst Hpa; wp_auto)
    | (ihave %Hpa := typedPointsto_not_null pa _ _ $$ HAc'
       simp only [decide_eq_false Hpa, Bool.not_false]
       wp_auto
       wp_apply wp_EncodeBool
       wp_apply wp_SizeVarint)
  all_goals ihave %Hul := ownSlice_len _ _ _ $$ HUs
  -- the cache stored (into the invariant, which keeps the flag's claim, and sets it when the conf state
  -- is frozen), the size returned
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    -- the size computed: `csSize`, list by list, when it fits an `int`
    have key : csSize c < 2 ^ 63 → sint.Z M = csSize c := by
      intro hsz
      have hn := Hn0 hq0 hsz
      subst hM
      try clear Hif
      have hcs : csSize c = repW64Size c.voters + repW64Size c.learners + repW64Size c.votersOutgoing +
          repW64Size c.learnersNext + optBoolSize c.autoLeave + c.uf.length := rfl
      rw [hal] at hcs
      simp only [optBoolSize] at hcs
      rw [hcs] at hsz ⊢
      rw [models_lab.pbcodec.w64OfNat us.len c.uf.length (models_lab.pbcodec.uintOfSint _ _ Hul)]
      first
        | (rw [sizeAdd nv _ c.uf.length (by rw [hn]; push_cast; rfl) (by omega)]; push_cast; omega)
        | (rw [sizeAdd _ (repW64Size c.voters + repW64Size c.learners + repW64Size c.votersOutgoing +
              repW64Size c.learnersNext + 2) c.uf.length
              (sizeStepBool nv _ bl (by rw [hn]; push_cast; rfl) (by omega)) (by omega)]
           push_cast; omega)
    rw [← hM] at Hif ⊢
    wp_apply (wp_StoreInt32 _ _)
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
    iintro Hclose
    inext
    iexists _
    iframe Hsc
    iintro Hsc
    imod Hclose with -
    imodintro
    wp_auto
    iapply HΦ
    iexists _
    isplitl
    · unfold csOwnP
      first
        | (iexists st, sv, sl, so, sn, us, pa
           ihave #HAc2 : optCell pa c.autoLeave $$ []
           · rw [hal]; iexact HAc
           iframe
           isplitr
           · ipureintro; exact Hl
           isplitr
           · iexact HAc2
           ipureintro; exact Huf)
        | (iexists st, sv, sl, so, sn, us, null
           ihave #HAc2 : optCell null c.autoLeave $$ []
           · rw [hal]; iexact HAc
           iframe
           isplitr
           · ipureintro; exact Hl
           isplitr
           · iexact HAc2
           ipureintro; exact Huf)
    ipureintro
    intro hsz
    exact ⟨key hsz, cacheStore_of_sum M _ _
      (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩

end proof

end EtcdGrove
end Perennial
