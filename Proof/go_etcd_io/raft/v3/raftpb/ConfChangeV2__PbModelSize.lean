/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/ConfChangeV2__PbModelSize.lean`: cached, the size cache is
loaded from the conf change's `protobuf` invariant (`pbMsg`, the cache mode `Any`) and, if above 0, returned
less one; otherwise `Transition` adds its tag and varint, each change (frozen, `ccsPtsC` at `discard`) its
tag, its size's varint and its size (`ConfChangeSingle.PbModelSize`, at the same `cached`), `Context` its
tag, length and bytes, then the unknown fields' length: `cc2Size`, field by field (a loop over the
changes, whose invariant is the sum so far, claimed under the size bound); the cache is stored into the
invariant. As `ConfChange`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.ConfChangeV2__PbModelSize
public import Spec.go_etcd_io.raft.v3.raftpb.ConfChangeSingle__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32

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

set_option maxHeartbeats 2000000 in
theorem raftpb.ConfChangeV2.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_SizeS : raftpb.ConfChangeSingle.PbModelSize.spec (GF := GF) (hG := hG)) :
    raftpb.ConfChangeV2.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l dq c cached
  obtain ⟨Q, hQ⟩ : ∃ Q : Prop, Q = (cached = false) := ⟨_, rfl⟩
  rw [← hQ]
  rcases c with ⟨tr, chs, ctx, u⟩
  wp_start as Hm
  iunfold cc2PtsC at Hm
  icases Hm with ⟨%pt, %sc, %ls, %cs, %Hl, HT, #HTc, HS, Hs, #Hch, HC, #HCc, #Hpb⟩
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨⟨%γ, #Hinv⟩, ⟨%us, #HU, #HUs⟩, %Huf⟩
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hch
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  wp_if_destruct
  -- cached: the size cache, from the invariant (the other goal: uncached)
  all_goals try (
    wp_apply (wp_LoadInt32 _ (DFrac.own 1))
    iinv Hinv with >Hi Hclose
    icases Hi with ⟨%st, %sc0, %o, Hst, Hsc, Ho⟩
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
    iintro Hclose2
    inext
    iexists sc0
    iframe Hsc
    iintro Hsc
    imod Hclose2 with -
    imod Hclose $$ [Hst Hsc Ho] with -
    · inext; iexists st, sc0, o; iframe
    imodintro
    wp_auto
    wp_if_destruct
    · iapply HΦ
      isplitl
      · iapply (cc2PtsC_fold l dq (⟨tr, chs, ctx, u⟩ : CC2C) pt sc ls cs Hl) $$ HT HTc HS Hs Hch HC HCc Hpb
      ipureintro; intro h; subst hQ; cases h)
  -- `Transition`
  all_goals simp only at Huf Hll
  all_goals ihave %Hsl := ownSlice_len _ _ _ $$ Hs
  all_goals rcases htr : tr with _ | t
  all_goals ihave #HTc' := HTc
  all_goals (try (iunfold optCell at HTc'; simp only))
  all_goals first
    | (icases HTc' with %Hpt; subst Hpt; wp_auto)
    | (ihave %Hpt := typedPointsto_not_null pt _ _ $$ HTc'
       simp only [decide_eq_false Hpt, Bool.not_false]
       wp_auto
       wp_apply wp_SizeVarint)
  -- the changes
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗ "Hs" ∷ sc ↦*{dq} ls ∗ "%Hj" ∷ ⌜j ≤ chs.length⌝ ∗
        "%Hn" ∷ ⌜Q → cc2Size ⟨tr, chs, ctx, u⟩ < 2 ^ 63 →
          sint.Z nv = optVarintSize (tr.map enumVarint) + cc2ChSize (chs.take j)⌝ : IProp GF) $$ [i n e Hs]
    · iexists 0, _, _
      iframe
      ipureintro
      refine ⟨by omega, ?_⟩
      intro _ hb
      subst htr
      simp only [cc2ChSize, List.take_zero, List.map_nil, List.sum_nil, Option.map, optVarintSize]
      first
        | (simp; done)
        | (rw [show uint.nat (W64 (sint.Z t)) = enumVarint t from enumNat_eq t]
           have := varintSize_le_10_of_lt _ (enumVarint_lt t)
           simp only [W64, ← BitVec.ofInt_add]
           rw [← W64, models_lab.pbcodec.sintW64 _ (by omega) (by omega)]
           omega)
    wp_for HI
    by_cases hj : j < chs.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j sc.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, ls[j]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨ch, hch⟩ : ∃ ch, chs[j]? = some ch := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => ccsPtsC (GF := GF) a DFrac.discard b) hx
        hch $$ Hch
      wp_apply (wp_load_slice_index (V := Loc) sc (sint.Z (W64 (j : Int))) ls dq x h0) $$ [Hs] as Hs
      · iframe; ipureintro; rw [hsj]; exact hx
      try wp_auto
      wp_apply (wp_SizeS x DFrac.discard ch _ false) $$ [$Hx] as %k ⟨-, %Hk, -⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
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
      have hle := cc2ChSize_take_le chs (j + 1)
      rw [cc2ChSize_take_succ chs j ch hch] at hle ⊢
      have hbs : cc2Size ⟨tr, chs, ctx, u⟩ = optVarintSize (tr.map enumVarint) + cc2ChSize chs +
          optLenSize ctx + u.length := rfl
      have hn := Hn hq hb
      have hk := Hk (Or.inl (by subst hQ; exact hq)) (by omega)
      have hn' : sint.Z nv =
          ((optVarintSize (tr.map enumVarint) + cc2ChSize (chs.take j) : Nat) : Int) := by
        rw [hn]; push_cast; rfl
      rw [sizeStep nv k _ _ hn' hk (by omega)]
      push_cast; omega
    · have hc := rangeIdx_end j sc.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = chs.length := by omega
      subst hjl
      rw [List.take_length] at Hn
      -- `Context`
      rcases ctx with _ | d
      all_goals ihave #HCc' := HCc
      all_goals (try (iunfold bytesC at HCc'; simp only))
      all_goals first
        | (icases HCc' with %Hcs; subst Hcs; wp_auto)
        | (icases HCc' with ⟨%Hcs, #Hd⟩
           ihave %Hdl := ownSlice_len _ _ _ $$ Hd
           wp_auto
           simp only [Hcs, _root_.decide_false, Bool.not_false]
           wp_auto
           wp_apply wp_SizeVarint)
      all_goals ihave %Hul := ownSlice_len _ _ _ $$ HUs
      -- the cache stored (into the invariant), the size returned
      all_goals wp_if_destruct
      all_goals
        wp_apply (wp_StoreInt32 _ _)
        iinv Hinv with >Hi Hclose
        try (exact CoPset.subseteq_top)
        icases Hi with ⟨%st, %sc1, %o, Hst, Hsc, Ho⟩
        iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
        iintro Hclose2
        inext
        iexists sc1
        iframe Hsc
        iintro Hsc
        imod Hclose2 with -
        imod Hclose $$ [Hst Hsc Ho] with -
        · inext; iexists st, _, o; iframe Hst Hsc
          iapply pbCacheSt_false_any _ (fun _ _ _ => .rfl); iexact Ho
        imodintro
        wp_auto
        iapply HΦ
        isplitl
        · subst htr
          iapply (cc2PtsC_fold l dq (⟨_, chs, _, u⟩ : CC2C) _ sc ls _ Hl) $$ HT HTc HS Hs Hch HC HCc Hpb
        ipureintro
        intro hq hsz
      all_goals
        subst htr
        have hn := Hn hq hsz
        try clear Hif
        simp only [cc2Size, optLenSize, Option.map, optVarintSize, cc2ChSize] at hsz hn ⊢
        rw [models_lab.pbcodec.w64OfNat us.len u.length (models_lab.pbcodec.uintOfSint _ _ Hul)]
        try rw [models_lab.pbcodec.uintOfSint cs.len d.length Hdl]
        try rw [models_lab.pbcodec.w64OfNat cs.len d.length (models_lab.pbcodec.uintOfSint _ _ Hdl)]
        word

end proof

end EtcdGrove
end Perennial
