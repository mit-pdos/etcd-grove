/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/SnapshotMetadata__PbModelSize.lean`: the invariant the call uses
is the caller's witness's, if it holds one (`pbFresh_opt`), else the metadata's own; cached, the size cache is
loaded and, if above 0, returned less one (the size, under the witness: `pbCacheSt_opt`); otherwise the conf
state adds its tag, its size's varint and its size (`ConfState.PbModelSize`, at the same `cached`, with the conf
state's witness when the caller holds the metadata's), `Index` and `Term` their tags and varints, then the
unknown fields' length: `metaSize`; the cache is stored into the invariant, which keeps the flag's claim (the
fields at `dq` agree with every carrier: `smPtsCC_agree`) and sets it when the metadata is frozen
(`smPtsCC_pbCells`), and the witness is assembled from the flag and the conf state's (`smCsFresh_mk`).
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__PbModelSize
public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32

@[expose] public section

-- Build speed: the unused-variables linter cost 0.8s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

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
theorem raftpb.SnapshotMetadata.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_SizeCS : raftpb.ConfState.PbModelSize.spec (GF := GF) (hG := hG)) :
    raftpb.SnapshotMetadata.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l dq m cached fr hcf
  have hcf' : cached = false ∨ fr = true := by cases cached <;> simp_all
  wp_start as ⟨Hm, Hfr⟩
  iunfold smPtsCC at Hm
  icases Hm with ⟨%pc, %pi, %pt, %Hl, HC, Hc, HI, #HIc, HT, #HTc, #Hpb⟩
  ihave ⟨HC, HCd⟩ := ptsTo_discard_dup _ _ _ $$ HC
  iunfold smFresh at Hfr
  ihave ⟨Hfr1, Hfr2⟩ := if_sep fr _ _ $$ Hfr
  -- the invariant this call uses: the caller's witness's, if it holds one, else the metadata's own
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt raftpb.SnapshotMetadata l m.uf (metaSize m) fr $$ Hpb Hfr1
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨-, ⟨%us, #HU, #HUs⟩, %Huf⟩
  iunfold pbCacheInv at Hinv
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached: the size cache, from the invariant (the size, under the witness)
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Hg⟩
  ihave ⟨Hg, %Hfsc⟩ := pbCacheSt_opt raftpb.SnapshotMetadata l m.uf γ sc o (metaSize m) fr $$ Hg Hset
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
    isplitl [HC Hc HI HT]
    · iapply (smPtsCC_fold l dq m pc pi pt Hl) $$ HC Hc HI HIc HT HTc Hpb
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
  all_goals try iclear Hset
  -- the conf state (at the same `cached`, with its witness when the caller holds the metadata's)
  all_goals rcases hcs : m.confState with _ | c
  all_goals (iunfold csOptCC at Hc; try simp only)
  all_goals first
    | (icases Hc with %Hpc
       subst Hpc
       ihave HW : ⌜dq = DFrac.discard ∧ metaSize m < 2 ^ 63⌝ -∗ smCsFresh l m $$ []
       · iintro _; iapply (smCsFresh_none l m hcs)
       ihave Hc : csOptCC null dq m.confState $$ []
       · rw [hcs]; iunfold csOptCC; ipureintro; rfl
       wp_auto)
    | (icases Hc with (Hc | Hc))
  all_goals try (
    ihave %Hpc := csPtsCC_ne_null _ _ _ _ $$ Hc
    simp only [decide_eq_false Hpc, Bool.not_false]
    wp_auto
    ihave ⟨HC, Hcw⟩ := smCsFresh_at l pc dq m c hcs fr $$ HC Hfr2
    wp_apply (wp_SizeCS pc _ c _ _ fr) $$ [$Hc $Hcw] as %k ⟨Hc, %Hk, Hkw⟩
    try ihave HW := smCsFresh_mk l pc dq m c hcs _ (by first | exact fun h1 h2 => ⟨h1, h2⟩ | exact fun _ h2 => h2) $$ HCd Hkw
    ihave Hc : csOptCC pc dq m.confState $$ [Hc]
    · rw [hcs]; iunfold csOptCC; first | (ileft; iexact Hc) | (iright; iexact Hc)
    try wp_auto
    wp_apply wp_SizeVarint
    try wp_auto)
  -- `Index`, `Term`
  all_goals rcases hix : m.index with _ | i
  all_goals ihave #HIc' := HIc
  all_goals (try (iunfold optCell at HIc'; try simp only))
  all_goals first
    | (icases HIc' with %Hpi; subst Hpi; wp_auto)
    | (ihave %Hpi := typedPointsto_not_null pi _ _ $$ HIc'
       simp only [decide_eq_false Hpi, Bool.not_false]
       wp_auto
       wp_apply wp_SizeVarint)
  all_goals rcases htm : m.term with _ | t
  all_goals ihave #HTc' := HTc
  all_goals (try (iunfold optCell at HTc'; try simp only))
  all_goals first
    | (icases HTc' with %Hpt; subst Hpt; wp_auto)
    | (ihave %Hpt := typedPointsto_not_null pt _ _ $$ HTc'
       simp only [decide_eq_false Hpt, Bool.not_false]
       wp_auto
       wp_apply wp_SizeVarint)
  all_goals ihave %Hul := ownSlice_len _ _ _ $$ HUs
  -- the cache stored (into the invariant, which keeps the flag's claim, and sets it when the metadata is
  -- frozen), the size returned
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    -- the size computed: `metaSize`, when it fits an `int`
    have key : metaSize m < 2 ^ 63 → sint.Z M = metaSize m := by
      intro hsz
      subst hM
      try clear Hif
      have e : ∀ x : w64, (uint.Z x).toNat = uint.nat x := fun _ => rfl
      simp only [metaSize, hcs, hix, htm, optW64Size, optVarintSize, lenSize, Option.map, e] at hsz ⊢
      try (obtain ⟨hkw, hku⟩ := eqW64OfSint k _ (Hk hcf' (by omega))
           subst hkw
           rw [hku])
      rw [models_lab.pbcodec.w64OfNat us.len m.uf.length (models_lab.pbcodec.uintOfSint _ _ Hul)]
      try generalize varintSize (csSize c) = A at hsz ⊢
      try generalize varintSize (uint.nat i) = B at hsz ⊢
      try generalize varintSize (uint.nat t) = C at hsz ⊢
      simp only [W64, ← BitVec.ofInt_add]
      rw [← W64, models_lab.pbcodec.sintW64 _ (by omega) (by omega)]
      omega
    rw [← hM] at Hif ⊢
    ihave HR : smPtsCC l dq m $$ [HC Hc HI HT]
    · iapply (smPtsCC_fold l dq m _ _ _ Hl) $$ HC Hc HI [] HT [] Hpb
      all_goals first | (rw [hix]; iexact HIc) | (rw [htm]; iexact HTc)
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
    imod pbCacheSt_store raftpb.SnapshotMetadata l _ γ sc' o' _ _
        (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
          (key hsz))
        _ (smPtsCC_agree l dq m) (dq = DFrac.discard)
        (fun h => by subst h; exact smPtsCC_pbCells l m) $$ Hg HR with ⟨⟨%o'', Hg⟩, HR, Hrf⟩
    imod Hclose $$ [Hst Hsc Hg] with -
    · inext; iexists st', _, o''; iframe
    imodintro
    wp_auto
    iapply HΦ
    iframe HR
    isplitr
    · ipureintro; exact key
    · iintro %h
      first
        | exact absurd h.1 (by decide)
        | (iunfold smFresh
           isplitl [Hrf]
           · unfold pbFresh pbCacheInv
             iexists γ
             iframe Hinv
             iapply Hrf
             ipureintro; exact ⟨h.2.1, h.2.2⟩
           · iapply HW; ipureintro; exact ⟨h.2.1, h.2.2⟩)

end proof

end EtcdGrove
end Perennial
