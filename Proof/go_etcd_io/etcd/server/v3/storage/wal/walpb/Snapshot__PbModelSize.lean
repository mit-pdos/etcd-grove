/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/walpb/Snapshot__PbModelSize.lean`: cached (the
caller holds the witness), the size cache is loaded from the witness's invariant (`pbFresh_opt`), whose flag
says the cache holds the size, and, if above 0, returned less one; otherwise `Index` and `Term` add their
tags and varints, the conf state its tag, its size's varint and its size (raft's `ConfState.PbModelSize` on
`walCsRoC_csPtsCC`, at the same `cached`, with the conf state's witness when cached: `csSize`), then the
unknown fields' length (frozen beside the invariant): `walSnapSize` (`walSnapSize_eq`); the cache is stored
into the invariant, which keeps the flag's claim and sets it (`pbCacheSt_store_set`, the snapshot's cells,
`snapRoC_cells`). The witness left uncached is the snapshot's flag and the conf state's (`snapFresh`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__PbModelSize
public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32

@[expose] public section

-- Build speed: the unused-variables linter cost 0.6s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3
open WalEnc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 4000000 in
theorem go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_SizeCS : raftpb.ConfState.PbModelSize.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr hcf
  have hcf' : cached = false ∨ fr = true := by
    cases cached
    · exact Or.inl rfl
    · exact Or.inr (hcf rfl)
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨ix, tm, cs, u⟩
  wp_start as ⟨Hm, Hfr⟩
  ihave #Hcells := snapRoC_cells l _ $$ Hm
  ihave ⟨HfrP, HfrC⟩ := snapFresh_split l _ fr $$ Hfr
  iunfold walSnapRoC at Hm
  icases Hm with ⟨%pi, %pt, %pc, %Hl, #HI, #HIc, #HT, #HTc, #HC, #Hc, #Hpb⟩
  iunfold snapHidden at Hpb
  -- the invariant this call uses: the caller's witness's, if it holds one, else the snapshot's own
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot l u _ fr $$ Hpb HfrP
  ihave #HinvC := Hinv
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨-, ⟨%us, #HU, #HUs⟩, %Huf⟩
  iunfold pbCacheInv at Hinv
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached (so the caller holds the witness): the size cache, from the invariant
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Hg⟩
  ihave ⟨Hg, %Hfsc⟩ := pbCacheSt_opt go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot l u γ sc o _ fr $$ Hg Hset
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
  -- the size, field by field (both the uncached call and a cached one whose cache is 0)
  -- `Index`, `Term`
  all_goals rcases ix with _ | i
  all_goals ihave #HIc' := HIc
  all_goals (try (iunfold recCell at HIc'; simp only))
  all_goals first
    | (icases HIc' with %Hpi; subst Hpi; wp_auto)
    | (ihave %Hpi := typedPointsto_not_null pi _ _ $$ HIc'
       simp only [decide_eq_false Hpi, Bool.not_false]
       wp_auto
       wp_apply wp_SizeVarint)
  all_goals rcases tm with _ | t
  all_goals ihave #HTc' := HTc
  all_goals (try (iunfold recCell at HTc'; simp only))
  all_goals first
    | (icases HTc' with %Hpt; subst Hpt; wp_auto)
    | (ihave %Hpt := typedPointsto_not_null pt _ _ $$ HTc'
       simp only [decide_eq_false Hpt, Bool.not_false]
       wp_auto
       wp_apply wp_SizeVarint)
  -- the conf state
  all_goals rcases cs with _ | w
  all_goals (iunfold walCsOptRoC at Hc; try simp only)
  all_goals first
    | (icases Hc with %Hpc; subst Hpc; wp_auto)
    | (ihave Hcc := walCsRoC_csPtsCC pc w $$ Hc
       ihave %Hpc := csPtsCC_ne_null _ _ _ _ $$ Hcc
       simp only [decide_eq_false Hpc, Bool.not_false]
       wp_auto
       ihave HfrW := snapCsFresh_child l _ fr w pc rfl $$ HC HfrC
       wp_apply (wp_SizeCS pc _ w.toCSC _ _ fr) $$ [$Hcc $HfrW] as %k ⟨-, %Hk, HkF⟩
       try wp_auto
       wp_apply wp_SizeVarint
       try wp_auto)
  all_goals ihave %Hul := ownSlice_len _ _ _ $$ HUs
  -- the cache stored (into the invariant, which keeps the flag's claim and sets it), the size returned
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    -- the size computed: `walSnapSize`, field by field, when it fits an `int`
    have key : walSnapSize rc < 2 ^ 63 → sint.Z M = walSnapSize rc := by
      intro hsz
      subst hM hrc
      try clear Hif
      rw [walSnapSize_eq] at hsz ⊢
      have e : ∀ x : w64, (uint.Z x).toNat = uint.nat x := fun _ => rfl
      simp only [WalSnapC.csC, Option.map, optW64Size, optVarintSize, lenSize, e] at hsz ⊢
      try (obtain ⟨hkw, hku⟩ := eqW64OfSint k _ (Hk hcf' (by omega))
           subst hkw
           rw [hku])
      rw [models_lab.pbcodec.w64OfNat us.len u.length (models_lab.pbcodec.uintOfSint _ _ Hul)]
      try generalize varintSize (csSize w.toCSC) = A at hsz ⊢
      try generalize varintSize (uint.nat i) = B at hsz ⊢
      try generalize varintSize (uint.nat t) = C at hsz ⊢
      simp only [W64, ← BitVec.ofInt_add]
      rw [← W64, models_lab.pbcodec.sintW64 _ (by omega) (by omega)]
      omega
    subst hrc
    rw [← hM] at Hif ⊢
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
    imod pbCacheSt_store_set go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot l _ γ sc' o' _ _
        (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
          (key hsz)) $$ Hg Hcells with ⟨%o'', Hg, Hrf⟩
    imod Hclose $$ [Hst Hsc Hg] with -
    · inext; iexists st', _, o''; iframe
    imodintro
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; exact key
    · -- the witness: the snapshot's flag, and its conf state's (left by the uncached conf state call)
      iintro %Hc
      obtain ⟨hc1, hc2⟩ := Hc
      unfold snapFresh
      isplitl [Hrf]
      · unfold pbFresh
        iexists γ
        iframe HinvC
        iapply Hrf
        ipureintro; exact hc2
      · unfold snapCsFresh
        dsimp only
        first
          | itrivial
          | (iexists pc
             iframe HC
             iapply HkF
             ipureintro
             have hb := Nat.lt_of_le_of_lt (walSnapSize_cs_le _ w rfl) hc2
             first
               | exact ⟨rfl, rfl, hb⟩
               | exact hb
               | exact absurd hc1 (by decide))

set_option maxHeartbeats 4000000 in
/-- **On an owned snapshot, its conf state pointer pinned** (`specOwnedAt`, 2026-12-12, pinsnap; until then
`specOwned`'s proof, pbfrac): the frozen proof's fields; the conf state's
size by raft's `ConfState.PbModelSize.specOwned`; both caches through their own points-tos. -/
theorem go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelSize.wp_proofOwnedAt
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_SizeCS : raftpb.ConfState.PbModelSize.specOwned (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelSize.specOwnedAt (GF := GF) (hG := hG) := by
  intro l c sc csc pc cached
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨ix, tm, cs, u⟩
  wp_start as ⟨Hm, %Hf⟩
  iunfold snapOwnPin at Hm
  icases Hm with ⟨%st, %pi, %pt, %us, %Hl, Hst, HI, #HIc, HT, #HTc, HC, Hc, HU, HUs, Hsc, %Huf⟩
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached (both caches fresh): the snapshot's cache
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
  · have hf := Hf rfl
    iapply HΦ
    iexists sc, csc
    isplitl
    · unfold snapOwnPin
      iexists st, pi, pt, us
      iframe
      isplitr
      · ipureintro; exact Hl
      isplitr
      · iexact HIc
      isplitr
      · iexact HTc
      ipureintro; exact Huf
    ipureintro
    intro hsz
    refine ⟨?_, hf⟩
    have hsc := hf.1
    subst hsc
    unfold cacheStore at Hif ⊢
    split
    · rename_i hgt
      simp only [hgt, ↓reduceIte] at Hif
      exact absurd Hif (by simp)
    · rename_i hle
      simp only [hle, ↓reduceIte] at Hif
      word
  -- the size, field by field (both the uncached call and a cached one whose cache is 0)
  -- `Index`, `Term`
  all_goals rcases ix with _ | i
  all_goals ihave #HIc' := HIc
  all_goals (try (iunfold recCell at HIc'; simp only))
  all_goals first
    | (icases HIc' with %Hpi; subst Hpi; wp_auto)
    | (ihave %Hpi := typedPointsto_not_null pi _ _ $$ HIc'
       simp only [decide_eq_false Hpi, Bool.not_false]
       wp_auto
       wp_apply wp_SizeVarint)
  all_goals rcases tm with _ | t
  all_goals ihave #HTc' := HTc
  all_goals (try (iunfold recCell at HTc'; simp only))
  all_goals first
    | (icases HTc' with %Hpt; subst Hpt; wp_auto)
    | (ihave %Hpt := typedPointsto_not_null pt _ _ $$ HTc'
       simp only [decide_eq_false Hpt, Bool.not_false]
       wp_auto
       wp_apply wp_SizeVarint)
  -- the conf state
  all_goals rcases cs with _ | w
  all_goals (iunfold walCsOwnOpt at Hc; try simp only)
  all_goals first
    | (icases Hc with %Hpc; subst Hpc; wp_auto)
    | (ihave %Hpc := csOwnP_ne _ _ _ $$ Hc
       simp only [decide_eq_false Hpc, Bool.not_false]
       wp_auto
       wp_apply (wp_SizeCS pc w.toCSC csc _) $$ [$Hc] as %k ⟨%csc', Hc, %Hk⟩
       · ipureintro; intro h; exact (Hf h).2 w rfl
       try wp_auto
       wp_apply wp_SizeVarint
       try wp_auto)
  all_goals ihave %Hul := ownSlice_len _ _ _ $$ HUs
  -- the cache stored, the size returned
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    -- the size computed: `walSnapSize`, field by field, when it fits an `int`
    have key : walSnapSize rc < 2 ^ 63 → sint.Z M = walSnapSize rc := by
      intro hsz
      subst hM hrc
      try clear Hif
      try have hcs := Nat.lt_of_le_of_lt (walSnapSize_cs_le _ w rfl) hsz
      rw [walSnapSize_eq] at hsz ⊢
      have e : ∀ x : w64, (uint.Z x).toNat = uint.nat x := fun _ => rfl
      simp only [WalSnapC.csC, Option.map, optW64Size, optVarintSize, lenSize, e] at hsz ⊢
      try (obtain ⟨hkw, hku⟩ := eqW64OfSint k _ (Hk hcs).1
           subst hkw
           rw [hku])
      rw [models_lab.pbcodec.w64OfNat us.len u.length (models_lab.pbcodec.uintOfSint _ _ Hul)]
      try generalize varintSize (csSize w.toCSC) = A at hsz ⊢
      try generalize varintSize (uint.nat i) = B at hsz ⊢
      try generalize varintSize (uint.nat t) = C at hsz ⊢
      simp only [W64, ← BitVec.ofInt_add]
      rw [← W64, models_lab.pbcodec.sintW64 _ (by omega) (by omega)]
      omega
    subst hrc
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
    first
      | (ihave Hc2 : walCsOwnOpt pc (some w) csc' $$ [Hc]
         · simp only [walCsOwnOpt]; iexact Hc
         iexists _, csc'
         isplitl
         · iapply (snapOwnPin_fold l _ st _ _ _ us _ _ Hl Huf) $$ Hst HI HIc HT HTc HC Hc2 HU HUs Hsc
         ipureintro
         intro hsz
         have hcs := Nat.lt_of_le_of_lt (walSnapSize_cs_le _ w rfl) hsz
         refine ⟨key hsz, cacheStore_of_sum M _ _
           (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz), ?_⟩
         intro w' hw'
         cases hw'
         exact (Hk hcs).2)
      | (ihave Hc2 : walCsOwnOpt null none csc $$ []
         · simp only [walCsOwnOpt]; ipureintro; first | rfl | trivial
         iexists _, csc
         isplitl
         · iapply (snapOwnPin_fold l _ st _ _ _ us _ _ Hl Huf) $$ Hst HI HIc HT HTc HC Hc2 HU HUs Hsc
         ipureintro
         intro hsz
         refine ⟨key hsz, cacheStore_of_sum M _ _
           (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz), ?_⟩
         intro w' hw'
         cases hw')


/-- **On an owned snapshot** (`specOwned`, 2026-12-12, pbfrac): `specOwnedAt` at the snapshot's conf state
pointer (`snapOwnP_pin`). -/
theorem go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_SizeCS : raftpb.ConfState.PbModelSize.specOwned (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc csc cached
  wp_start_folded as ⟨Hm, %Hf⟩
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  ihave ⟨%pc, Hm⟩ := (snapOwnP_pin l c sc csc).1 $$ Hm
  wp_apply (go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelSize.wp_proofOwnedAt wp_SizeVarint
    wp_LoadInt32 wp_StoreInt32 wp_SizeCS l c sc csc pc cached) $$ [$Hat $Hm] as %n ⟨%sc', %csc', Hm, %Hn⟩
  · ipureintro; exact Hf
  iapply HΦ
  iexists sc', csc'
  iframe
  isplitl
  · iapply (snapOwnP_pin l c sc' csc').2
    iexists pc
    iexact Hm
  ipureintro; exact Hn

end proof

end EtcdGrove
end Perennial
