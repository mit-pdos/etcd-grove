/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/Snapshot__PbModelSize.lean`, as `SnapshotMetadata`'s: the
invariant the call uses is the caller's witness's, if it holds one, else the snapshot's own; cached, the size
cache is loaded and, if above 0, returned less one (the size, under the witness); otherwise `Data` adds its tag,
length and bytes, the metadata its tag, its size's varint and its size (`SnapshotMetadata.PbModelSize`, at the
same `cached`, with the metadata's witness when the caller holds the snapshot's), then the unknown fields'
length: `snapSize`; the cache is stored into the invariant (`ownSnapCC_agree`, `ownSnapCC_pbCells`), and the
witness is assembled from the flag and the metadata's (`rsnapMetaFresh_mk`).
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.Snapshot__PbModelSize
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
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

set_option maxHeartbeats 4000000 in
theorem raftpb.Snapshot.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_SizeSM : raftpb.SnapshotMetadata.PbModelSize.spec (GF := GF) (hG := hG)) :
    raftpb.Snapshot.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l dq s cached fr hcf
  wp_start as ⟨Hm, Hfr⟩
  iunfold ownSnapCC at Hm
  icases Hm with ⟨%ds, %pm, %Hl, HD, Hd, HM, Hm, #Hpb⟩
  ihave ⟨HM, HMd⟩ := ptsTo_discard_dup _ _ _ $$ HM
  iunfold rsnapFresh at Hfr
  ihave ⟨Hfr1, Hfr2⟩ := if_sep fr _ _ $$ Hfr
  -- the invariant this call uses: the caller's witness's, if it holds one, else the snapshot's own
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt raftpb.Snapshot l s.uf (snapSize s) fr $$ Hpb Hfr1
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
  ihave ⟨Hg, %Hfsc⟩ := pbCacheSt_opt raftpb.Snapshot l s.uf γ sc o (snapSize s) fr $$ Hg Hset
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
    isplitl [HD Hd HM Hm]
    · iapply (ownSnapCC_fold l dq s ds pm Hl) $$ HD Hd HM Hm Hpb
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
  -- `Data`
  all_goals rcases hdt : s.data with _ | d
  all_goals (iunfold bytesCC at Hd; try simp only)
  all_goals first
    | (icases Hd with %Hds; subst Hds; wp_auto
       ihave Hd : bytesCC slice.nil dq s.data $$ []
       · rw [hdt]; iunfold bytesCC; ipureintro; rfl)
    | (icases Hd with ⟨%Hds, Hd⟩
       ihave %Hdl := ownSlice_len _ _ _ $$ Hd
       try wp_auto
       simp only [Hds, _root_.decide_false, Bool.not_false]
       wp_auto
       wp_apply wp_SizeVarint
       ihave Hd : bytesCC ds dq s.data $$ [Hd]
       · rw [hdt]; iunfold bytesCC; try simp only
         iframe; ipureintro; exact Hds)
  -- the metadata (at the same `cached`, with its witness when the caller holds the snapshot's)
  all_goals rcases hmd : s.metadata with _ | mm
  all_goals (iunfold smOptCC at Hm; try simp only)
  all_goals first
    | (icases Hm with %Hpm; subst Hpm
       ihave HW : ⌜dq = DFrac.discard ∧ snapSize s < 2 ^ 63⌝ -∗ rsnapMetaFresh l s $$ []
       · iintro _; iapply (rsnapMetaFresh_none l s hmd)
       wp_auto
       ihave Hm : smOptCC null dq s.metadata $$ []
       · rw [hmd]; iunfold smOptCC; ipureintro; rfl)
    | (ihave %Hpm := smPtsCC_ne_null _ _ _ $$ Hm
       simp only [decide_eq_false Hpm, Bool.not_false]
       wp_auto
       ihave ⟨HM, Hmw⟩ := rsnapMetaFresh_at l pm dq s mm hmd fr $$ HM Hfr2
       wp_apply (wp_SizeSM pm _ mm _ fr hcf) $$ [$Hm $Hmw] as %k ⟨Hm, %Hk, Hkw⟩
       try ihave HW := rsnapMetaFresh_mk l pm dq s mm hmd _ (by first | exact fun h1 h2 => ⟨h1, h2⟩ | exact fun h1 h2 => ⟨rfl, h1, h2⟩) $$ HMd Hkw
       try wp_auto
       wp_apply wp_SizeVarint
       try wp_auto
       ihave Hm : smOptCC pm dq s.metadata $$ [Hm]
       · rw [hmd]; iunfold smOptCC; iexact Hm)
  all_goals ihave %Hul := ownSlice_len _ _ _ $$ HUs
  -- the cache stored (into the invariant, which keeps the flag's claim, and sets it when the snapshot is
  -- frozen), the size returned
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : snapSize s < 2 ^ 63 → sint.Z M = snapSize s := by
      intro hsz
      subst hM
      try clear Hif
      simp only [snapSize, hdt, hmd, optBytesSize, lenSize] at hsz ⊢
      try (obtain ⟨hkw, hku⟩ := eqW64OfSint k _ (Hk (by omega))
           subst hkw
           rw [hku])
      rw [models_lab.pbcodec.w64OfNat us.len s.uf.length (models_lab.pbcodec.uintOfSint _ _ Hul)]
      try rw [models_lab.pbcodec.uintOfSint ds.len d.length Hdl]
      try rw [models_lab.pbcodec.w64OfNat ds.len d.length (models_lab.pbcodec.uintOfSint _ _ Hdl)]
      try generalize varintSize (metaSize mm) = A at hsz ⊢
      try generalize varintSize d.length = D at hsz ⊢
      simp only [W64, ← BitVec.ofInt_add]
      rw [← W64, models_lab.pbcodec.sintW64 _ (by omega) (by omega)]
      omega
    rw [← hM] at Hif ⊢
    ihave HR : ownSnapCC l dq s $$ [HD Hd HM Hm]
    · iapply (ownSnapCC_fold l dq s _ _ Hl) $$ HD Hd HM Hm Hpb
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
    imod pbCacheSt_store raftpb.Snapshot l _ γ sc' o' _ _
        (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
          (key hsz))
        _ (ownSnapCC_agree l dq s) (dq = DFrac.discard)
        (fun h => by subst h; exact ownSnapCC_pbCells l s) $$ Hg HR with ⟨⟨%o'', Hg⟩, HR, Hrf⟩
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
        | (iunfold rsnapFresh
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
