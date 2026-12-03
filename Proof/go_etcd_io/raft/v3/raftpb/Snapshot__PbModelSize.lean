/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/Snapshot__PbModelSize.lean`: cached, the size cache is loaded
from the snapshot's `protobuf` invariant (`pbMsg`, the cache mode `Any`) and, if above 0, returned less one;
otherwise `Data` adds its tag, length and bytes, the metadata its tag, its size's varint and its size
(`SnapshotMetadata.PbModelSize`, at the same `cached`: uncached, `metaSize`), then the unknown fields'
length: `snapSize`; the cache is stored into the invariant. As `SnapshotMetadata`'s.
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
  intro l dq s cached
  obtain ⟨Q, hQ⟩ : ∃ Q : Prop, Q = (cached = false) := ⟨_, rfl⟩
  rw [← hQ]
  rcases s with ⟨dt, md, u⟩
  wp_start as Hm
  iunfold ownSnapCC at Hm
  icases Hm with ⟨%ds, %pm, %Hl, HD, Hd, HM, Hm, #Hpb⟩
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨⟨%γ, #Hinv⟩, ⟨%us, #HU, #HUs⟩, %Huf⟩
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
      · iapply (ownSnapCC_fold l dq ⟨dt, md, u⟩ ds pm Hl) $$ HD Hd HM Hm Hpb
      ipureintro; intro h; subst hQ; cases h)
  -- `Data`
  all_goals rcases dt with _ | d
  all_goals (iunfold bytesCC at Hd; try simp only)
  all_goals first
    | (icases Hd with %Hds; subst Hds; wp_auto
       ihave Hd : bytesCC slice.nil dq none $$ []
       · iunfold bytesCC; ipureintro; rfl)
    | (icases Hd with ⟨%Hds, Hd⟩
       ihave %Hdl := ownSlice_len _ _ _ $$ Hd
       try wp_auto
       simp only [Hds, _root_.decide_false, Bool.not_false]
       wp_auto
       wp_apply wp_SizeVarint
       ihave Hd : bytesCC ds dq (some d) $$ [Hd]
       · iunfold bytesCC; simp only; iframe; ipureintro; exact Hds)
  -- the metadata
  all_goals rcases md with _ | mm
  all_goals (iunfold smOptCC at Hm; try simp only)
  all_goals first
    | (icases Hm with %Hpm; subst Hpm; wp_auto
       ihave Hm : smOptCC null dq none $$ []
       · iunfold smOptCC; ipureintro; rfl)
    | (ihave %Hpm := smPtsCC_ne_null _ _ _ $$ Hm
       simp only [decide_eq_false Hpm, Bool.not_false]
       wp_auto
       wp_apply (wp_SizeSM pm _ mm _) $$ [$Hm] as %k ⟨Hm, %Hk⟩
       try wp_auto
       wp_apply wp_SizeVarint
       try wp_auto
       ihave Hm : smOptCC pm dq (some mm) $$ [Hm]
       · iunfold smOptCC; iexact Hm)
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
    · iapply (ownSnapCC_fold l dq ⟨_, _, u⟩ _ _ Hl) $$ HD Hd HM Hm Hpb
    ipureintro
    intro hq hsz
  all_goals
    try clear Hif
    simp only [snapSize, optBytesSize, lenSize] at hsz ⊢
    try (obtain ⟨hkw, hku⟩ := eqW64OfSint k _ (Hk (by subst hQ; exact hq) (by omega))
         subst hkw
         rw [hku])
    rw [models_lab.pbcodec.w64OfNat us.len u.length (models_lab.pbcodec.uintOfSint _ _ Hul)]
    try rw [models_lab.pbcodec.uintOfSint ds.len d.length Hdl]
    try rw [models_lab.pbcodec.w64OfNat ds.len d.length (models_lab.pbcodec.uintOfSint _ _ Hdl)]
    try generalize varintSize (metaSize mm) = A at hsz ⊢
    try generalize varintSize d.length = D at hsz ⊢
    simp only [W64, ← BitVec.ofInt_add]
    rw [← W64, models_lab.pbcodec.sintW64 _ (by omega) (by omega)]
    omega

end proof

end EtcdGrove
end Perennial
