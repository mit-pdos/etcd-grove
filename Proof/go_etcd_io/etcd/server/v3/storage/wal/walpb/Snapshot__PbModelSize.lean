/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/walpb/Snapshot__PbModelSize.lean`: cached, the
size cache is loaded from the snapshot's `protobuf` invariant (`snapHidden`, raft's `pbMsg`) and, if above
0, returned less one; otherwise `Index` and `Term` add their tags and varints, the conf state its tag, its
size's varint and its size (raft's `ConfState.PbModelSize` on `walCsRoC_csPtsCC`, at the same `cached`:
uncached, `csSize`), then the unknown fields' length (frozen beside the invariant): `walSnapSize`
(`walSnapSize_eq`); the cache is stored into the invariant (the carrier `False`: any store keeps it). As
raft's `SnapshotMetadata`'s.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__PbModelSize
public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__PbModelSize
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
  intro l c cached
  obtain ⟨Q, hQ⟩ : ∃ Q : Prop, Q = (cached = false) := ⟨_, rfl⟩
  rw [← hQ]
  rcases c with ⟨ix, tm, cs, u⟩
  wp_start as Hm
  iunfold walSnapRoC at Hm
  icases Hm with ⟨%pi, %pt, %pc, %Hl, #HI, #HIc, #HT, #HTc, #HC, #Hc, #Hpb⟩
  iunfold snapHidden at Hpb
  iunfold pbMsg at Hpb
  icases Hpb with ⟨⟨%γ, #Hinv⟩, ⟨%us, #HU, #HUs⟩, %Huf⟩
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
      ipureintro; intro h; subst hQ; cases h)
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
       wp_apply (wp_SizeCS pc _ w.toCSC _ _) $$ [$Hcc] as %k ⟨-, %Hk⟩
       try wp_auto
       wp_apply wp_SizeVarint
       try wp_auto)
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
    ipureintro
    intro hq hsz
  all_goals
    try clear Hif
    rw [walSnapSize_eq] at hsz ⊢
    have e : ∀ x : w64, (uint.Z x).toNat = uint.nat x := fun _ => rfl
    simp only [WalSnapC.csC, Option.map, optW64Size, optVarintSize, lenSize, e] at hsz ⊢
    try (obtain ⟨hkw, hku⟩ := eqW64OfSint k _ (Hk (by subst hQ; exact hq) (by omega))
         subst hkw
         rw [hku])
    rw [models_lab.pbcodec.w64OfNat us.len u.length (models_lab.pbcodec.uintOfSint _ _ Hul)]
    try generalize varintSize (csSize w.toCSC) = A at hsz ⊢
    try generalize varintSize (uint.nat i) = B at hsz ⊢
    try generalize varintSize (uint.nat t) = C at hsz ⊢
    simp only [W64, ← BitVec.ofInt_add]
    rw [← W64, models_lab.pbcodec.sintW64 _ (by omega) (by omega)]
    omega

end proof

end EtcdGrove
end Perennial
