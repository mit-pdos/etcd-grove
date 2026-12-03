/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/SnapshotMetadata__PbModelSize.lean`: cached, the size cache is
loaded from the metadata's `protobuf` invariant (`pbMsg`, the cache mode `Any`) and, if above 0, returned
less one; otherwise the conf state adds its tag, its size's varint and its size (`ConfState.PbModelSize`, at
the same `cached`: uncached, `csSize`), `Index` and `Term` their tags and varints, then the unknown fields'
length: `metaSize`; the cache is stored into the invariant. As `ConfChangeV2`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__PbModelSize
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
  intro l dq m cached
  obtain ⟨Q, hQ⟩ : ∃ Q : Prop, Q = (cached = false) := ⟨_, rfl⟩
  rw [← hQ]
  rcases m with ⟨cs, ix, tm, u⟩
  wp_start as Hm
  iunfold smPtsCC at Hm
  icases Hm with ⟨%pc, %pi, %pt, %Hl, HC, Hc, HI, #HIc, HT, #HTc, #Hpb⟩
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
      · iapply (smPtsCC_fold l dq ⟨cs, ix, tm, u⟩ pc pi pt Hl) $$ HC Hc HI HIc HT HTc Hpb
      ipureintro; intro h; subst hQ; cases h)
  -- the conf state
  all_goals rcases cs with _ | c
  all_goals (iunfold csOptCC at Hc; try simp only)
  all_goals first
    | (icases Hc with %Hpc; subst Hpc; wp_auto)
    | (icases Hc with (Hc | Hc))
  all_goals try (
    ihave %Hpc := csPtsCC_ne_null _ _ _ _ $$ Hc
    simp only [decide_eq_false Hpc, Bool.not_false]
    wp_auto
    wp_apply (wp_SizeCS pc _ c _ _ false) $$ [$Hc] as %k ⟨Hc, %Hk, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    try wp_auto
    wp_apply wp_SizeVarint
    try wp_auto)
  -- `Index`, `Term`
  all_goals rcases ix with _ | i
  all_goals ihave #HIc' := HIc
  all_goals (try (iunfold optCell at HIc'; simp only))
  all_goals first
    | (icases HIc' with %Hpi; subst Hpi; wp_auto)
    | (ihave %Hpi := typedPointsto_not_null pi _ _ $$ HIc'
       simp only [decide_eq_false Hpi, Bool.not_false]
       wp_auto
       wp_apply wp_SizeVarint)
  all_goals rcases tm with _ | t
  all_goals ihave #HTc' := HTc
  all_goals (try (iunfold optCell at HTc'; simp only))
  all_goals first
    | (icases HTc' with %Hpt; subst Hpt; wp_auto)
    | (ihave %Hpt := typedPointsto_not_null pt _ _ $$ HTc'
       simp only [decide_eq_false Hpt, Bool.not_false]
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
    · first
        | (iapply (smPtsCC_fold l dq ⟨_, _, _, u⟩ _ _ _ Hl) $$ HC [] HI HIc HT HTc Hpb
           iunfold csOptCC; ipureintro; rfl)
        | (iapply (smPtsCC_fold l dq ⟨some c, _, _, u⟩ _ _ _ Hl) $$ HC [Hc] HI HIc HT HTc Hpb
           iunfold csOptCC
           first | (ileft; iexact Hc) | (iright; iexact Hc))
    ipureintro
    intro hq hsz
  all_goals
    try clear Hif
    have e : ∀ x : w64, (uint.Z x).toNat = uint.nat x := fun _ => rfl
    simp only [metaSize, optW64Size, optVarintSize, lenSize, Option.map, e] at hsz ⊢
    try (obtain ⟨hkw, hku⟩ := eqW64OfSint k _ (Hk (Or.inl (by subst hQ; exact hq)) (by omega))
         subst hkw
         rw [hku])
    rw [models_lab.pbcodec.w64OfNat us.len u.length (models_lab.pbcodec.uintOfSint _ _ Hul)]
    try generalize varintSize (csSize c) = A at hsz ⊢
    try generalize varintSize (uint.nat i) = B at hsz ⊢
    try generalize varintSize (uint.nat t) = C at hsz ⊢
    simp only [W64, ← BitVec.ofInt_add]
    rw [← W64, models_lab.pbcodec.sintW64 _ (by omega) (by omega)]
    omega

end proof

end EtcdGrove
end Perennial
