/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/HardState__PbModelSize.lean`: cached, the size cache is loaded
from the hard state's `protobuf` invariant (`pbMsg`, the cache mode `Any`) and, if above 0, returned less
one; otherwise each set field adds its tag (one byte) and value (`pbcodec.SizeVarint`), then the unknown fields' length (frozen beside the invariant, a non-atomic
load): `hsSize`, field by field; the cache is stored into the invariant. As `raftpb.Entry`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.HardState__PbModelSize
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
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.raftpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 1000000 in
theorem raftpb.HardState.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    raftpb.HardState.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached hsz
  wp_start as #Hro
  iunfold hsRoC at Hro
  iunfold hsCells at Hro
  icases Hro with ⟨⟨%pt, %pv, %pc, %Hl, #HT, #HTc, #HV, #HVc, #HC, #HCc⟩, #Hpb⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨⟨%γ, #Hinv⟩, ⟨%us, #HU, #HUs⟩, %Huf⟩
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached: the size cache, from the invariant
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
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
  all_goals first
    | (iapply HΦ; ipureintro; intro h; cases h)
    | skip
  -- the size, field by field (both the uncached call and a cached one whose cache is 0)
  all_goals rcases c with ⟨_ | t, _ | v, _ | k, u⟩
  all_goals simp only at Huf hsz ⊢
  all_goals (iunfold optCell at HTc; simp only)
  all_goals first
    | (icases HTc with %Hpt; subst Hpt; wp_auto)
    | (ihave %Hpt := typedPointsto_not_null pt _ _ $$ HTc
       simp only [decide_eq_false Hpt, Bool.not_false]
       wp_auto
       wp_apply wp_SizeVarint)
  all_goals (iunfold optCell at HVc; simp only)
  all_goals first
    | (icases HVc with %Hpv; subst Hpv; wp_auto)
    | (ihave %Hpv := typedPointsto_not_null pv _ _ $$ HVc
       simp only [decide_eq_false Hpv, Bool.not_false]
       wp_auto
       wp_apply wp_SizeVarint)
  all_goals (iunfold optCell at HCc; simp only)
  all_goals first
    | (icases HCc with %Hpc; subst Hpc; wp_auto)
    | (ihave %Hpc := typedPointsto_not_null pc _ _ $$ HCc
       simp only [decide_eq_false Hpc, Bool.not_false]
       wp_auto
       wp_apply wp_SizeVarint)
  all_goals ihave %Hul := ownSlice_len _ _ _ $$ HUs
  -- the cache stored (into the invariant), the size returned
  all_goals wp_if_destruct
  all_goals
    wp_apply (wp_StoreInt32 _ _)
    iinv Hinv with >Hi Hclose
    icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
    iintro Hclose2
    inext
    iexists sc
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
    intro _
  all_goals
    try clear Hif
    have h1 : ∀ n, n < 128 → (varintEnc n).length = 1 := fun n h => by simp [Wire.varintEnc_lt128 h]
    simp only [hsSize, hsEnc, WalEnc.optVarintField, Option.map, List.length_append, List.length_nil,
      h1 (1 * 8) (by decide), h1 (2 * 8) (by decide), h1 (3 * 8) (by decide)] at hsz ⊢
    try simp only [varintSize] at ⊢
    rw [models_lab.pbcodec.w64OfNat us.len u.length (models_lab.pbcodec.uintOfSint _ _ Hul)]
    try generalize (varintEnc (uint.nat t)).length = B at hsz ⊢
    try generalize (varintEnc (uint.nat v)).length = C at hsz ⊢
    try generalize (varintEnc (uint.nat k)).length = D at hsz ⊢
    simp only [W64, ← BitVec.ofInt_add]
    rw [← W64, models_lab.pbcodec.sintW64 _ (by omega) (by omega)]
    omega

end proof

end EtcdGrove
end Perennial
