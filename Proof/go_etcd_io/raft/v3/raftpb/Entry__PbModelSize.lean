/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/Entry__PbModelSize.lean`: cached, the size cache is loaded
from the entry's `protobuf` invariant (`pbMsg`, the cache mode `Any`) and, if above 0, returned less
one; otherwise each set field adds its tag (one byte) and value (`pbcodec.SizeVarint`, a `bytes`
field's length too), then the unknown fields' length (frozen beside the invariant, a non-atomic
load): `entrySize`, field by field; the cache is stored into the invariant. As `walpb.Record`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.Entry__PbModelSize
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

set_option maxHeartbeats 1000000 in
theorem raftpb.Entry.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    raftpb.Entry.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached hsz
  wp_start as #Hro
  iunfold entRoC at Hro
  icases Hro with ⟨%pt, %pi, %pty, %ds, %Hl, #HT, #HTc, #HI, #HIc, #HY, #HYc, #HD, #HDc, #Hpb⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨#Hinv, ⟨%us, #HU, #HUs⟩, %Huf⟩
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached: the size cache, from the invariant
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, Hst, Hsc⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
  iintro Hclose2
  inext
  iexists sc
  iframe Hsc
  iintro Hsc
  imod Hclose2 with -
  imod Hclose $$ [Hst Hsc] with -
  · inext; iexists st, sc; iframe
  imodintro
  wp_auto
  wp_if_destruct
  all_goals first
    | (iapply HΦ; ipureintro; intro h; cases h)
    | skip
  -- the size, field by field (both the uncached call and a cached one whose cache is 0)
  all_goals rcases c with ⟨_ | t, _ | k, _ | y, _ | d, u⟩
  all_goals simp only at Huf hsz ⊢
  all_goals (iunfold optCell at HYc; simp only)
  all_goals first
    | (icases HYc with %Hpy; subst Hpy; wp_auto)
    | (ihave %Hpy := typedPointsto_not_null pty _ _ $$ HYc
       simp only [decide_eq_false Hpy, Bool.not_false]
       wp_auto
       wp_apply wp_SizeVarint)
  all_goals (iunfold optCell at HTc; simp only)
  all_goals first
    | (icases HTc with %Hpt; subst Hpt; wp_auto)
    | (ihave %Hpt := typedPointsto_not_null pt _ _ $$ HTc
       simp only [decide_eq_false Hpt, Bool.not_false]
       wp_auto
       wp_apply wp_SizeVarint)
  all_goals (iunfold optCell at HIc; simp only)
  all_goals first
    | (icases HIc with %Hpi; subst Hpi; wp_auto)
    | (ihave %Hpi := typedPointsto_not_null pi _ _ $$ HIc
       simp only [decide_eq_false Hpi, Bool.not_false]
       wp_auto
       wp_apply wp_SizeVarint)
  all_goals (iunfold bytesC at HDc; simp only)
  all_goals first
    | (icases HDc with %Hds; subst Hds; wp_auto)
    | (icases HDc with ⟨%Hds, #Hd⟩
       ihave %Hdl := ownSlice_len _ _ _ $$ Hd
       simp only [decide_eq_false Hds, Bool.not_false]
       wp_auto
       wp_apply wp_SizeVarint)
  all_goals ihave %Hul := ownSlice_len _ _ _ $$ HUs
  -- the cache stored (into the invariant), the size returned
  all_goals wp_if_destruct
  all_goals
    wp_apply (wp_StoreInt32 _ _)
    iinv Hinv with >Hi Hclose
    icases Hi with ⟨%st, %sc, Hst, Hsc⟩
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
    iintro Hclose2
    inext
    iexists sc
    iframe Hsc
    iintro Hsc
    imod Hclose2 with -
    imod Hclose $$ [Hst Hsc] with -
    · inext; iexists st, _; iframe
    imodintro
    wp_auto
    iapply HΦ
    ipureintro
    intro _
  all_goals
    try clear Hif
    have e : ∀ x : w64, (uint.Z x).toNat = uint.nat x := fun _ => rfl
    simp only [entrySize, optVarintSize, Option.map, e] at hsz ⊢
    rw [models_lab.pbcodec.w64OfNat us.len u.length (models_lab.pbcodec.uintOfSint _ _ Hul)]
    try rw [models_lab.pbcodec.uintOfSint ds.len d.length Hdl]
    try rw [models_lab.pbcodec.w64OfNat ds.len d.length (models_lab.pbcodec.uintOfSint _ _ Hdl)]
    try generalize varintSize (uint.nat (W64 (sint.Z y))) = A at hsz ⊢
    try generalize varintSize (uint.nat t) = B at hsz ⊢
    try generalize varintSize (uint.nat k) = C at hsz ⊢
    try generalize varintSize d.length = D at hsz ⊢
    simp only [W64, ← BitVec.ofInt_add]
    rw [← W64, models_lab.pbcodec.sintW64 _ (by omega) (by omega)]
    omega

end proof

end EtcdGrove
end Perennial
