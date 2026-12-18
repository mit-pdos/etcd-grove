/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/ConfChange__PbModelSize.lean`: cached, the size cache is
loaded from the conf change's `protobuf` invariant (`pbMsg`, the cache mode `Any`) and, if above 0, returned
less one; otherwise each set field adds its tag (one byte) and value (`pbcodec.SizeVarint`, a `bytes` field's length too), then the
unknown fields' length (frozen beside the invariant, a non-atomic load): `cc1Size`, field by field;
the cache is stored into the invariant. As `Entry`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.ConfChange__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32

@[expose] public section

-- Build speed: the unused-variables linter cost 1.2s of this module's CPU (2026-12-18; notes/STATUS.md,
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

set_option maxHeartbeats 1000000 in
theorem raftpb.ConfChange.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    raftpb.ConfChange.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l dq c cached
  wp_start as Hm
  iunfold cc1PtsC at Hm
  icases Hm with ⟨%pi, %pt, %pn, %cs, %Hl, HI, #HIc, HT, #HTc, HN, #HNc, HC, #HCc, #Hpb⟩
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨⟨%γ, #Hinv⟩, ⟨%us, #HU, #HUs⟩, %Huf⟩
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
    | (iapply HΦ
       isplitl
       · iapply (cc1PtsC_fold l dq c pi pt pn cs Hl) $$ HI HIc HT HTc HN HNc HC HCc Hpb
       ipureintro; intro h; cases h)
    | skip
  -- the size, field by field (both the uncached call and a cached one whose cache is 0)
  all_goals rcases c with ⟨_ | i, _ | y, _ | k, _ | d, u⟩
  all_goals simp only at Huf ⊢
  all_goals ihave #HIc' := HIc
  all_goals ihave #HTc' := HTc
  all_goals ihave #HNc' := HNc
  all_goals ihave #HCc' := HCc
  all_goals (try (iunfold optCell at HIc'; simp only))
  all_goals (try (iunfold optCell at HTc'; simp only))
  all_goals (try (iunfold optCell at HNc'; simp only))
  all_goals (try (iunfold bytesC at HCc'; simp only))
  all_goals first
    | (icases HIc' with %Hpi; subst Hpi; wp_auto)
    | (ihave %Hpi := typedPointsto_not_null pi _ _ $$ HIc'
       simp only [decide_eq_false Hpi, Bool.not_false]
       wp_auto
       wp_apply wp_SizeVarint)
  all_goals first
    | (icases HTc' with %Hpy; subst Hpy; wp_auto)
    | (ihave %Hpy := typedPointsto_not_null pt _ _ $$ HTc'
       simp only [decide_eq_false Hpy, Bool.not_false]
       wp_auto
       wp_apply wp_SizeVarint)
  all_goals first
    | (icases HNc' with %Hpn; subst Hpn; wp_auto)
    | (ihave %Hpn := typedPointsto_not_null pn _ _ $$ HNc'
       simp only [decide_eq_false Hpn, Bool.not_false]
       wp_auto
       wp_apply wp_SizeVarint)
  all_goals first
    | (icases HCc' with %Hcs; subst Hcs; wp_auto)
    | (icases HCc' with ⟨%Hcs, #Hd⟩
       ihave %Hdl := ownSlice_len _ _ _ $$ Hd
       simp only [decide_eq_false Hcs, Bool.not_false]
       wp_auto
       wp_apply wp_SizeVarint)
  all_goals ihave %Hul := ownSlice_len _ _ _ $$ HUs
  -- the cache stored (into the invariant), the size returned
  all_goals wp_if_destruct
  all_goals
    wp_apply (wp_StoreInt32 _ _)
    iinv Hinv with >Hi Hclose
    try (exact CoPset.subseteq_top)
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
    isplitl
    · iapply (cc1PtsC_fold l dq ⟨_, _, _, _, _⟩ _ _ _ _ Hl) $$ HI HIc HT HTc HN HNc HC HCc Hpb
    ipureintro
    intro _ hsz
  all_goals
    try clear Hif
    have e : ∀ x : w64, (uint.Z x).toNat = uint.nat x := fun _ => rfl
    simp only [cc1Size, optVarintSize, optLenSize, Option.map, e, ← enumNat_eq] at hsz ⊢
    rw [models_lab.pbcodec.w64OfNat us.len u.length (models_lab.pbcodec.uintOfSint _ _ Hul)]
    try rw [models_lab.pbcodec.uintOfSint cs.len d.length Hdl]
    try rw [models_lab.pbcodec.w64OfNat cs.len d.length (models_lab.pbcodec.uintOfSint _ _ Hdl)]
    try generalize varintSize (uint.nat (W64 (sint.Z y))) = A at hsz ⊢
    try generalize varintSize (uint.nat i) = B at hsz ⊢
    try generalize varintSize (uint.nat k) = C at hsz ⊢
    try generalize varintSize d.length = D at hsz ⊢
    simp only [W64, ← BitVec.ofInt_add]
    rw [← W64, models_lab.pbcodec.sintW64 _ (by omega) (by omega)]
    omega

end proof

end EtcdGrove
end Perennial
