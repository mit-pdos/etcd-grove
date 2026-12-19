/-
The proof of `Spec/go_etcd_io/etcd/server/v3/lease/leasepb/Lease__PbModelSize.lean`: cached, the size
cache is loaded and, if above 0, returned less one; otherwise each non-zero field adds its tag (one
byte) and value (`pbcodec.SizeVarint`), then the unknown fields' length (nil: 0): the length of
`lease.leaseEnc`; the cache is stored. As `raftpb.HardState`'s, the message owned.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.leasepb.Lease__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.Varint

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.leasepb.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 1000000 in
theorem leasepb.Lease.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    leasepb.Lease.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l v cached
  intro Huf
  wp_start as Hl
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hnn⟩
  iStructNamed Hl
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hnn]; wp_auto)
  rotate_left
  -- cached: the size cache
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
  iintro Hclose
  inext
  iexists v.sizeCache'
  iframe sizeCache
  iintro sizeCache
  imod Hclose with -
  imodintro
  wp_auto
  wp_if_destruct
  all_goals first
    | (iapply HΦ
       isplitl
       · iexists v.sizeCache'
         iapply typedPointsto_combine _ _ _ Hnn
         simp only [TypedPointsto.typedPointstoDef]
         iframe
       ipureintro; intro h; cases h)
    | skip
  -- the size, field by field (both the uncached call and a cached one whose cache is 0)
  all_goals
    wp_if_destruct
    all_goals ((try wp_auto); (try wp_apply wp_SizeVarint); (try wp_auto))
  all_goals
    wp_if_destruct
    all_goals ((try wp_auto); (try wp_apply wp_SizeVarint); (try wp_auto))
  all_goals
    wp_if_destruct
    all_goals ((try wp_auto); (try wp_apply wp_SizeVarint); (try wp_auto))
  -- the unknown fields (nil), the cache stored, the size returned
  all_goals
    have h1 := lease.varintSize_w64_le v.ID'
    have h2 := lease.varintSize_w64_le v.TTL'
    have h3 := lease.varintSize_w64_le v.RemainingTTL'
    have e := lease.leaseEnc_length_eq v.ID' v.TTL' v.RemainingTTL'
    simp only [Huf, slice.nil]
    wp_if_destruct
    all_goals
      wp_apply (wp_StoreInt32 _ _)
      iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
      iintro Hclose
      inext
      iexists v.sizeCache'
      iframe sizeCache
      iintro sizeCache
      imod Hclose with -
      imodintro
      wp_auto
      iapply HΦ
      isplitl
      · iexists _
        iapply typedPointsto_combine _ _ _ Hnn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      ipureintro
      intro _
      rw [e]
      by_cases a1 : v.ID' = 0 <;> by_cases a2 : v.TTL' = 0 <;>
        by_cases a3 : v.RemainingTTL' = 0 <;>
        first
          -- a combination the branch's own hypotheses (`v.ID' = W64 0`, ...) exclude
          | (exfalso
             first
               | exact absurd a1 ‹_› | exact absurd a2 ‹_› | exact absurd a3 ‹_›
               | exact a1 ‹_› | exact a2 ‹_› | exact a3 ‹_›)
          | (simp only [a1, a2, a3, ↓reduceIte]; word)

end proof

end EtcdGrove
end Perennial
