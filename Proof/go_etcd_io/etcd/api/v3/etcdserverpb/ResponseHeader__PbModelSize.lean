/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/ResponseHeader__PbModelSize.lean`: as
`PutRequest`'s frozen one (`PutRequest__PbModelSize.lean`), over five varint fields.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbSizeStep
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 40000000 in
theorem ResponseHeader.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := hdrRoC_cells l c $$ Hro
  iunfold hdrRoC at Hro
  icases Hro with ⟨%Hl, #Hc, #Hpb, %Huf⟩
  iunfold hdrCells at Hc
  iunfold hdrFields at Hc
  icases Hc with ⟨#H1, #H2, #H3, #H4, #H5⟩
  iunfold hdrFresh at Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.ResponseHeader l c.uf (hdrSize c) fr $$ Hpb Hfr
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  iunfold pbCacheInv at Hinv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached: the size cache, from the invariant (the size, for a caller holding the witness)
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.ResponseHeader l c.uf γ sc o (hdrSize c) fr $$ Ho Hset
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
  · iapply HΦ
    isplitr
    · ipureintro
      intro h hsz
      have hfr : fr = true := by
        rcases h with h | h
        · cases h
        · exact h
      obtain ⟨hsc, -⟩ := Hfsc hfr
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
  -- the size, field by field: the running size joined after each field (`wp_join`), the sum of
  -- the fields so far (`pbSz_*`)
  all_goals try wp_auto
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜EtcdPb.hdrSize c < 2 ^ 63 → sint.Z nv = ((0 : Nat) : Int)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  all_goals imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ m with #m
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.hdrSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.varSize c.clusterId : Nat) : Int)⌝) at next with [n] as ⟨%nv1, n, %Hn1⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_varX _ _ c.clusterId _ (by assumption) (by unfold EtcdPb.hdrSize; omega) Hn0)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_var0 _ _ c.clusterId _ (by first | rfl | assumption | simp_all) Hn0)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.hdrSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.varSize c.clusterId + EtcdPb.varSize c.memberId : Nat) : Int)⌝) at next with [n] as ⟨%nv2, n, %Hn2⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_varX _ _ c.memberId _ (by assumption) (by unfold EtcdPb.hdrSize; omega) Hn1)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_var0 _ _ c.memberId _ (by first | rfl | assumption | simp_all) Hn1)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.hdrSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.varSize c.clusterId + EtcdPb.varSize c.memberId + EtcdPb.varSize c.revision : Nat) : Int)⌝) at next with [n] as ⟨%nv3, n, %Hn3⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_varX _ _ c.revision _ (by assumption) (by unfold EtcdPb.hdrSize; omega) Hn2)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_var0 _ _ c.revision _ (by first | rfl | assumption | simp_all) Hn2)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.hdrSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.varSize c.clusterId + EtcdPb.varSize c.memberId + EtcdPb.varSize c.revision + EtcdPb.varSize c.raftTerm : Nat) : Int)⌝) at next with [n] as ⟨%nv4, n, %Hn4⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_varX _ _ c.raftTerm _ (by assumption) (by unfold EtcdPb.hdrSize; omega) Hn3)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_var0 _ _ c.raftTerm _ (by first | rfl | assumption | simp_all) Hn3)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.hdrSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.varSize c.clusterId + EtcdPb.varSize c.memberId + EtcdPb.varSize c.revision + EtcdPb.varSize c.raftTerm + EtcdPb.varSize c.leaderId : Nat) : Int)⌝) at next with [n] as ⟨%nv5, n, %Hn5⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_varX _ _ c.leaderId _ (by assumption) (by unfold EtcdPb.hdrSize; omega) Hn4)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_var0 _ _ c.leaderId _ (by first | rfl | assumption | simp_all) Hn4)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals
    have hul : uint.nat us.len = c.uf.length := models_lab.pbcodec.uintOfSint _ _ Hul
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : EtcdPb.hdrSize c < 2 ^ 63 → sint.Z M = EtcdPb.hdrSize c := by
      rw [hM]
      exact pbSz_end _ _ c.uf _ us.len hul (by unfold EtcdPb.hdrSize; omega) Hn5
    rw [← hM] at Hif ⊢
    wp_apply (wp_StoreInt32 _ _)
    iinv Hinv with >Hi Hclose
    icases Hi with ⟨%st', %sc', %o', Hst, Hsc, Ho⟩
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
    iintro Hclose2
    inext
    iexists sc'
    iframe Hsc
    iintro Hsc
    imod Hclose2 with -
    imod pbCacheSt_store_set etcdserverpb.ResponseHeader l _ γ sc' o' _ _
        (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
          (key hsz)) $$ Ho Hcells with ⟨%o'', Ho, Hrf⟩
    imod Hclose $$ [Hst Hsc Ho] with -
    · inext; iexists st', _, o''; iframe
    imodintro
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro
      intro _ hsz
      exact key hsz
    · iintro %Hc
      unfold hdrFresh pbFresh pbCacheInv
      iexists γ
      iframe Hinv
      iapply Hrf
      ipureintro; exact Hc.2


set_option maxHeartbeats 40000000 in
/-- `specLent`: the uncached walk of `wp_proof`, over the lent fields; the store keeps the invariant by
`pbCacheSt_store_lent` (the flag, if set, froze cells that agree with the lent ones: `hdrFieldsQ_cells`). -/
theorem ResponseHeader.PbModelSize.wp_proofLent
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    ResponseHeader.PbModelSize.specLent (GF := GF) (hG := hG) := by
  intro l c dqI dqR
  wp_start as Hlent
  iunfold hdrLent at Hlent
  icases Hlent with ⟨%Hl, Hf, #Hpb, %Huf⟩
  iunfold hdrFieldsQ at Hf
  icases Hf with ⟨H1, H2, H3, H4, H5⟩
  ihave #Hpb' := Hpb
  iunfold pbMsg at Hpb'
  icases Hpb' with ⟨⟨%γ, #Hinv⟩, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  wp_auto; simp only [decide_eq_false Hl]; wp_auto
  -- the size, field by field: the running size joined after each field (`wp_join`), the sum of
  -- the fields so far (`pbSz_*`)
  all_goals try wp_auto
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜EtcdPb.hdrSize c < 2 ^ 63 → sint.Z nv = ((0 : Nat) : Int)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  all_goals imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ m with #m
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.hdrSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.varSize c.clusterId : Nat) : Int)⌝ ∗
          "H1" ∷ l.[etcdserverpb.ResponseHeader, go!"ClusterId"] ↦{dqI} c.clusterId) at next with [n H1] as ⟨%nv1, n, %Hn1, H1⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_varX _ _ c.clusterId _ (by assumption) (by unfold EtcdPb.hdrSize; omega) Hn0)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_var0 _ _ c.clusterId _ (by first | rfl | assumption | simp_all) Hn0)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.hdrSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.varSize c.clusterId + EtcdPb.varSize c.memberId : Nat) : Int)⌝ ∗
          "H2" ∷ l.[etcdserverpb.ResponseHeader, go!"MemberId"] ↦{dqI} c.memberId) at next with [n H2] as ⟨%nv2, n, %Hn2, H2⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_varX _ _ c.memberId _ (by assumption) (by unfold EtcdPb.hdrSize; omega) Hn1)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_var0 _ _ c.memberId _ (by first | rfl | assumption | simp_all) Hn1)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.hdrSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.varSize c.clusterId + EtcdPb.varSize c.memberId + EtcdPb.varSize c.revision : Nat) : Int)⌝ ∗
          "H3" ∷ l.[etcdserverpb.ResponseHeader, go!"Revision"] ↦{dqR} c.revision) at next with [n H3] as ⟨%nv3, n, %Hn3, H3⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_varX _ _ c.revision _ (by assumption) (by unfold EtcdPb.hdrSize; omega) Hn2)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_var0 _ _ c.revision _ (by first | rfl | assumption | simp_all) Hn2)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.hdrSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.varSize c.clusterId + EtcdPb.varSize c.memberId + EtcdPb.varSize c.revision + EtcdPb.varSize c.raftTerm : Nat) : Int)⌝ ∗
          "H4" ∷ l.[etcdserverpb.ResponseHeader, go!"RaftTerm"] ↦{dqI} c.raftTerm) at next with [n H4] as ⟨%nv4, n, %Hn4, H4⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_varX _ _ c.raftTerm _ (by assumption) (by unfold EtcdPb.hdrSize; omega) Hn3)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_var0 _ _ c.raftTerm _ (by first | rfl | assumption | simp_all) Hn3)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.hdrSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.varSize c.clusterId + EtcdPb.varSize c.memberId + EtcdPb.varSize c.revision + EtcdPb.varSize c.raftTerm + EtcdPb.varSize c.leaderId : Nat) : Int)⌝ ∗
          "H5" ∷ l.[etcdserverpb.ResponseHeader, go!"LeaderId"] ↦{dqI} c.leaderId) at next with [n H5] as ⟨%nv5, n, %Hn5, H5⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_varX _ _ c.leaderId _ (by assumption) (by unfold EtcdPb.hdrSize; omega) Hn4)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_var0 _ _ c.leaderId _ (by first | rfl | assumption | simp_all) Hn4)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals
    have hul : uint.nat us.len = c.uf.length := models_lab.pbcodec.uintOfSint _ _ Hul
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : EtcdPb.hdrSize c < 2 ^ 63 → sint.Z M = EtcdPb.hdrSize c := by
      rw [hM]
      exact pbSz_end _ _ c.uf _ us.len hul (by unfold EtcdPb.hdrSize; omega) Hn5
    rw [← hM] at Hif ⊢
    wp_apply (wp_StoreInt32 _ _)
    iinv Hinv with >Hi Hclose
    icases Hi with ⟨%st', %sc', %o', Hst, Hsc, Ho⟩
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
    iintro Hclose2
    inext
    iexists sc'
    iframe Hsc
    iintro Hsc
    imod Hclose2 with -
    imod pbCacheSt_store_lent etcdserverpb.ResponseHeader l _ γ sc' o' _ _
        (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
          (key hsz)) _ _ (hdrFieldsQ_cells l dqI dqR _)
        $$ Ho [H1 H2 H3 H4 H5] with ⟨Hf, %o'', Ho⟩
    · iunfold hdrFieldsQ; iframe H1 H2 H3 H4 H5
    imod Hclose $$ [Hst Hsc Ho] with -
    · inext; iexists st', _, o''; iframe
    imodintro
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro
      exact key
    · iunfold hdrLent
      iframe Hf Hpb
      isplitr
      · ipureintro; exact Hl
      · ipureintro; exact Huf

end proof

end EtcdGrove
end Perennial
