-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/NewRawNode.lean` (etc/copy-part.py; rerun it, do not edit).
/- Lean-first (no Rocq counterpart).

raft v3.7 (2026-10-16, stage R5): `newRaft` takes `InitialState` in D7's shape (the conf state a
record `csm`); `prevHardSt` is `r.hardState()`, a fresh read-only hard state (`hsRO`), which
`ownRawNode_intro` takes. Since 2026-10-16 (stage R8b) the result is the node open
(`rawNodeFresh`): `RestartNode` closes it with the ghost state, in either mode (the closing was
here until then). -/
module

public import KvRaft.Spec.go_etcd_io.raft.v3.NewRawNode
public import KvRaft.Spec.go_etcd_io.raft.v3.raft__softState
public import KvRaft.Spec.go_etcd_io.raft.v3.raft__hardState

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
open RawNodeOwnAccess

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- `newRaft`'s postcondition is the restarted follower's protocol state (`restartPState`). -/
private theorem newRaft_post_restart (hs : HardStateM) (σ : StorState) (s : NState) :
    (NStateWf s ∧
     s.term = hs.Term' ∧
     s.vote = hs.Vote' ∧
     s.lead = W64 0 ∧ s.role = .follower ∧
     s.votes = ∅ ∧ s.outbox = []) →
    s.logst.prev = σ.prev →
    s.logst.sents = σ.ents →
    s.logst.uents = [] →
    s.logst.committed = committedAfter σ.prev hs →
    s.rd.states = [] → s.rd.pend = [] →
    NStateRel s (restartPState hs σ) := by
  intro ⟨Hwf, Ht, Hv, Hl, Hr, Hvs, Ho⟩ Hp Hse Hue Hc Hst Hpd
  refine ⟨?_, Hwf⟩
  simp [toPState, restartPState, initPState, Ht, Hv, Hl, Hr, Hvs, Ho, Hp, Hse, Hue, Hc, proleRole,
    rdNL]
  cases h : s.rd
  simp_all

/-- `newRaft` restores the node from the storage; the new `RawNode` holds it with nothing handed
out (`rawNodeAt`). -/
theorem NewRawNode.wp_proof
    (wp_newRaft : newRaft.spec (GF := GF) (hG := hG))
    (wp_softState : raft.softState.spec (GF := GF) (hG := hG))
    (wp_hardState : raft.hardState.spec (GF := GF) (hG := hG)) :
    NewRawNode.spec (GF := GF) (hG := hG) := by
  intro c cv lok si sn σ hs csm R R' cs' γ vs Hvalid Hlok Hsto Hmi Hdpf Hros Hdccv Hmcs Hmms
    Hidx Hpend Hfr1 Hfr2 Hfl Hsg Hdt Hwrap Hrec Hhs Happ Hres Hlen Hcsok Hfresh Ht0
  wp_start as ⟨Hc, #Hlg, HR, HFI, HLI, HInit, Hcs0⟩
  wp_auto
  wp_apply wp_newRaft c cv lok si sn σ hs csm R R' cs' γ vs Hvalid Hlok Hsto Hmi Hdpf Hros Hdccv Hmcs Hmms
    Hidx Hpend Hfr1 Hfr2 Hfl Hsg Hdt Hwrap Hrec Hhs Happ Hres Hlen Hcsok Hfresh Ht0
    $$ [$Hc $Hlg $HR $HFI $HLI $HInit $Hcs0] as %r %s %cv' ⟨HR, Hphys, Hc, %HAW, %Hpost, #Hnc, Hcap⟩
  imod rawNodeOwn_of_pts «$r0_ptr» _ $$ «$r0» with «$r0»
  try wp_auto
  wp_apply wp_softState _ r cv.ID' s $$ Hphys as Hphys
  -- `prevSoftSt` points to a `SoftState` nobody writes again
  ipersist ss
  icases ownRaftPhysC_core _ r cv.ID' s $$ Hphys with ⟨Hcore, Hpb⟩
  wp_apply wp_hardState r cv.ID' s $$ Hcore as %hp ⟨#Hhp, Hcore⟩
  ihave #Hhp := hsROC_hsRO _ _ $$ Hhp
  ihave Hphys := Hpb $$ Hcore
  -- (2026-11-30) the node at the raised hard state (`raisedHs`), whose commit is the stored one's
  rw [show raisedTerm (plogLast σ.prev σ.ents) hs = (raisedHs (plogLast σ.prev σ.ents) hs).Term' from rfl,
    show raisedVote (plogLast σ.prev σ.ents) hs = (raisedHs (plogLast σ.prev σ.ents) hs).Vote' from rfl,
    ← committedAfter_raisedHs σ.prev (plogLast σ.prev σ.ents) hs] at Hpost
  generalize raisedHs (plogLast σ.prev σ.ents) hs = hs' at Hpost ⊢
  obtain ⟨Hwf, Ht, Hv, Hl, Hr, Hvs, Ho, Hpv, Hcq, Hp, Hse, Hue, Hsd, Hcm, Hap, Happ', Hun, Hsn, Hsg', Hlsn, Hgh,
    Hrst, Hrpd, Hsdr', Hdom, Hdtk, Hksn⟩ := Hpost
  have Hrel : NStateRel s (restartPState hs' σ) :=
    newRaft_post_restart hs' σ s ⟨Hwf, Ht, Hv, Hl, Hr, Hvs, Ho⟩ Hp Hse Hue Hcm Hrst Hrpd
  icases ownRaftPhysC_logwf _ r cv.ID' s $$ Hphys with ⟨%Hlw, Hphys⟩
  icases ownRaftPhysC_log_same _ r cv.ID' s $$ Hphys with ⟨Hlog, Hback⟩
  icases ownRaftLog_ready_wf _ _ $$ Hlog with ⟨%Hrw, Hlog⟩
  ihave Hphys := Hback $$ Hlog
  iapply HΦ $$ %«$r0_ptr» %interface.nil
  iframe HR Hnc
  iexists s, r
  isplitl [«$r0» Hphys]
  · unfold rawNodeAt
    iexists _, _, _
    simp only [named]
    iframe «$r0» Hphys ss Hhp
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; simp only; rw [HAW]
    isplitr
    · simp only; iapply ownSlice_nil
    isplitr
    · simp only; iapply ownSliceCap_nil
    ipureintro
    refine ⟨Hrel, ⟨Ht, Hv, Hr, Ho, Hrst, Hrpd⟩,
      ⟨Hp, Hse, Hue, Hsd, Hcm, Happ', Hap, Hun, Hsn, Hsg', Hdtk, Hksn⟩, by rw [Hgh], Hpv, Hsdr', Hdom,
      by simp only [hardstateVal, nodeHardstate]; rw [Ht, Hv, Hcm], ?_, ?_⟩
    · simp only [softstateVal, nodeSoftstate]; rw [Hr]; rfl
    · rw [Hue, Hse, Hp] at Hrw
      simp only [List.length_nil] at Hrw
      omega
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; exact ⟨Hlsn, by rw [Hgh], by rw [Hgh], Hcq⟩
  iexact Hcap

end proof

end EtcdGrove
end Perennial
