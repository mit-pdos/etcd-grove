-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/InvNodeRun.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Lean-first (no Rocq counterpart).

# `node.run`'s lemmas (2026-10-10)

What `run` (`Proof/node__run.lean`) needs of the `RawNode` it owns, beyond the `RawNode`
methods' specs: `run` also reads the raft struct directly (`r := n.rn.raft`): the leader
(`r.lead`, `r.Term` for its log line: `ownRawNode_lead` and the like, for each of the three
forms the node is in), the tracker's progress map (`ownRawNode_borrow`); and it calls
`r.Step` itself (`wp_rn_raft_Step_net`, `wp_rn_raft_Step_prop`, `RawNode.Step`'s and
`RawNode.Propose`'s calls of `raft.Step` on `ownRawNode`). A `Ready` it abandons stays
armed (`ownRawNodeReady_abandon_keep`: what of it `ownRawNodeIdle_ready` takes again), and
the tick channel's receive hands over a credit (`tick_rcv_au`).

**Raft v3.7 (2026-10-16, stage R5 of the retarget, `notes/decisions.md`, "The node layer over
pointer messages").** Ported from the old proof's file. What changed: `ownRawNode`'s conjuncts
(`Hhard`, the queue `pendList`, no `pendingOwn`); `ownRawNodeReady`'s handed-out messages are
`List QMsg` (D8) and `ownRawNodeReady_abandon_keep` takes them back at `readyDq`; `r.Step` takes
a message pointer, owned (`msgIn`), with the facts over its state (`wp_rn_raft_Step_net`: `NetMsgOk
id st`; `wp_rn_raft_Step_prop`: a stamped proposal, `st.msg.From' = id`, no proposed slices'
invariant: a conf-change entry's bytes are on the record, `propData_ccEnts` pure);
`r.applyConfChange` takes a `*pb.ConfChangeV2` (`ownConfChangeV2`, given back) and returns a fresh
`*pb.ConfState` (`csPts cs 1 … true`); the run loop's states over the new `Ready` fields
(`staleOk`/`freshOk`: `hsOptC` (canonical, 2026-11-17), `entsRO`, `readStatesPts`, `rd.Snapshot' = null`, the messages
handed out owned).

**D22 S-d4 (2026-10-21).** `run` steps a `MsgSnap` at a node that takes snapshots
(`wp_rn_raft_Step_net`'s snapshot case, `RawNode.Step`'s), and hands out a snapshot `Ready`: a
fresh `Ready` carries its loan (`freshOk`'s `rdSnapOut`), an abandoned one with a snapshot raises
`unst` (`ownRawNodeReady_abandon_keep`), so a stale one never has one; `runCfg`'s authority follows
the loan's committed log (`rsDlv`, `runCfg_extend`, `runCfg_advance`).
-/
module

public import RaftNoAx.Proof.go_etcd_io.raft.v3.AkFrame
public import GooseLang.NotCrashed
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeChan
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__Step
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__applyConfChange
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvRawnodeC
-- `Step.commit_mono`
public import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.Facts
import all RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeChan
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvRawnodeReady
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvApplyConf
public import RaftNoAx.Spec.go_etcd_io.raft.v3.RawNode__ProposeConfChange
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedUntracedRaftStep

@[expose] public section

-- Build speed: the unused-variables linter cost 0.5s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
open RawNodeOwnAccess

/-! ## Slices of length zero -/

section slices
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]

/-- What a slice's points-to says of the slice value alone: enough to make it again at
length zero (`ownSlice_of_shape`). -/
def SliceShape (s : GoSlice) (k : Nat) : Prop :=
  (s = slice.nil ∧ k = 0) ∨
  (s.ptr ≠ null ∧ sint.Z s.len = k ∧ sint.Z s.len ≤ sint.Z s.cap)

theorem ownSlice_shape (s : GoSlice) (dq : DFrac) (vs : List V) :
    (s ↦*{dq} vs : IProp GF) ⊢ ⌜SliceShape s vs.length⌝ := by
  iintro H
  ihave %Hlen := ownSlice_len s dq vs $$ H
  rw [ownSlice_unseal]; unfold ownSliceDef
  icases H with (%H | ⟨H, %Hc⟩)
  · ipureintro; left; exact ⟨H.1, by rw [H.2]; rfl⟩
  · ihave %Hnn := typedPointsto_not_null _ _ _ $$ H
    ipureintro
    right
    refine ⟨Hnn, ?_, Hc⟩
    rw [Hlen.1, show sint.nat s.len = (sint.Z s.len).toNat from rfl]
    have := Hlen.2
    omega

theorem ownSlice_of_shape (s : GoSlice) (dq : DFrac) (h : SliceShape s 0) :
    ⊢ (s ↦*{dq} ([] : List V) : IProp GF) := by
  rcases h with ⟨rfl, -⟩ | ⟨Hnn, Hl, Hc⟩
  · iapply ownSlice_nil
  · iapply ownSlice_empty dq s (by omega) (by omega)
    rw [show sint.Z s.len = 0 by omega] at *
    iapply array_empty _ _ Hnn

end slices

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-! ## The leader fields -/

/-- `r.lead` and `r.Term`, out of the raft struct and back. -/
theorem ownRaftPhys_lead (c : CfgM) (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c c.voters r id s -∗
      r.[raft, go!"lead"] ↦ s.lead ∗ r.[raft, go!"Term"] ↦ s.term ∗
      (r.[raft, go!"lead"] ↦ s.lead -∗ r.[raft, go!"Term"] ↦ s.term -∗
        ownRaftPhysCV c c.voters r id s) := by
  iintro H
  icases ownRaftPhysC_view c r id s $$ H with ⟨%rss, %sl1, %sl2, %ms1, %ms2, Hv⟩
  iNamed Hv
  isplitl [Hf_lead]
  · iexact Hf_lead
  isplitl [Hf_Term]
  · iexact Hf_Term
  iintro Hl Ht
  ihave H := Hclose $$ %sl1 %sl2 %ms1 %ms2 %s.outbox %s.logst %s.gh %rss %s.rd Ht Hf_Vote
    Hf_readStates HreadStates HreadStates_cap %(⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _) Hf_raftLog Hf_state Hl Hf_msgs Hmsgs Hmsgs_cap Hf_msgsAA HmsgsAA HmsgsAA_cap Houtbox
    %HmsgsAA_ok %Hout_term %Hgh_out %(Hgh_unst.1) %(⟨rfl, Hgh_unst.2.1, fun _ h => h⟩) %(fun _ => Int.le_refl _) %(fun _ _ => ⟨TermsKept.of_eq rfl rfl, rfl, rfl⟩) %Hxf Hscert %(rfl : s.gh.tr = s.gh.tr) %Hlq Hlog
  iapply ownRaftPhysC_eq c r id _ _ (by cases s; rfl) $$ H

/-- The raft struct out of the node (`r` is the node's raft pointer), and back. -/
theorem ownRawNode_borrow (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (r : Loc) :
    ⊢ ownRawNode (GF := GF) γ rn id rs -∗ rn.[RawNode, go!"raft"] ↦□ r -∗
      ∃ (c : CfgM) (s : NState), ownRaftPhysCV c c.voters r id s ∗
        (ownRaftPhysCV c c.voters r id s -∗ ownRawNode γ rn id rs) := by
  iintro H #Hr
  iNamed H
  ihave #Hr' := rawNodeOwn_raft rn rnv $$ Hrn
  icombine Hr Hr' gives %Heq
  subst Heq
  iexists cf, s
  isplitl [Hphys]
  · iexact Hphys
  iintro Hphys
  iapply ownRawNode_intro_tr γ rn id rs s cf fp rnv sv hprev steps Hwf Hin Hasync Hdlen Hunp Hsnap
    Hstok Htrm Hstor Hpvoff Hrs_out Hrs_unst Hrs_clb Hrnfl Hloan
    Hsdt Hrole Hphs $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist Hledger Hdur Hrntr Hdd

theorem ownRawNodeIdle_borrow (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (r : Loc) :
    ⊢ ownRawNodeIdle (GF := GF) γ rn id rs -∗ rn.[RawNode, go!"raft"] ↦□ r -∗
      ∃ (c : CfgM) (s : NState), ownRaftPhysCV c c.voters r id s ∗
        (ownRaftPhysCV c c.voters r id s -∗ ownRawNodeIdle γ rn id rs) := by
  iintro H #Hr
  iNamed H
  ihave #Hr' := rawNodeOwn_raft rn rnv $$ Hrn
  icombine Hr Hr' gives %Heq
  subst Heq
  iexists cf, s
  isplitl [Hphys]
  · iexact Hphys
  iintro Hphys
  iapply ownRawNodeIdle_intro γ rn id rs s cf fp rnv sv hprev steps Hwf Hin Hasync Hdlen Hunp
    Hsnap Hstok Htrm Hstor Hpvoff Hrs_out Hrs_unst Hrs_clb Hrnfl Hloan Hsdt Hidle
    Hrole Hphs Hhsi $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist Hledger Hdur Hrntr Hdd

/-- The fields of the raft struct `isNodeChan` shares, out of a node. -/
theorem ownRawNode_shared (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) :
    ⊢ ownRawNode (GF := GF) γ rn id rs -∗
      ∃ (r : Loc) (lok : GoInterfaceOk), rn.[RawNode, go!"raft"] ↦□ r ∗
        r.[raft, go!"id"] ↦□ id ∗ r.[raft, go!"logger"] ↦□ (interface.ok lok : GoInterface) ∗
        isLogger lok ∗ ownRawNode γ rn id rs := by
  iintro H
  iNamed H
  ihave #Hr := rawNodeOwn_raft rn rnv $$ Hrn
  icases ownRaftPhysC_shared cf rnv.raft' id s $$ Hphys with
    ⟨%lok, #Hid, #Hlg, #Hlogger, Hphys⟩
  iexists rnv.raft', lok
  iframe Hr Hid Hlg Hlogger
  iapply ownRawNode_intro_tr γ rn id rs s cf fp rnv sv hprev steps Hwf Hin Hasync Hdlen Hunp Hsnap
    Hstok Htrm Hstor Hpvoff Hrs_out Hrs_unst Hrs_clb Hrnfl Hloan
    Hsdt Hrole Hphs $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist Hledger Hdur Hrntr Hdd

/-- The leader fields, for `run`'s check (any values: the check only logs and arms the
proposal channel). -/
def leadFields (r : Loc) (X : IProp GF) : IProp GF :=
  iprop(∃ (ld t : w64), r.[raft, go!"lead"] ↦ ld ∗ r.[raft, go!"Term"] ↦ t ∗
    (r.[raft, go!"lead"] ↦ ld -∗ r.[raft, go!"Term"] ↦ t -∗ X))

theorem ownRawNode_lead (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (r : Loc) :
    ⊢ ownRawNode (GF := GF) γ rn id rs -∗ rn.[RawNode, go!"raft"] ↦□ r -∗
      leadFields r (ownRawNode γ rn id rs) := by
  iintro H #Hr
  icases ownRawNode_borrow γ rn id rs r $$ H Hr with ⟨%c, %s, Hphys, Hback⟩
  icases ownRaftPhys_lead c r id s $$ Hphys with ⟨Hl, Ht, Hclose⟩
  unfold leadFields
  iexists s.lead, s.term
  iframe Hl Ht
  iintro Hl Ht
  iapply Hback
  iapply Hclose $$ Hl Ht

theorem ownRawNodeIdle_lead (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (r : Loc) :
    ⊢ ownRawNodeIdle (GF := GF) γ rn id rs -∗ rn.[RawNode, go!"raft"] ↦□ r -∗
      leadFields r (ownRawNodeIdle γ rn id rs) := by
  iintro H #Hr
  icases ownRawNodeIdle_borrow γ rn id rs r $$ H Hr with ⟨%c, %s, Hphys, Hback⟩
  icases ownRaftPhys_lead c r id s $$ Hphys with ⟨Hl, Ht, Hclose⟩
  unfold leadFields
  iexists s.lead, s.term
  iframe Hl Ht
  iintro Hl Ht
  iapply Hback
  iapply Hclose $$ Hl Ht

theorem ownRawNodeReady_lead (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (rd : Ready)
    (ce es : List EntryM) (ms : List QMsg) (h : Bool) (r : Loc) (L : Option SnapLoan := none) :
    ⊢ ownRawNodeReady (GF := GF) γ rn id rs rd ce es ms h L -∗ rn.[RawNode, go!"raft"] ↦□ r -∗
      leadFields r (ownRawNodeReady γ rn id rs rd ce es ms h L) := by
  iintro H #Hr
  iunfold ownRawNodeReady at H
  icases H with ⟨%s, %cf, %fp, %ds, %rnv, %sv, %hprev, H⟩
  iNamed H
  ihave #Hr' := rawNodeOwn_raft rn rnv $$ Hrn
  icombine Hr Hr' gives %Heq
  subst Heq
  iunfold ownRaftPhysReady at Hphys
  icases Hphys with ⟨%rsl, %sl1, %sl2, %ms1, %ms2, Hphys⟩
  iNamed Hphys
  unfold leadFields
  iexists s.lead, s.term
  isplitl [Hf_lead]
  · iexact Hf_lead
  isplitl [Hf_Term]
  · iexact Hf_Term
  iintro Hf_lead Hf_Term
  iunfold ownRawNodeReady
  iexists s, cf, fp, ds, rnv, sv, hprev
  simp only [named]
  iframe Hrn Hghost Hsdrf Hout Hsoft Hhard Hsteps Hsteps_cap Hcommitted Hstrecs Hrdself Hrdsoft Hrdhard
    Hrdrs Hce Hce_cap Hents Hrdz Hsloc Hhist Hledger Hdur Hmsgl Hsrcs Hmsnap Hrdlead Hrntr Hdd
  isplitl
  · iunfold ownRaftPhysReady
    iexists rsl, sl1, sl2, ms1, ms2
    simp only [named]
    iframe Hf_id Hf_traceLogger Hf_Term Hf_Vote Hf_readStates HreadStates HreadStates_cap Hf_raftLog Hf_state
      Hf_lead Hf_msgs Hf_msgsAA HmsgsAA HmsgsAA_cap Hself Hother Hlog Hundo Hclose Hscert
    ipureintro
    exact ⟨Houtbox, HmsgsAA_ok, Hout_term, Hgh_out, Hgh_unst, Hxf, Hmslen⟩
  ipureintro
  exact ⟨Hwf, Hin, Hasync, Hdlen, Hunp, Hsnap, Hloan, Htrm, Hstor, Hpvoff, Hrs_out, Hrs_unst,
    Hrs_clb, Hrnfl, Hceok, Hcepre, Hes, Hrdc, Hprc, Hnsout, Houttr, Hsdt, Hrole, Hpst, Hphs, Hgtr, Hglq, Hcftie⟩

/-! ## A `Ready`'s batch and committed entries (raft-final phase 2, for `readyData`) -/

/-- (raft-final phase 2, 2026-10-30) **The batch's indices** (`readyData`'s last clause): a `Ready`'s
entries `es` (the unstable ones not yet handed out) are numbered consecutively, and its committed
entries `ce` (the log's after `applying`, the committed log `d` handed out before) at or past the
batch's first index are the batch's entries there: both are the log's. -/
theorem readyBatch_ok (ls : LogState) (d ce es : List EntryM)
    (Hidx : LogIndicesOk ls.prev (ls.sents ++ ls.uents))
    (Hnw : uint.Z ls.prev.index' + (ls.sents.length : Int) + (ls.uents.length : Int) + 1 < 2^64)
    (Hcl : uint.Z ls.committed ≤
      uint.Z ls.prev.index' + (ls.sents.length : Int) + (ls.uents.length : Int))
    (Hdlen : d.length = (uint.Z ls.applying).toNat)
    (Hceok : CeOk ls ce) (Hcepre : es ≠ [] → ce <+: logCommittedEnts ls)
    (Hes : es = nextUnstable ls) :
    ∀ e0, es.head? = some e0 →
      (∀ j e, es[j]? = some e → uint.nat e.Index' = uint.nat e0.Index' + j) ∧
      (∀ j e, ce[j]? = some e → uint.nat e0.Index' ≤ d.length + 1 + j →
        es[d.length + 1 + j - uint.nat e0.Index']? = some e) := by
  intro e0 h0
  have Hes' : ∀ k, es[k]? = (ls.sents ++ ls.uents)[ls.sents.length +
      (uint.Z ls.inprogress - logOffset ls).toNat + k]? := by
    intro k
    rw [Hes]; unfold nextUnstable
    rw [List.getElem?_drop, List.getElem?_append_right (by omega)]
    congr 1; omega
  have Hix : ∀ k e, es[k]? = some e → uint.Z e.Index' = uint.Z ls.prev.index' +
      ((ls.sents.length + (uint.Z ls.inprogress - logOffset ls).toNat + k + 1 : Nat) : Int) := by
    intro k e he; rw [Hes'] at he; exact Hidx _ _ he
  have h0' : es[0]? = some e0 := by rw [← List.head?_eq_getElem?]; exact h0
  have Hi0 := Hix 0 e0 h0'
  have Hn0 : (uint.nat e0.Index' : Int) = uint.Z e0.Index' := by word
  refine ⟨fun j e he => ?_, fun j e he hle => ?_⟩
  · have Hi := Hix j e he
    have Hn : (uint.nat e.Index' : Int) = uint.Z e.Index' := by word
    omega
  · have Hne : es ≠ [] := by intro h; rw [h] at h0; simp at h0
    have Hpre := Hcepre Hne
    -- `ce`'s entries are the log's from `applying + 1` on
    have Hlog : ∀ i x, ce[i]? = some x → (ls.sents ++ ls.uents)[
        (uint.Z (ls.applying + W64 1) - uint.Z ls.prev.index' - 1).toNat + i]? = some x := by
      intro i x hx
      obtain ⟨t', ht'⟩ := Hpre
      have h1 : (logCommittedEnts ls)[i]? = some x := by
        rw [← ht', List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1]; exact hx
      unfold logCommittedEnts at h1
      rw [List.getElem?_take] at h1
      split at h1
      · unfold plogFrom at h1; rw [List.getElem?_drop] at h1; exact h1
      · cases h1
    have Hcix : ∀ i x, ce[i]? = some x → uint.Z x.Index' = uint.Z ls.prev.index' +
        (((uint.Z (ls.applying + W64 1) - uint.Z ls.prev.index' - 1).toNat + i + 1 : Nat) : Int) :=
      fun i x hx => Hidx _ _ (Hlog i x hx)
    -- the last committed entry's index pins `applying` against the base
    have Hcne : ce ≠ [] := by intro h; rw [h] at he; simp at he
    obtain ⟨el, Hel⟩ := List.getLast?_isSome.2 Hcne |> Option.isSome_iff_exists.1
    have Hlast : ce[ce.length - 1]? = some el := by rw [← List.getLast?_eq_getElem?]; exact Hel
    obtain ⟨Hc1, Hc2, Hc3⟩ := Hceok el Hel
    have Hil := Hcix _ _ Hlast
    have Hj : j < ce.length := (List.getElem?_eq_some_iff.1 he).1
    have Ha1 : uint.Z (ls.applying + W64 1) = uint.Z ls.applying + 1 := by word
    have Hie := Hcix j e he
    have Hdl : (d.length : Int) = uint.Z ls.applying := by
      have := uint_Z_nonneg ls.applying; omega
    rw [Hes']
    rw [← Hlog j e he]
    congr 1
    omega

/-- (raft-final phase 2) `readyBatch_ok` of a computed `Ready` (`ownRawNodeReady`'s log facts). -/
theorem ownRawNodeReady_batch (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (rd : Ready)
    (ce es : List EntryM) (ms : List QMsg) (h : Bool) (L : Option SnapLoan) :
    ownRawNodeReady (GF := GF) γ rn id rs rd ce es ms h L ⊢
      ⌜∀ e0, es.head? = some e0 →
        (∀ j e, es[j]? = some e → uint.nat e.Index' = uint.nat e0.Index' + j) ∧
        (∀ j e, ce[j]? = some e → uint.nat e0.Index' ≤ rs.delivered.length + 1 + j →
          es[rs.delivered.length + 1 + j - uint.nat e0.Index']? = some e)⌝ ∗
      ownRawNodeReady γ rn id rs rd ce es ms h L := by
  iintro H
  ihave %Hb : ⌜∀ e0, es.head? = some e0 →
        (∀ j e, es[j]? = some e → uint.nat e.Index' = uint.nat e0.Index' + j) ∧
        (∀ j e, ce[j]? = some e → uint.nat e0.Index' ≤ rs.delivered.length + 1 + j →
          es[rs.delivered.length + 1 + j - uint.nat e0.Index']? = some e)⌝ $$ [H]
  · iunfold ownRawNodeReady at H
    icases H with ⟨%s, %cf, %fp, %ds, %rnv, %sv, %hprev, H⟩
    iNamed H
    iunfold ownRaftPhysReady at Hphys
    icases Hphys with ⟨%rsl, %sl1, %sl2, %ms1, %ms2, Hphys⟩
    iNamed Hphys
    icases ownRaftLog_wf _ _ $$ Hlog with ⟨%Hidx, Hlog⟩
    icases ownRaftLog_nowrap _ _ $$ Hlog with ⟨%Hnw, Hlog⟩
    icases ownRaftLog_fl _ _ $$ Hlog with ⟨%Hfl, -⟩
    ipureintro
    have e1 : ∀ lt dk, (rdyLog h lt s.logst dk).prev = s.logst.prev ∧
        (rdyLog h lt s.logst dk).sents = s.logst.sents ∧
        (rdyLog h lt s.logst dk).uents = s.logst.uents ∧
        (rdyLog h lt s.logst dk).committed = s.logst.committed := by
      intro lt dk; cases h <;> cases lt <;> simp [rdyLog, logHanded, lendLog]
    obtain ⟨p1, p2, p3, p4⟩ := e1 _ _
    rw [p1, p2, p3] at Hidx Hnw
    rw [p1, p2, p3, p4] at Hfl
    exact readyBatch_ok s.logst rs.delivered ce es Hidx Hnw Hfl.2.2.1 Hdlen Hceok Hcepre Hes
  iframe H
  ipureintro; exact Hb

/-- (raft-final phase 2, 2026-10-30) **A snapshot `Ready`'s certificate** (`readySnapData`'s): raft
pinned it when it restored the `MsgSnap` (`ksnCert`, the loan's snapshot among `ksn`, `SnapRdy`), and
the certificate link makes it the cluster's (`certLink`, `raftSnapCertD`). -/
theorem ownRawNodeReady_loanCert (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (rd : Ready)
    (ce es : List EntryM) (ms : List QMsg) (h : Bool) (l : SnapLoan) :
    ⊢ ownRawNodeReady (GF := GF) γ rn id rs rd ce es ms h (some l) ={⊤}=∗
      raftSnapCertD γ (snapTrip l.snap l.snap.Metadata'.ConfState'.lists) ∗
      ownRawNodeReady γ rn id rs rd ce es ms h (some l) := by
  iintro H
  ihave #Hk : iprop(∃ sn : StorNames, ksnCert sn (snapTrip l.snap l.snap.Metadata'.ConfState'.lists) ∗
      certLink γ sn) $$ [H]
  · iunfold ownRawNodeReady at H
    icases H with ⟨%s, %cf, %fp, %ds, %rnv, %sv, %hprev, H⟩
    iNamed H
    iunfold rdSnapRel at Hrdz
    icases Hrdz with ⟨-, -, -, %Hr⟩
    iunfold ownRaftPhysReady at Hphys
    icases Hphys with ⟨%rsl, %sl1, %sl2, %ms1, %ms2, Hphys⟩
    iNamed Hphys
    icases ownRaftLog_kcert _ _ $$ Hlog with ⟨#Hkc, -⟩
    have e1 : ∀ lt dk, (rdyLog h lt s.logst dk).sn = s.logst.sn ∧
        (rdyLog h lt s.logst dk).ksn = s.logst.ksn := by
      intro lt dk; cases h <;> cases lt <;> simp [rdyLog, logHanded, lendLog]
    obtain ⟨q1, q2⟩ := e1 _ _
    rw [q1, q2]
    iunfold ksnCerts at Hkc
    ihave ⟨#Hc, -⟩ := BigSepL.bigSepL_mem_acc Hr.2.2.2.1 $$ Hkc
    have Hsn : s.logst.sn = s.gh.sn := Hgh_unst.1.2.2
    iunfold ownStepGhost at Hghost
    icases Hghost with ⟨-, Hrest⟩
    icases ghostRest_certLink γ _ cf id _ $$ Hrest with ⟨#Hl, -⟩
    iexists s.logst.sn
    iframe Hc
    rw [Hsn]
    have Hg : (if h then { s with outbox := [] } else s).gh.sn = s.gh.sn := by cases h <;> rfl
    rw [Hg] at *
    iexact Hl
  icases Hk with ⟨%sn, #Hk, #Hl⟩
  iunfold certLink at Hl
  icases Hl with ⟨#Hl, -⟩
  iunfold storCertOk at Hl
  icases Hl with ⟨-, #Hks, -⟩
  imod Hks $$ %_ %⊤ %CoPset.subseteq_top Hk with #Hc
  imodintro
  iframe Hc H

/-- (raft-final phase 2) `runCfg`'s storage names are the node's. -/
theorem runCfg_sn (γ : NodeNames) (rs : RNState) :
    runCfg (GF := GF) γ rs ⊢ ⌜rs.sn = γ.sn⌝ ∗ runCfg γ rs := by
  iintro Hcfg
  iunfold runCfg at Hcfg
  icases Hcfg with ⟨%Hm0, Hrest⟩
  isplitr
  · ipureintro; exact Hm0.2.2.2
  iunfold runCfg
  iframe Hrest
  ipureintro; exact Hm0

/-- (raft-final phase 2) A send's atomic update may first take a step of ghost state (a `⊤` update). -/
theorem sendAu_fupd {V : Type} [Pos.Countable V] [ZeroVal V] [TypedPointsto (GF := GF) V]
    (γc : ChanNames) (v : V) (Φ : IProp GF) :
    (|={⊤}=> sendAu γc v Φ) ⊢ sendAu γc v Φ := by
  unfold sendAu
  iintro H
  imod H
  iexact H

/-- (2026-11-21, the crash invariant) A send's atomic update may first take a step of ghost state
that needs the crash token (`node.run`'s hand-out and cut): the channel's update lends it
(Perennial's channel updates are crash-token updates, `|NC={⊤,∅}=>`). -/
theorem sendAu_ncfupd {V : Type} [Pos.Countable V] [ZeroVal V] [TypedPointsto (GF := GF) V]
    (γc : ChanNames) (v : V) (Φ : IProp GF) :
    (|NC={⊤}=> sendAu γc v Φ) ⊢ sendAu γc v Φ := by
  unfold sendAu ncfupd
  iintro H Hnc
  imod H $$ Hnc with ⟨Hnc, H⟩
  iapply H $$ Hnc

/-! ## Abandoning a `Ready`, keeping it armed -/

/-- `ownRawNodeReady_abandon`, also giving back what of the `Ready` `ownRawNodeIdle_ready`
takes should `run` send it after all: its committed entries' capacity and its soft
state. (2026-10-16, stage R5: and its hard state; the messages handed out come back at
`readyDq` with `rd.Messages`' slice and capacity.) (D22 S-d4, 2026-10-21) A `Ready` with a
snapshot (`L`) raises the lower bound `unst` too (the ghost state admits it, `GhLogOk`: a snapshot
is pending): the node is then not idle (`ownRawNodeIdle_facts`), so `run` never sends a stale
`Ready` with a snapshot -- `HasReady` reports the pending snapshot, and `run` computes a fresh one. -/
theorem ownRawNodeReady_abandon_keep (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState)
    (rd : Ready) (ce es : List EntryM) (ms : List QMsg) (L : Option SnapLoan)
    (Hsteps0 : rs.steps = []) (Hunp0 : rs.unpersisted = []) :
    ⊢ rd.Messages' ↦* ms.map QMsg.loc -∗ ownSliceCap Loc rd.Messages' (DFrac.own 1) -∗
      ([∗list] q ∈ ms, msgOwnZ γ.maxData.isSome q.loc (readyDq q.st) q.st) -∗
      ownRawNodeReady (GF := GF) γ rn id rs rd ce es ms false L -∗
      ownSliceCap Loc rd.CommittedEntries' (DFrac.own 1) ∗
      (⌜rd.SoftState' = null⌝ ∨ ∃ v : SoftState, rd.SoftState' ↦□ v) ∗
      ∃ (n : Nat) (u : Bool) (c : w64) (hb : HardStateM),
        -- (2026-11-01, durability stage II (m)) the hard state after it, the node's lower bound
        -- `hlb` raised to it (`ownRawNodeIdle_ready`'s premises)
        (∃ hrd : HardStateM, hsOptC rd.HardState' hrd ∗ phsWit γ hrd ∗ ⌜phsNext rs.phs hrd = hb⌝) ∗
        ⌜ms.length ≤ n ∧ (es ≠ [] → u = true) ∧ (L.isSome = true → u = true) ∧
         (∀ e, ce.getLast? = some e → uint.Z e.Index' ≤ uint.Z c ∧
           uint.Z e.Index' = (rs.delivered.length : Int) + (ce.length : Int)) ∧
         HsLe rs.phs hb ∧ uint.Z rs.clb ≤ uint.Z c⌝ ∗
        ownRawNode γ rn id { rs with outlb := n, unst := u, clb := c, hlb := hb } := by
  iintro Hmsgs Hmsgs_cap Hown H
  iunfold ownRawNodeReady at H
  icases H with ⟨%s, %cf, %fp, %ds, %rnv, %sv, %hprev, H⟩
  iNamed H
  -- (D22 S-d4) with a snapshot, one is pending
  ihave %Hrsn : ⌜L.isSome = true → s.logst.snap ≠ none⌝ $$ [Hrdz]
  · cases L with
    | none => ipureintro; intro h; cases h
    | some l =>
      iunfold rdSnapRel at Hrdz
      icases Hrdz with ⟨-, -, -, %H⟩
      ipureintro; intro _; rw [H.2.1]; simp
  iclear Hrdz
  isplitl [Hce_cap]
  · iexact Hce_cap
  isplitr
  · iexact Hrdsoft
  iunfold ownRaftPhysReady at Hphys
  icases Hphys with ⟨%rsl, %sl1, %sl2, %ms1, %ms2, Hphys⟩
  iNamed Hphys
  -- (out_size C3) the node's size flag is the cluster's (`certLink`)
  ihave Hghost : ownStepGhost γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩) cf id s $$ [Hghost]
  · iExactEq Hghost; simp
  icases ownStepGhost_certLink γ _ cf id s $$ Hghost with ⟨#Hcl, Hghost⟩
  iunfold certLink at Hcl
  icases Hcl with ⟨-, -, %Hszl, -⟩
  ihave Hown : ([∗list] q ∈ ms, msgOwnZ s.gh.sn.sz q.loc (readyDq q.st) q.st) $$ [Hown]
  · rw [Hszl]; iexact Hown
  icases Hundo $$ Hmsgs Hmsgs_cap Hown with ⟨Hm1, Hc1, Hown1, Hhalf⟩
  ihave Hoth := (qOwns_other_halves id ms2).1 $$ [Hhalf Hother]
  · iframe Hhalf Hother
  ihave Hown2 := (qOwns_self_split id ms2).2 $$ [Hself Hoth]
  · iframe Hself Hoth
  ihave Hob := outboxRel_join s.outbox ms1 ms2 $$ [Hown1 Hown2]
  · iframe Hown1 Hown2; ipureintro; exact Houtbox
  simp only [Bool.false_eq_true, ↓reduceIte]
  ihave Hlog : ownRaftLog s.log s.logst $$ [Hlog]
  · iExactEq Hlog; rfl
  let g : NGhost :=
    { s.gh with
      outlb := ms1.length + ms2.length,
      unst := decide (nextUnstable s.logst ≠ [] ∨ L.isSome = true) }
  ihave Hphys := Hclose $$ %sl1 %sl2 %ms1 %ms2 %s.outbox %s.logst %g %rsl %s.rd Hf_Term Hf_Vote
    Hf_readStates HreadStates HreadStates_cap %(⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _)
    Hf_raftLog Hf_state Hf_lead Hf_msgs Hm1 Hc1 Hf_msgsAA HmsgsAA HmsgsAA_cap
    Hob %HmsgsAA_ok %Hout_term %(Nat.le_refl _)
    %(⟨fun h => (of_decide_eq_true h).imp (fun x => x) Hrsn, Hgh_unst.1.2⟩ : GhLogOk g s.logst)
    %(⟨rfl, fun _ => ⟨rfl, rfl, rfl, Int.le_refl _⟩, fun _ h => h⟩ :
      g.ns = s.gh.ns ∧ LogNsKeep s s.logst ∧ ∀ m ∈ s.outbox, m ∈ s.outbox)
    %(fun _ => Int.le_refl _) %(fun _ _ => ⟨TermsKept.of_eq rfl rfl, rfl, rfl⟩) %(Hxf.of_fields rfl rfl rfl) Hscert %(rfl : g.tr = s.gh.tr) %(by show LqOk s.gh.lq _ _; rw [Hglq]; exact LqOk.nil _ _) Hlog
  ihave #Hdeliv : isCommitted γ rs.delivered $$ []
  · iapply isCommitted_mono γ rs.delivered (rs.delivered ++ ce) (List.prefix_append _ _)
      $$ Hcommitted
  ihave Hpend : lentPend rs.slent (pendList γ id rs.bw ([] : List Loc) rs.steps) $$ []
  · iapply lentPend_none Hloan.2; rw [Hsteps0]; iapply pendList_nil
  ihave #Hlc := loanCom_none γ Hloan.2
  iexists ms1.length + ms2.length, decide (nextUnstable s.logst ≠ [] ∨ L.isSome = true),
    s.logst.committed, hsOf s
  isplitr
  · icases Hrdhard with ⟨%hrd, #Hh, #Hw, %Hhseq⟩
    iexists hrd; iframe Hh Hw; ipureintro; exact Hhseq
  isplitr
  · ipureintro
    refine ⟨Hmslen.length_le, fun h => by rw [Hes] at h; exact decide_eq_true (.inl h),
      fun h => decide_eq_true (.inr h), fun e He => ?_, Hphs.1, Hrs_clb⟩
    obtain ⟨-, H2, H3⟩ := Hceok e He
    refine ⟨H2, ?_⟩
    rw [H3, Hdlen]
    have := uint_Z_nonneg s.logst.applying
    omega
  let rs' : RNState :=
    { rs with
      outlb := ms1.length + ms2.length,
      unst := decide (nextUnstable s.logst ≠ [] ∨ L.isSome = true),
      clb := s.logst.committed, hlb := hsOf s }
  let s' : NState := { s with outbox := s.outbox, logst := s.logst, gh := g }
  ihave Hghost := ownStepGhost_congr γ _ cf id (s := s) (s' := s') rfl rfl rfl rfl $$ Hghost
  ihave Hledger' := restoreLedger_keep γ id rs.sn (s := s) (s' := s') (Int.le_refl _) rfl (Int.le_refl _) (fun _ h _ => .inl h) $$ Hledger
  iapply ownRawNode_intro_tr γ rn id rs' s' cf fp rnv sv hprev [] Hwf Hin Hasync Hdlen
    (Hunp0.trans Hunp.symm) Hsnap (by show StepsOk _ rs.steps; rw [Hsteps0]; trivial) Htrm
    Hstor Hpvoff rfl rfl
    (Int.le_refl _) ⟨Hrnfl.1, fun h => absurd Hrnfl.2 (Int.not_le.2 h)⟩ Hloan.1
    Hsdt Hrole ⟨Hphs.1, HsLe.refl _, Hphs.2.2.1, Hphs.2.2.2⟩ $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hlc Hsloc Hhist Hledger' [Hdur] [Hrntr] Hdd
  · iapply durTie_congr γ (rs := rs) (s := s) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) $$ Hdur
  · iapply rnTrace_congr γ _ id cf (s := s) (s' := s') rfl rfl rfl rfl rfl $$ Hrntr

/-- I-R. Fresh and reactivated Ready values agree with the physical hard
state, whose commit is at least the node's recorded lower bound. -/
theorem ownRawNodeReady_floor (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState)
    (rd : Ready) (ce es : List EntryM) (ms : List QMsg) (L : Option SnapLoan) :
    ownRawNodeReady (GF := GF) γ rn id rs rd ce es ms false L ⊢
    ∃ hrd : HardStateM, hsOptC rd.HardState' hrd ∗
      ⌜uint.Z rs.clb ≤ uint.Z (phsNext rs.phs hrd).Commit'⌝ := by
  iintro H
  iunfold ownRawNodeReady at H
  icases H with ⟨%s, %cf, %fp, %ds, %rnv, %sv, %hprev, H⟩
  iNamed H
  icases Hrdhard with ⟨%hrd, #Hh, _, %Hhseq⟩
  iexists hrd
  iframe Hh
  ipureintro
  rw [Hhseq]
  exact Hrs_clb

/-! ## The tick channel -/

/-- A receive on `tickc` takes a buffered tick and its credit (`tickInv`). -/
theorem tick_rcv_au (γ : NodeNames) (Φ : Unit → Bool → IProp GF) :
    ⊢ inv tickN (tickInv (GF := GF) γ) -∗ £ 1 -∗ ▷ (tickCred γ.bud 1 -∗ Φ () true) -∗
      recvAu γ.tick Unit Φ := by
  iintro #Hinv Hlc Hcont
  unfold recvAu
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  unfold tickInv
  icases Hi with ⟨%l, Hoc, Hcr⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists .Buffered l
  iframe Hoc
  rcases l with _ | ⟨u, rest⟩
  · itrivial
  · iintro Hoc
    simp only [List.length_cons]
    icases (tickCred_split γ.bud rest.length 1).1 $$ Hcr with ⟨Hcr, H1⟩
    imod Hmask with -
    imod Hclose $$ [Hoc Hcr] with -
    · inext
      iexists rest
      iframe
    imodintro
    iapply Hcont $$ H1

end lemmas

/-! ## `r.Step`, on the node -/

section step
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

set_option hygiene false in
/-- A premise of `raft.Step` about a type a network message is not: vacuous. -/
local macro "not_net" : tactic => `(tactic| (intro h; first
  | (obtain h | h := h <;> (first | exact h.elim | (rw [h] at Hty; simp [netStepTypes,
  MsgApp, MsgAppResp, MsgVote, MsgVoteResp, MsgHeartbeat, MsgHeartbeatResp,MsgCheckQuorum, MsgHup,
  MsgPreVote, MsgPreVoteResp, MsgSnap, MsgBeat, MsgProp, MsgStorageAppendResp,
  MsgStorageApplyResp, MsgReadIndex, MsgReadIndexResp, MsgForgetLeader, MsgUnreachable, MsgSnapStatus, MsgTimeoutNow, MsgTransferLeader] at Hty)))
  | (first | exact h.elim | (rw [h] at Hty; simp [netStepTypes,
  MsgApp, MsgAppResp, MsgVote, MsgVoteResp, MsgHeartbeat, MsgHeartbeatResp,MsgCheckQuorum, MsgHup,
  MsgPreVote, MsgPreVoteResp, MsgSnap, MsgBeat, MsgProp, MsgStorageAppendResp,
  MsgStorageApplyResp, MsgReadIndex, MsgReadIndexResp, MsgForgetLeader, MsgUnreachable, MsgSnapStatus, MsgTimeoutNow, MsgTransferLeader] at Hty))))

/-- (raft-final phase 2) `RNPv.step` across a step that changes the ghost state only in `xw` (a
transfer request's forward, `raft.Step`'s `"%Hxwframe"`). -/
private theorem RNPv.step_xw [GoSemanticsFunctions] {rs rs' : RNState} {fp : List EntryM}
    {s s' : NState} {m : MessageM}
    (H : RNPv rs fp s)
    (hmd : rs'.mode = rs.mode) (htc : rs'.tc = rs.tc) (_hpv : s'.prevote = s.prevote)
    (hgh : s'.gh = { s.gh with xw := s'.gh.xw, xt := s'.gh.xt, xs := s'.gh.xs, xsrc := s'.gh.xsrc, ak := s'.gh.ak }) (ht : uint.Z s'.term ≤ uint.Z s.gh.tc)
    (hpc : PreCandStep m s s')
    (hhup : m.Type' = MsgHup → uint.Z s.term + 1 ≤ uint.Z s.gh.tc) : RNPv rs' fp s' := by
  obtain ⟨H1, H2, -, H4, H5⟩ := H
  refine ⟨fun h => PreGuardF.pc hpc (H1 (hmd ▸ h)), by rw [htc, hgh]; exact H2,
    by rw [hgh]; exact ht, fun h => ?_, H5.step hpc.2.1⟩
  obtain ⟨Ht, Hor⟩ := hpc.1 h
  rw [hgh, Ht]
  rcases Hor with ⟨Hr, -⟩ | ⟨Hh, -⟩
  · exact H4 Hr
  · exact hhup Hh

/-- (raft-final phase 2) `LoanOk.step` across a step that changes the ghost state only in `xw`. -/
private theorem LoanOk.step_xw {rs : RNState} {s s' : NState} {b : Bool} (t : w64) (H : LoanOk rs s)
    (hgh : s'.gh = { s.gh with xw := s'.gh.xw, xt := s'.gh.xt, xs := s'.gh.xs, xsrc := s'.gh.xsrc, ak := s'.gh.ak })
    (hkeep : rs.slent ≠ none →
      (s'.logst.snap = s.logst.snap ∨
        ∃ s2, s'.logst.snap = some s2 ∧ uint.Z s.logst.committed < uint.Z s2.index' ∧
          b = true) ∧
      s'.logst.fl = s.logst.fl ∧
      s'.logst.stored = s.logst.stored ∧ s'.logst.unpersisted = s.logst.unpersisted ∧
      s'.logst.applying = s.logst.applying ∧
      uint.Z s.logst.committed ≤ uint.Z s'.logst.committed)
    -- (2026-11-02, stage II (u)) the pending snapshot kept (`CapOk`)
    (hcap : s'.logst.snap = s.logst.snap ∧ uint.Z s.logst.committed ≤ uint.Z s'.logst.committed) :
    LoanOk { rs with term := t, psnap := rs.psnap || b } s' := by
  obtain ⟨H1, H2, H3, H4⟩ := H
  refine ⟨by rw [hgh]; exact H1, fun h => ?_, fun l h => ?_, H4.keep hcap.1 hcap.2⟩
  · rw [hgh]; exact H2 h
  · have hl : rs.slent = some l := h
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := H3 l hl
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hkeep (by rw [hl]; simp)
    refine ⟨by rw [hgh]; exact a1, ?_, Int.le_trans a3 k6, by rw [k2]; exact a4,
      by rw [k3, k4]; exact a5, by rw [k5]; exact a6, a7, a8, a9⟩
    rcases k1 with k1 | ⟨s2, h2, hgt, hb⟩
    · rw [k1]
      rcases a2 with a2 | ⟨s2, h2, hlt, hps⟩
      · exact .inl a2
      · exact .inr ⟨s2, h2, hlt, by simp [hps]⟩
    · exact .inr ⟨s2, h2, by omega, by simp [hb]⟩

open Iris.ProofMode in
/-- I-R. (W02 `hBF`, stage 2) **A reply's sender recorded before its step** (`PeRec`, `raft.Step.spec`'s
premise): a `MsgAppResp`/`MsgHeartbeatResp` from another node has `replyEntered`'s evidence of its sender,
which `ownStepGhost_pe_record` records in `NGhost.pe` (the physical state does not read it,
`ownRaftPhysC_pe_record`); any other message leaves the state as it is. -/
theorem ownRawNode_peRec (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (st : MsgSt) :
    ⊢ replyEntered (GF := GF) γ st -∗ ownRawNode γ rn id rs -∗
      ownRawNodeWith (fun s => PeRec id st.msg s) γ rn id rs := by
  iintro #Hre H
  iunfold ownRawNode at H
  iunfold ownRawNodeWith
  icases H with ⟨%s, %cf, %fp, %ds, %rnv, %sv, %hprev, %steps, %gc, Hrn, Hphys, Hghost, H⟩
  by_cases hk : (st.msg.Type' = MsgAppResp ∨ st.msg.Type' = MsgHeartbeatResp) ∧ st.msg.From' ≠ id
  · ihave #Hev : □ (⌜γ.reBoot ≠ []⌝ -∗ peerEvidence (GF := GF) γ st.msg.From') $$ []
    · imodintro
      iintro %hb
      iunfold replyEntered at Hre
      iunfold peerEvidence
      ileft
      iapply Hre
      ipureintro
      exact ⟨hb, hk.1⟩
    ihave Hphys := ownRaftPhysC_pe_record (c := cf) (V := cf.voters) rnv.raft' id s st.msg.From' $$ Hphys
    ihave Hghost := ownStepGhost_pe_record γ _ cf id s st.msg.From' $$ Hev Hghost
    iexists { s with gh := { s.gh with pe := insert st.msg.From' s.gh.pe } }, cf, fp, ds, rnv, sv, hprev,
      steps, gc
    isplitr
    · ipureintro
      exact PeRec.insert_from
    isplitl [Hrn]
    · iexact Hrn
    isplitl [Hphys]
    · iexact Hphys
    isplitl [Hghost]
    · iexact Hghost
    iNamed H
    ihave #Hstrecs := ackInv_pe γ rs s (insert st.msg.From' s.gh.pe) $$ Hstrecs
    ihave Hledger := restoreLedger_pe γ id rs.sn s (insert st.msg.From' s.gh.pe) $$ Hledger
    ihave #Hdur := durTie_pe γ id rs s (insert st.msg.From' s.gh.pe) $$ Hdur
    ihave Hrntr := rnTrace_pe γ rnv.raft' id cf rs.delivered s (insert st.msg.From' s.gh.pe) $$ Hrntr
    simp only [named]
    iframe Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist Hledger Hdur Hrntr Hdd
    ipureintro
    have Hstok' := stepsOk_mono_le s { s with gh := { s.gh with pe := insert st.msg.From' s.gh.pe } }
      rs.steps (Int.le_refl _) ⟨rfl, rfl⟩ (Int.le_refl _) rfl (Int.le_refl _) Hstok
    exact ⟨Hwf, Hin, Hasync, Hdlen, Hunp, Hsnap, Hstok', Htrm, Hstor, Hpvoff, Hrs_out,
      Hrs_unst, Hrs_clb, Hrnfl, Hloan, Hsdt, Hrole, Hphs, Hgtr, Hglq, Hcftie⟩
  · iexists s, cf, fp, ds, rnv, sv, hprev, steps, gc
    isplitr
    · ipureintro
      exact fun h1 h2 => absurd ⟨h1, h2⟩ hk
    isplitl [Hrn]
    · iexact Hrn
    isplitl [Hphys]
    · iexact Hphys
    isplitl [Hghost]
    · iexact Hghost
    iexact H

open Iris.ProofMode in
/-- I-R. (2026-12-13, W02 `hBF` stage 3) `ownRawNode` as `ownRawNodeWith` of a true fact. -/
theorem ownRawNode_with_true (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) :
    ownRawNode (GF := GF) γ rn id rs ⊢ ownRawNodeWith (fun _ => True) γ rn id rs := by
  iintro H
  iunfold ownRawNode at H
  iunfold ownRawNodeWith
  icases H with ⟨%s, %cf, %fp, %ds, %rnv, %sv, %hprev, %steps, %gc, H⟩
  iexists s, cf, fp, ds, rnv, sv, hprev, steps, gc
  isplitr
  · ipureintro; trivial
  iexact H

open Iris.ProofMode in
/-- I-R. (2026-12-13, W02 `hBF` stage 3) **A peer with evidence recorded** in `NGhost.pe` (as
`ownRawNode_peRec`, for any id), keeping a fact `φ` that recording keeps. -/
theorem ownRawNodeWith_peIns (φ : NState → Prop) (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState)
    (k : w64) (Hφ : ∀ s, φ s → φ { s with gh := { s.gh with pe := insert k s.gh.pe } }) :
    ⊢ □ (⌜γ.reBoot ≠ []⌝ -∗ peerEvidence (GF := GF) γ k) -∗ ownRawNodeWith φ γ rn id rs -∗
      ownRawNodeWith (fun s => φ s ∧ (s.gh.pe !! k).isSome = true) γ rn id rs := by
  iintro #Hev H
  iunfold ownRawNodeWith at H
  iunfold ownRawNodeWith
  icases H with ⟨%s, %cf, %fp, %ds, %rnv, %sv, %hprev, %steps, %gc, %Hφs, Hrn, Hphys, Hghost, H⟩
  ihave Hphys := ownRaftPhysC_pe_record (c := cf) (V := cf.voters) rnv.raft' id s k $$ Hphys
  ihave Hghost := ownStepGhost_pe_record γ _ cf id s k $$ Hev Hghost
  iexists { s with gh := { s.gh with pe := insert k s.gh.pe } }, cf, fp, ds, rnv, sv, hprev, steps, gc
  isplitr
  · ipureintro
    refine ⟨Hφ s Hφs, ?_⟩
    show ((<[k := ()]> s.gh.pe : GMap w64 Unit) !! k).isSome = true
    rw [GMap.lookup_insert]; rfl
  isplitl [Hrn]
  · iexact Hrn
  isplitl [Hphys]
  · iexact Hphys
  isplitl [Hghost]
  · iexact Hghost
  iNamed H
  ihave #Hstrecs := ackInv_pe γ rs s (insert k s.gh.pe) $$ Hstrecs
  ihave Hledger := restoreLedger_pe γ id rs.sn s (insert k s.gh.pe) $$ Hledger
  ihave #Hdur := durTie_pe γ id rs s (insert k s.gh.pe) $$ Hdur
  ihave Hrntr := rnTrace_pe γ rnv.raft' id cf rs.delivered s (insert k s.gh.pe) $$ Hrntr
  simp only [named]
  iframe Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist Hledger Hdur Hrntr Hdd
  ipureintro
  have Hstok' := stepsOk_mono_le s { s with gh := { s.gh with pe := insert k s.gh.pe } }
    rs.steps (Int.le_refl _) ⟨rfl, rfl⟩ (Int.le_refl _) rfl (Int.le_refl _) Hstok
  exact ⟨Hwf, Hin, Hasync, Hdlen, Hunp, Hsnap, Hstok', Htrm, Hstor, Hpvoff, Hrs_out,
    Hrs_unst, Hrs_clb, Hrnfl, Hloan, Hsdt, Hrole, Hphs, Hgtr, Hglq, Hcftie⟩

open Iris.ProofMode in
/-- I-R. (2026-12-13, W02 `hBF` stage 3) **The ids of a list recorded** in `NGhost.pe`, with evidence
for every id, keeping a fact `φ` that recording keeps. -/
theorem ownRawNodeWith_peRecList (φ : NState → Prop) (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState)
    (Hφ : ∀ s k, φ s → φ { s with gh := { s.gh with pe := insert k s.gh.pe } }) (L : List w64) :
    ⊢ □ (∀ k, ⌜γ.reBoot ≠ []⌝ -∗ peerEvidence (GF := GF) γ k) -∗ ownRawNodeWith φ γ rn id rs -∗
      ownRawNodeWith (fun s => φ s ∧ ∀ k ∈ L, (s.gh.pe !! k).isSome = true) γ rn id rs := by
  induction L with
  | nil =>
    iintro - H
    iunfold ownRawNodeWith at H
    iunfold ownRawNodeWith
    icases H with ⟨%s, %cf, %fp, %ds, %rnv, %sv, %hprev, %steps, %gc, %Hφs, H⟩
    iexists s, cf, fp, ds, rnv, sv, hprev, steps, gc
    isplitr
    · ipureintro; exact ⟨Hφs, fun k hk => by cases hk⟩
    iexact H
  | cons k L IH =>
    have Hstab : ∀ s, (φ s ∧ ∀ j ∈ L, (s.gh.pe !! j).isSome = true) →
        (φ { s with gh := { s.gh with pe := insert k s.gh.pe } } ∧
          ∀ j ∈ L, (({ s with gh := { s.gh with pe := insert k s.gh.pe } } : NState).gh.pe !! j).isSome = true) := by
      intro s hs
      refine ⟨Hφ s k hs.1, fun j hj => ?_⟩
      show ((<[k := ()]> s.gh.pe : GMap w64 Unit) !! j).isSome = true
      by_cases hkj : k = j
      · subst hkj; rw [GMap.lookup_insert_eq]; rfl
      · rw [GMap.lookup_insert_ne _ _ hkj]; exact hs.2 j hj
    iintro #Hev H
    ihave H := IH $$ Hev H
    ihave H := ownRawNodeWith_peIns _ γ rn id rs k Hstab $$ [] H
    · imodintro; iapply Hev
    iunfold ownRawNodeWith at H
    iunfold ownRawNodeWith
    icases H with ⟨%s, %cf, %fp, %ds, %rnv, %sv, %hprev, %steps, %gc, %Hφs, H⟩
    iexists s, cf, fp, ds, rnv, sv, hprev, steps, gc
    isplitr
    · ipureintro
      refine ⟨Hφs.1.1, fun j hj => ?_⟩
      rcases List.mem_cons.1 hj with rfl | hj
      · exact Hφs.2
      · exact Hφs.1.2 j hj
    iexact H

open Iris.ProofMode in
/-- I-R. (2026-12-13, W02 `hBF` stage 3) **The ids of a set read off the node's state recorded** in
`NGhost.pe` (`X` not reading `pe`), with evidence for every id: what `raft.applyConfChange`'s callers
do before the call (`ApplyCCPe`), `X` covering the new configuration's ids. -/
theorem ownRawNode_peRecSet (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState)
    (X : NState → GSet w64) (HX : ∀ s k, X { s with gh := { s.gh with pe := insert k s.gh.pe } } = X s) :
    ⊢ □ (∀ k, ⌜γ.reBoot ≠ []⌝ -∗ peerEvidence (GF := GF) γ k) -∗ ownRawNode γ rn id rs -∗
      ownRawNodeWith (fun s => ∀ k, k ∈ X s → (s.gh.pe !! k).isSome = true) γ rn id rs := by
  iintro #Hev H
  ihave H := ownRawNode_with_true γ rn id rs $$ H
  iunfold ownRawNodeWith at H
  icases H with ⟨%s, %cf, %fp, %ds, %rnv, %sv, %hprev, %steps, %gc, -, H⟩
  ihave H : ownRawNodeWith (GF := GF) (fun s' => X s' = X s) γ rn id rs $$ [H]
  · iunfold ownRawNodeWith
    iexists s, cf, fp, ds, rnv, sv, hprev, steps, gc
    isplitr
    · ipureintro; rfl
    iexact H
  ihave H := ownRawNodeWith_peRecList _ γ rn id rs (fun s' k h => (HX s' k).trans h)
    (elements (X s)) $$ Hev H
  iunfold ownRawNodeWith at H
  iunfold ownRawNodeWith
  icases H with ⟨%s', %cf', %fp', %ds', %rnv', %sv', %hprev', %steps', %gc', %Hφs, H⟩
  iexists s', cf', fp', ds', rnv', sv', hprev', steps', gc'
  isplitr
  · ipureintro
    intro k hk
    rw [Hφs.1] at hk
    exact Hφs.2 k ((GMap.elem_of_elements _ _).2 hk)
  iexact H

/-- I-R. (2026-12-13, W02 `hBF` stage 3) `ApplyCCPe` at a simple configuration whose ids a recorded set
covers. -/
theorem applyCCPe_simple {c : CfgM} {cfg lrn' : GSet w64} {id : w64} {s : NState}
    (X : GSet w64) (Hc : ∀ k, k ∈ cfg → k ∈ X) (Hl : ∀ k, k ∈ lrn' → k ∈ X)
    (Hpe : ∀ k, k ∈ X → (s.gh.pe !! k).isSome = true) : ApplyCCPe c (cfgState cfg lrn') id s := by
  intro _ _ _ v hv _
  have e : (cfgState cfg lrn').cfg.ids = cfg ∪ lrn' := by
    show (CfgM.simple cfg lrn').ids = _
    unfold CfgM.ids; rw [CfgM.voters_simple]; rfl
  rw [e] at hv
  rcases (GMap.elem_of_union _ _ _).1 hv with h | h
  · exact Hpe v (Hc v h)
  · exact Hpe v (Hl v h)

/-- I-R. (2026-12-13, W02 `hBF` stage 3) The ids of the configuration a change gives at a node of the
static cluster `cfg` tracking `prs` (empty if the model refuses it): what a static `ApplyConfChange` records. -/
def ccNewIds (t : raftpb.ConfChangeTransition) (ccs : List ConfChangeSingleM) (cfg prs : GSet w64) :
    GSet w64 :=
  match ccApplyM t ccs (cfgState cfg (prs \ cfg)) with
  | some c' => c'.cfg.ids
  | none => ∅

theorem ccNewIds_of {t : raftpb.ConfChangeTransition} {ccs : List ConfChangeSingleM} {cfg prs : GSet w64}
    {c' : CCState} (h : ccApplyM t ccs (cfgState cfg (prs \ cfg)) = some c') :
    ccNewIds t ccs cfg prs = c'.cfg.ids := by
  simp [ccNewIds, h]

/-- I-R. (2026-12-13, W02 `hBF` stage 3) `ApplyCCPe` from every id of the new configuration recorded. -/
theorem applyCCPe_of_rec {c : CfgM} {c' : CCState} {id : w64} {s : NState}
    (Hpe : ∀ k, k ∈ c'.cfg.ids → (s.gh.pe !! k).isSome = true) : ApplyCCPe c c' id s :=
  fun _ _ _ v hv _ => Hpe v hv

open Iris.ProofMode in
/-- I-R. (2026-12-13, W02 `hBF` stage 3) A weaker fact of `ownRawNodeWith`. -/
theorem ownRawNodeWith_mono (φ ψ : NState → Prop) (H : ∀ s, φ s → ψ s) (γ : RaftNames) (rn : Loc)
    (id : w64) (rs : RNState) :
    ownRawNodeWith (GF := GF) φ γ rn id rs ⊢ ownRawNodeWith ψ γ rn id rs := by
  iintro Hw
  iunfold ownRawNodeWith at Hw
  iunfold ownRawNodeWith
  icases Hw with ⟨%s, %cf, %fp, %ds, %rnv, %sv, %hprev, %steps, %gc, %Hφs, Hw⟩
  iexists s, cf, fp, ds, rnv, sv, hprev, steps, gc
  isplitr
  · ipureintro; exact H s Hφs
  iexact Hw

open Iris.ProofMode in
/-- I-R. (2026-12-13, W02 `hBF` stage 3) In a static cluster every id has `peerEvidence`
(`cfgCommitted` holds of any configuration). -/
theorem peerEvidence_static (γ : RaftNames) (Hst : γ.reDyn = none) (k : w64) :
    ⊢ peerEvidence (GF := GF) γ k := by
  iunfold peerEvidence
  iright
  iexists cfgM ∅ ∅, { cfgM ∅ ∅ with autoLeave := true }
  iunfold cfgCommitted
  isplitr
  · ileft; ipureintro; exact Hst
  isplitr
  · ileft; ipureintro; exact Hst
  ipureintro
  intro h
  have := congrArg CfgM.autoLeave h
  simp [cfgM] at this

open Iris.ProofMode in
/-- I-R. (2026-12-13, W02 `hBF` stage 3) **A static node records a set of ids** read off its state
(`ownRawNode_peRecSet` with `peerEvidence_static`); a dynamic one records nothing. -/
theorem ownRawNode_peRecStatic (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState)
    (X : NState → GSet w64) (HX : ∀ s k, X { s with gh := { s.gh with pe := insert k s.gh.pe } } = X s) :
    ownRawNode (GF := GF) γ rn id rs ⊢
      ownRawNodeWith (fun s => γ.reDyn = none → ∀ k, k ∈ X s → (s.gh.pe !! k).isSome = true) γ rn id rs := by
  iintro H
  by_cases Hst : γ.reDyn = none
  · ihave H := ownRawNode_peRecSet γ rn id rs X HX $$ [] H
    · imodintro; iintro %k -; iapply peerEvidence_static γ Hst k
    iapply ownRawNodeWith_mono _ _ (fun s h _ => h) $$ H
  · ihave H := ownRawNode_with_true γ rn id rs $$ H
    iapply ownRawNodeWith_mono _ _ (fun s _ h => absurd h Hst) $$ H

/-- `r.Step(m)` on a message from the network, `r` the node's raft struct: the tail of
`RawNode.Step` (its guards are `run`'s own code). (2026-10-16, stage R5: the message is the
pointer `ml`, given for good as `raft.Step` takes it (`msgIn ml □ st`); the facts over its state
`st`.) (D22 S-d4, 2026-10-21) A `MsgSnap` too, as `RawNode.Step` takes it (until then a premise
`Type ≠ MsgSnap`): outside the no-snapshot mode, (2026-10-28, stage U3c) in either mode (until then
the static mode only, `DynNoSnap`), with its snapshot's facts and certificate (`"#Hsnap"`); after it
a snapshot may be pending (`psnap`). -/
theorem wp_rn_raft_Step_net (wp_raft_Step : raft.Step.spec (GF := GF) (hG := hG))
    (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (r : Loc) (ml : Loc) (st : MsgSt)
    (Hok : NetMsgOk id st)
    -- (2026-10-17) as `RawNode.Step`'s: the ceiling covers the message's term and a transfer's
    -- campaign (until 2026-10-29, stage U4, a pre-vote request only after a bootstrap)
    (Hmtc : uint.Z st.msg.Term' ≤ uint.Z rs.tc)
    (Htn : st.msg.Type' = MsgTimeoutNow →
      max (uint.Z rs.term) (uint.Z st.msg.Term') + 1 ≤ uint.Z rs.tc)
    -- (D19i part 1) the floor not raised (a `MsgTimeoutNow` campaigns)
    (Hflw : rs.flw = false)
    (HtrG : γ.reTrace = none) :
    -- (raft-final phase 2, 2026-10-29: until then premises `Hxt : MsgTransferLeader → γ.reNoXfer =
    -- false` and `Hsnp : MsgSnap → γ.reNoSnap = false`; `raft.Step`'s no-snapshot premise is now
    -- `ownRaftPhys`'s `NsCap`, and a stamped transfer request takes its witness, `"#Hxfer"`)
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
        ownRawNode γ rn id rs ∗ rn.[RawNode, go!"raft"] ↦□ r ∗
        msgInC (γ.maxData.isSome && movesB st.msg.Type') ml DFrac.discard st ∗
        -- (raft-final phase 2) a stamped transfer request's witness that the node leads its term
        -- (`netP`'s, `raft.Step`'s `"#Hxfer"`)
        □ (⌜st.msg.Type' = MsgTransferLeader ∧ st.msg.Term' ≠ W64 0⌝ -∗
          isLeader γ id st.msg.Term') ∗
        -- (2026-12-01, #66 T2 phase 4b) F3 of its abstraction (`netP`'s, `raft.Step`'s `"#Hf3"`)
        replyEntered γ st ∗
        □ (∀ a, ⌜msgAbs st (some a)⌝ -∗ msgF3 γ a) ∗
        -- (D22 S-d4) but a snapshot's, whose abstraction is `absSnap` (below)
        □ (∀ ty, ⌜mtypeOf st.msg.Type' = some ty⌝ -∗ ⌜ty ≠ .snap⌝ -∗
          isMessage γ (absMsg ty st.msg st.ents st.ctx)) ∗
        -- (D22 S-d4) a snapshot's facts and certificate, as `RawNode.Step`'s `"#Hsnap"`
        □ (⌜st.msg.Type' = MsgSnap⌝ -∗
           ∃ (sv : SnapshotM) (scfg : CSLists),
             ⌜st.snap = some sv ∧ scfg = sv.Metadata'.ConfState'.lists ∧
               uint.Z sv.Metadata'.Index' < 2^61 ∧
               -- (auth-lease S4, 2026-11-16) outside the no-snapshot mode
               γ.reNoSnap = false⌝ ∗
             isMessageC γ (absSnap st.msg sv scfg) ∗ snapDataOk γ sv.Metadata'.Index' sv.Data' ∗
             -- (2026-10-26, D22 J2) its receiver-local fact
             snapLocal γ id sv.Metadata'.Index') ∗
        rdCred γ (if st.msg.Type' = MsgReadIndex then 1 else 0) ∗ £ 1 }}
      (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"Step")) (Val #ml))
    {{ (err : GoInterface) (t : w64), RET #err;
        ownRawNode γ rn id
          { rs with term := t, psnap := rs.psnap || decide (st.msg.Type' = MsgSnap) } ∗
        ⌜uint.Z rs.term ≤ uint.Z t ∧ uint.Z t ≤ uint.Z rs.tc ∧
          (st.msg.Type' ≠ MsgPreVoteResp →
            uint.Z t ≤ max (uint.Z rs.term) (uint.Z st.msg.Term') +
              (if st.msg.Type' = MsgTimeoutNow then 1 else 0))⌝ }} := by
  -- (2026-11-10, Q8 stage 1 slice 11) `Step`'s untraced instance (`TracedUntracedRaftStep.lean`)
  have wp_raft_Step := raft.Step.untraced wp_raft_Step
  rcases st with ⟨m, ents, sn, ctx, rsp⟩
  have Hok0 := Hok
  simp only [NetMsgOk] at Hok0 Htn Hmtc ⊢
  obtain ⟨Hty, -⟩ := Hok0
  have Hps' : (rs.psnap || decide (m.Type' = MsgSnap)) = false → rs.psnap = false :=
    fun h => (Bool.or_eq_false_iff.1 h).1
  iintro %Φ ⟨#Hpkg, Hrn, #Hr, Hmin, #Hxf, #Hreply, #Hf3n, #Hmsg, #Hsnap, Hcred, Hlc⟩ HΦ
  -- (W02 `hBF`, stage 2) a reply's sender recorded first (`PeRec`, `raft.Step`'s premise)
  ihave Hrn := ownRawNode_peRec γ rn id rs ⟨m, ents, sn, ctx, rsp⟩ $$ Hreply Hrn
  iNamed Hrn
  ihave #Hr' := rawNodeOwn_raft rn rnv $$ Hrn
  icombine Hr Hr' gives %Heq
  subst Heq
  icases ownStepGhost_bootTerms γ _ cf id s $$ Hghost with ⟨%Hbt0, Hghost⟩
  icases ownStepGhost_term0 γ _ cf id s $$ Hghost
    with ⟨%Hb1, Hghost⟩
  -- (auth-lease S4, 2026-11-16) a `MsgSnap` is outside the no-snapshot mode (`"#Hsnap"`), so the
  -- node is (`NsLink`)
  icases ownRaftPhysC_sn cf rnv.raft' id s $$ Hphys with ⟨%Hns0, Hphys⟩
  ihave %Hsnp : ⌜m.Type' = MsgSnap → γ.reNoSnap = false⌝ $$ []
  · by_cases hty : m.Type' = MsgSnap
    · ihave ⟨%sv0, %scfg0, %Hp0, -⟩ := Hsnap $$ %hty
      ipureintro; exact fun _ => Hp0.2.2.2
    · ipureintro; exact fun h => absurd h hty
  icases ownStepGhost_nsLink γ _ cf id s $$ Hghost with ⟨%Hnl, Hghost⟩
  have Hnsm : m.Type' = MsgSnap → s.gh.ns = false := fun h => by
    rw [Hnl.1]; exact Hsnp h
  have HnP : m.Type' ≠ MsgProp := by not_net
  icases ownRaftPhysC_preFacts cf rnv.raft' id s (Hpvoff.guard rs.capplied gc (ds := ds)) $$ Hphys with ⟨%Hpf, Hphys⟩
  -- (D22 S-d3b) the log and what the storage will hold, before the step (`ackInv`'s carry)
  icases ownRaftPhysC_persistRel cf rnv.raft' id s $$ Hphys with ⟨%Hpr, Hphys⟩
  icases ownRaftPhysC_snapPrev cf rnv.raft' id s $$ Hphys with ⟨%Hspv, Hphys⟩
  icases ownRaftPhysC_gh cf rnv.raft' id s $$ Hphys with ⟨%Hgh0, Hphys⟩
  have Hrel := fun h => Hpr.2 (ack_snap_sip Hloan Hgh0.1.2.1 h)
  -- (2026-10-28, stage U4a) `delivered`'s terms are the log's, for a restore's record
  icases ownRaftPhysC_applying cf rnv.raft' id s $$ Hphys with ⟨%Hac0, Hphys⟩
  icases ownStepGhost_dlv_terms γ _ cf id s rs.delivered
    (by have := uint_Z_nonneg s.logst.applying; rw [Hdlen]; omega) Hac0 $$ Hdeliv Hghost
    with ⟨%Hdag, Hghost⟩
  -- (out_size C3) the node's flag is the cluster's (`certLink`)
  icases ownStepGhost_certLink γ _ cf id s $$ Hghost with ⟨#Hlink, Hghost⟩
  iunfold certLink at Hlink
  icases Hlink with ⟨-, -, %Hszl, -⟩
  rw [← Hszl] at *
  iapply wp_fupd
  wp_apply Hok.raftStep Hpvoff Htrm Hmtc Htn Hb1 (Hrnfl.1 Hflw) (wp_raft_Step cf _ γ _ id s ml m ents ctx sn rsp)
      Hwf
    (RNMode.pre_net Hpf (by not_net) (RNMode.toG_tie Hcftie)) Hnsm
    (by tr_none) Hφ $$ [$Hphys $Hghost $Hlc Hmin Hcred]
  · simp only [HnP, ↓reduceIte, named]
    isplitr
    · iexact Hxf
    -- (2026-12-01, T2 phase 4b) F3 (`netP`'s)
    isplitr
    · iexact Hf3n
    isplitl [Hmin]
    · isplitl [Hmin]
      · iexact Hmin
      isplitr
      · iempintro
      isplitr
      · ipureintro; not_net
      isplitr
      · ipureintro; intro _; exact Hok.resps
      isplitr
      · ipureintro; not_net
      imodintro
      iintro %ty %Hty' %Hne
      iapply Hmsg $$ %ty %Hty' %Hne
    isplitl [Hcred]
    · iexact Hcred
    -- (D22 S-d4) a snapshot's facts, at the static mode
    imodintro
    iintro %h
    icases Hsnap $$ %h with ⟨%sv0, %scfg0, %Hp0, #Hm0, #Hd0, -⟩
    iexists sv0, scfg0
    iframe Hm0 Hd0
    ipureintro; exact ⟨Hp0.1, Hp0.2.1, Hp0.2.2.1⟩
  simp only [HnP]
  iintro %err %s' %c' %md' ⟨Hphys, Hghost, %Hwf', %Href, %Hcc, -, %Hfr, %Hxwf, %Htm, %Hresp,
    %Hsfr, %Htrc, -⟩
  icases ownRaftPhysC_sn _ rnv.raft' id s' $$ Hphys with ⟨%Hsn1, Hphys⟩
  have Hc := Href.commit_mono
  have Hmtc' : uint.Z m.Term' ≤ uint.Z s.gh.tc := by rw [← Hpvoff.2.1]; exact Hmtc
  have Htc0 := Hpvoff.2.2.1
  by_cases Hs : m.Type' = MsgSnap
  · -- (D22 S-d4) a snapshot, as `RawNode.Step`'s: the static mode, the restore's configuration;
    -- any queue, the acknowledgement's facts carried across the restore (`ackInv_snap`)
    obtain ⟨⟨Ha, Hu, Hsd, Hsg, Hpre, Hgh, Hfl', Hap', Ht1, Ht2, Hpcs⟩, Hsl⟩ := Hsfr Hs
    -- (2026-10-28, stage U0) at the configuration it started at (until then the restore's)
    have e2 := Hcc (fun h => by rw [Hs] at h; simp [MsgSnap, MsgStorageAppendResp] at h); subst c'
    icases Hsnap $$ %Hs with ⟨%sv0, %scfg0, %Hp0, #Hm0, -, #Hloc0⟩
    obtain ⟨Hsn0, Hcl0, -⟩ := Hp0
    have Hsl0 := Hsl sv0 Hsn0
    -- (2026-10-26, D22 J2) the pending snapshot kept, or the message's, local to the node
    ihave #Hincoming := restoredSnapSource_of_message γ id m sv0 scfg0
      (Hok.2.2.2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr Hs))))) $$ Hm0
    ihave #Hhist' := restoredSnapHistory_step γ id Hsl0 $$ Hhist Hincoming
    imod restoreLedger_step γ id rs.sn scfg0
      (Hok.2.2.2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr Hs))))) Href.voteLe.1 Hsl0 Href.commit_mono Href.snapQueue $$ Hledger Hm0 with Hledger'
    ihave #Hsloc' : snapLocOk γ id s'.logst.snap $$ []
    · rcases Hsl0 with ⟨-, h2, -, -⟩ | ⟨-, -, h2, -, hcm, hnm, -⟩
      · rw [h2]; iexact Hsloc
      · rw [h2]; iapply (snapLocOk_some γ id (snapId sv0)).2
        -- (2026-11-26, #33 parity B1) past the bootstrap log: at or below its end the node has
        -- the snapshot's entry (a boot entry), which the restore excludes
        ihave %Hl2 := isMessage_snap_bootTerm γ (absSnap m sv0 scfg0) rfl $$ [Hm0]
        · iapply isMessageC_isMessage γ _ $$ Hm0
        isplitr
        · isplitr
          · rw [show (snapId sv0).index' = sv0.Metadata'.Index' from rfl]; iexact Hloc0
          ipureintro; show _ < uint.Z sv0.Metadata'.Index'
          refine Int.lt_of_not_ge fun Hge => hnm ?_
          show plogTermAt s.logst.prev (s.logst.sents ++ s.logst.uents) sv0.Metadata'.Index' =
            some sv0.Metadata'.Term'
          rw [Hbt0 _ hcm (by omega)]; exact Hl2 Hge
        iexact Hincoming
    -- (2026-10-28, stage U3c) in either mode: the ghost part at a new full prefix (a restore's)
    obtain ⟨fp', ds', Hmd, Hfp'⟩ := RNMode.stepOut_snap Href Hs
    ihave Hghost : ownStepGhost γ (rs.mode.toG ⟨rs.capplied, gc, fp', ds'⟩) cf id s' $$ [Hghost]
    · rw [← Hmd]; iexact Hghost
    have HnT : m.Type' ≠ MsgTimeoutNow := by rw [Hs]; simp [MsgSnap, MsgTimeoutNow]
    have Ht3' : m.Type' ≠ MsgPreVoteResp → uint.Z s'.term ≤ max (uint.Z s.term) (uint.Z m.Term') +
        (if m.Type' = MsgTimeoutNow then 1 else 0) := by
      intro _; rw [ite_eq_right HnT]; omega
    have Hle : uint.Z s'.term ≤ uint.Z s.gh.tc := by
      have := Int.max_le.2 ⟨Htc0, Hmtc'⟩; omega
    ihave #HG2 := isMessage_snap_leadFull γ m sv0 scfg0 $$ [Hm0]
    · iapply isMessageC_isMessage γ _ $$ Hm0
    ihave #Hstr' : ackInv γ
        { rs with term := s'.term, psnap := rs.psnap || decide (m.Type' = MsgSnap) } s' $$ []
    · iapply ackInv_snap γ rfl Hstok Ht1 Hsd Hsl0 Hrel Hpr.1 $$ Hstrecs HG2
    -- (session bp6) a boot-pending node stays one (`ownRawNode_bootPendR`)
    icases ownRawNode_bootPendR γ rs gc fp' ds' cf rnv.raft' id s'
        (fun hd hb => BootPendR.pre_step ((Hcftie hd).2.2 hb) rfl Hpcs.2.2 Hc) $$ Hphys Hghost
      with ⟨%Hbp', Hphys, Hghost⟩
    imodintro
    iapply HΦ $$ %err %s'.term
    isplitl
    · iapply ownRawNode_intro γ rn id
          { rs with term := s'.term, psnap := rs.psnap || decide (m.Type' = MsgSnap) } s' cf fp'
          rnv sv hprev steps (Hcftie := RNTie.mono Hcftie rfl rfl rfl rfl fun hd hb _ => Hbp' hd hb) Hwf' Hin
          Hasync (by rw [Ha]; exact Hdlen) (by rw [Hu]; exact Hunp)
          (fun h => by have h1 := h.1; simp [Hs] at h1)
          (stepsOk_mono_st s s' _ Ht1 Hsd Hc Ha (tc_le_of_gh Hgh) Hstok) rfl
          (by rw [Hsg]; exact ⟨Hstor.1, by rw [Hsn1.2, Hgh, ← Hns0.2]; exact Hstor.2⟩)
          ((Hpvoff.step rfl rfl Hpre Hgh Hle Hpcs (by not_net)).fp_pc Hfp')
          (by rw [Hgh]; exact Hrs_out) (by rw [Hgh]; exact Hrs_unst) (Int.le_trans Hrs_clb Hc)
          (RNFl.keep Hrnfl Hfl' (by rw [Hap']; exact Int.le_refl _) Ha)
          (Hloan.step s'.term Hgh (fun _ => ⟨by
              rcases Hsl0 with ⟨-, h2, -, -⟩ | ⟨-, -, h2, -, h3, -⟩
              · exact .inl h2
              · exact .inr ⟨_, h2, h3, by simp [Hs]⟩, Hfl', Hsd, Hu, Ha, Hc⟩)
              ⟨by
                rcases Hsl0 with ⟨-, h2, -, -⟩ | ⟨-, -, h2, -, h3, -⟩
                · exact .inl h2
                · refine .inr ⟨_, h2, h3, ?_⟩
                  have := uint_Z_nonneg s.logst.applying; rw [Hdlen]; omega, Hc⟩)
          (Hsdt.snap Hdag Hsl0) Hrole
          (Hphs.snapStep rfl rfl rfl (HsLe.of_step Href.voteLe Hc) Hsl0
            (fun l hl => (Hloan.2.2.1 l hl).2.2.1)) $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstr' Hloanc Hsloc' Hhist' Hledger' [Hdur] Hdd
      · -- (durability stage II (i)) the step keeps `durTie`'s fields
        -- (2026-12-01, #66 T3b) the restore's drop witness (`durTie_snap`)
        ihave #HGc := isMessage_snap_cert γ m sv0 scfg0 $$ [Hm0]
        · iapply isMessageC_isMessage γ _ $$ Hm0
        have Hto : m.To' = id := NetMsgOk.to_app_snap Hok (.inr Hs)
        ihave #Hf3s : snapF3 (GF := GF) γ id m sv0 $$ []
        · unfold snapF3
          rw [← Hto, ← msgF3_absSnap γ m sv0 sv0.Metadata'.ConfState'.lists]
          iapply Hf3n $$ %(absSnap m sv0 sv0.Metadata'.ConfState'.lists)
            %(Or.inr (Or.inr ⟨sv0, by rw [Hs]; exact mtypeOf_MsgSnap, Hsn0, rfl⟩))
        iapply durTie_snap γ (rs := rs) (rs' := { rs with term := s'.term, psnap := rs.psnap || decide (m.Type' = MsgSnap) }) (s := s) (by rfl) (by rfl) Hsd Ht1 Hsl0 Hpr
          (snapCond_sip Hloan Hgh0.1.2.1) Hspv (fun l hl => (Hloan.2.2.1 l hl).2.2.1)
          Hphs.durTV.1 $$ Hdur HGc Hf3s
    ipureintro
    rw [Htrm]
    exact ⟨Ht1, by rw [Hpvoff.2.1]; exact Hle, Ht3'⟩
  have e1 := Href.keep (by not_net) Hs (fun h => absurd h (by not_net)); subst e1
  have e2 := Hcc (fun h => absurd h (by not_net)); subst c'
  -- (raft-final phase 2) a transfer request may record its forward in `xw` (`"%Hxwframe"`): the frame
  -- is `NetFrame` at the ghost state before the step, which the step changes only in `xw`
  have HfrX : NetFrame s { s' with gh := s.gh } ∧ s'.gh = { s.gh with xw := s'.gh.xw, xt := s'.gh.xt, xs := s'.gh.xs, xsrc := s'.gh.xsrc, ak := s'.gh.ak } := by
    by_cases hx : m.Type' = MsgTransferLeader ∨ (m.Type' = MsgAppResp ∧ m.From' ≠ id ∧ s.lt ≠ W64 0)
    · exact ⟨(Hxwf hx).1, (Hxwf hx).2.1⟩
    · obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, -, a9, a10⟩, a8, -⟩ :=
        Hfr Hs (by not_net) (fun h => hx (.inl h)) (fun h => absurd h (by not_net))
          (fun h1 h2 => Classical.byContradiction fun h3 => hx (.inr ⟨h1, h2, h3⟩))
      exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, rfl, a9, a10⟩, by rw [a8]⟩
  obtain ⟨⟨Ha, Hsn, Hu, Hpv, Hsd, Hsg, Hpre, -, Hfl', Hap'⟩, Hgx⟩ := HfrX
  simp only at Ha Hsn Hu Hpv Hsd Hsg Hpre Hfl' Hap'
  obtain ⟨Ht1, -, Ht3, Hip4, Ht5, Hpcs⟩ := Htm Hs
  have Ht3' : m.Type' ≠ MsgPreVoteResp → uint.Z s'.term ≤ max (uint.Z s.term) (uint.Z m.Term') +
      (if m.Type' = MsgTimeoutNow then 1 else 0) := by
    intro hpr
    by_cases h : m.Type' = MsgTimeoutNow
    · rw [ite_eq_left h]; exact Ht5 h
    · rw [ite_eq_right h]; have := Ht3 (by not_net) hpr h; omega
  have Hle : uint.Z s'.term ≤ uint.Z s.gh.tc := by
    by_cases hpr : m.Type' = MsgPreVoteResp
    · rcases (Hresp.2 hpr).1 with h | ⟨hp, h⟩
      · have := Int.max_le.2 ⟨Htc0, Hmtc'⟩; omega
      · have := Hpvoff.2.2.2.1 hp; omega
    · have h1 := Ht3' hpr
      by_cases h : m.Type' = MsgTimeoutNow
      · rw [ite_eq_left h] at h1
        have := Htn h; rw [Hpvoff.2.1, Htrm] at this; omega
      · rw [ite_eq_right h] at h1
        have := Int.max_le.2 ⟨Htc0, Hmtc'⟩; omega
  have Hstok' : StepsOk s' rs.steps := stepsOk_mono_le s s' _ Ht1 ⟨Hpv, (logStoreRec_stored Hsd)⟩ Hc Ha (Int.le_of_eq (congrArg _ (show s'.gh.tc = s.gh.tc by rw [Hgx]).symm)) Hstok
  -- (D22 S-d3b) the acknowledgement's facts across the step: a `MsgApp`'s truncation, at an entry of
  -- its leader's log (`ackInv_app`), or `offsetInProgress` not moved back
  ihave #Hstr' : ackInv γ
      { rs with term := s'.term, psnap := rs.psnap || decide (m.Type' = MsgSnap) } s' $$ []
  · by_cases Happ : m.Type' = MsgApp
    · ihave #Hm' := Hmsg $$ %MsgType.app %(by rw [Happ]; exact mtypeOf_MsgApp) %(by decide)
      rw [isMessage_absMsg_ctx γ .app m ents ctx (And.intro (by decide) (by decide))]
      ihave #Hents := isMessage_app_leadFull γ m ents $$ Hm'
      iapply ackInv_app γ rfl Hstok Ht1 Hpv Hsn (logStoreRec_stored Hsd) (Htrc.1 Happ) Hrel Hpr.1 $$ Hstrecs Hents
    · iapply ackInv_keep γ rfl Hstok Ht1 Hpv Hsn (logStoreRec_stored Hsd) (Hip4 Happ) $$ Hstrecs
  ihave #Hhist' := restoredSnapHistory_keep γ id Hsd $$ Hhist
  ihave Hledger' := restoreLedger_keep γ id rs.sn (s := s) (s' := s')
    (by first | exact Href.voteLe.1 | exact Hcv.1.voteLe.1 | exact Hvr.1 | omega)
    (logStoreRec_ksn Hsd) (by first | exact Href.commit_mono | exact Hcv.commit | exact Hc) (by first | exact Href.snapQueue | exact Hcv.queue | exact Hcv.1.snapQueue) $$ Hledger
  ihave #Hsloc' := snapLocOk_keep γ id (.inl Hsn) $$ Hsloc
  -- (session bp6) a boot-pending node stays one (`ownRawNode_bootPendR`)
  icases ownRawNode_bootPendR γ rs gc fp ds cf rnv.raft' id s'
      (fun hd hb => BootPendR.pre_step ((Hcftie hd).2.2 hb) rfl Hpcs.2.2 Hc) $$ Hphys Hghost
    with ⟨%Hbp', Hphys, Hghost⟩
  imodintro
  iapply HΦ $$ %err %s'.term
  isplitl
  · iapply ownRawNode_intro γ rn id
        { rs with term := s'.term, psnap := rs.psnap || decide (m.Type' = MsgSnap) } s' cf fp
        rnv sv hprev steps (Hcftie := RNTie.mono Hcftie rfl rfl rfl rfl fun hd hb _ => Hbp' hd hb) Hwf' Hin
        Hasync (by rw [Ha]; exact Hdlen) (by rw [Hu]; exact Hunp)
        (fun h => by rw [Hsn]; exact Hsnap ⟨Hps' h.1, h.2⟩)
        Hstok' rfl (by
          have Hsneq : s'.gh.sn = s.gh.sn := by rw [Hgx]
          rw [Hsg]; exact ⟨Hstor.1, by rw [Hsn1.2, Hsneq, ← Hns0.2]; exact Hstor.2⟩)
        (Hpvoff.step_xw rfl rfl Hpre Hgx Hle Hpcs (by not_net))
        (by rw [Hgx]; exact Hrs_out) (by rw [Hgx]; exact Hrs_unst) (Int.le_trans Hrs_clb Hc)
        (RNFl.keep Hrnfl Hfl' Hap' Ha)
        (Hloan.step_xw s'.term Hgx (fun _ => ⟨.inl Hsn, Hfl', (logStoreRec_stored Hsd), Hu, Ha, Hc⟩) ⟨Hsn, Hc⟩)
        (Hsdt.ofRec Hsn Hsd) Hrole
        (Hphs.keep rfl rfl rfl (HsLe.of_step Href.voteLe Hc) Hsn (ip_of_step Hip4 Htrc))
        (by rw [Hgx]; exact Hgtr) (by rw [Hgx]; exact Hglq) $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstr' Hloanc Hsloc' Hhist' Hledger' [Hdur] Hdd
    · -- (durability stage II (i)) the step keeps `durTie`'s fields; (2026-12-01, #66 T3b) a
      -- truncation's drop witness (`durTie_app`)
      by_cases Happ : m.Type' = MsgApp
      · ihave #Hm' := Hmsg $$ %MsgType.app %(by rw [Happ]; exact mtypeOf_MsgApp) %(by decide)
        rw [isMessage_absMsg_ctx γ .app m ents ctx (And.intro (by decide) (by decide))]
        ihave #Hents := isMessage_app_leadFull γ m ents $$ Hm'
        have Hto : m.To' = id := NetMsgOk.to_app_snap Hok (.inl Happ)
        ihave #Hf3a : appF3 (GF := GF) γ id m ents $$ []
        · unfold appF3
          rw [← Hto, ← msgF3_absApp γ m ents ctx]
          iapply Hf3n $$ %(absMsg .app m ents ctx)
            %(Or.inr (Or.inl ⟨.app, by rw [Happ]; exact mtypeOf_MsgApp, by decide, rfl⟩))
        iapply durTie_app γ (rs := rs) (rs' := { rs with term := s'.term, psnap := rs.psnap || decide (m.Type' = MsgSnap) }) (s := s) (by rfl) (by rfl) Hsn Hpv (logStoreRec_stored Hsd) Ht1
          (Htrc.1 Happ) Hpr (snapCond_sip Hloan Hgh0.1.2.1) Hphs.durTV.1 $$ Hdur Hents Hf3a
      · iapply durTie_congr γ (rs := rs) (s := s) (by rfl) (by rfl) Hsn Hpv (logStoreRec_stored Hsd)
          Ht1 (Hip4 Happ) (Htrc.2 Happ Hs) $$ Hdur
  ipureintro
  rw [Htrm]
  exact ⟨Ht1, by rw [Hpvoff.2.1]; exact Hle, Ht3'⟩

/-- A premise of `Step` about another message type: `MsgProp` (`W32 2`) is not it. -/
local macro "msg_ne" : tactic => `(tactic| (intro Hc; simp [MsgHup, MsgVote, MsgVoteResp,
  MsgPreVote, MsgPreVoteResp, MsgApp, MsgHeartbeat, MsgAppResp, MsgHeartbeatResp,MsgCheckQuorum, MsgSnap,
  MsgBeat, MsgStorageAppendResp, MsgStorageApplyResp, propMsgM, MsgProp, MsgForgetLeader, MsgUnreachable, MsgSnapStatus, MsgTimeoutNow, MsgTransferLeader] at Hc))

set_option hygiene false in
/-- A premise of `Step` about another message type, for a message of type `MsgProp`
(`Hty` in context). -/
local macro "msg_ne'" : tactic => `(tactic| (intro Hc; rw [Hty] at Hc; simp [MsgHup, MsgVote,
  MsgVoteResp, MsgPreVote, MsgPreVoteResp, MsgApp, MsgHeartbeat, MsgAppResp, MsgHeartbeatResp,MsgCheckQuorum,
  MsgSnap, MsgBeat, MsgStorageAppendResp, MsgStorageApplyResp, MsgProp, MsgReadIndex,
  MsgReadIndexResp, MsgForgetLeader, MsgUnreachable, MsgSnapStatus, MsgTimeoutNow, MsgTransferLeader] at Hc))

/-- A proposal's abstraction is legitimately sent, from the node's: `isMessage` of a
proposal reads only its term and entries, not its sender (2026-10-10). (2026-10-16, stage R5:
on the message's scalars.) -/
theorem isMessage_propose_from (γ : RaftNames) (m : MessageM) (ents : List EntryM)
    (x : w64) :
    ⊢ isMessage (GF := GF) γ (absMsg .propose m ents) -∗
      isMessage γ (absMsg .propose { m with From' := x } ents) := by
  iintro H
  unfold isMessage absMsg absMsgFrom at *
  iexact H

theorem isMessage_propose_pure (γ : RaftNames) (m : MessageM) (ents : List EntryM) :
    ⊢ isMessage (GF := GF) γ (absMsg .propose m ents) -∗
      ⌜m.Term' = W64 0 ∧ ents ≠ [] ∧ (ents.length : Int) < 2 ^ 61⌝ := by
  unfold isMessage absMsg absMsgFrom
  iintro ⟨%H, -⟩
  ipureintro; exact ⟨H.1, H.2.1, H.2.2.1⟩

/-- The proposal `Propose` builds is legitimately sent, given its entry's data. (2026-10-16,
stage R5: the records `propMsgM`, `propEntryM d`.) -/
theorem isMessage_propMsg (γ : RaftNames) (d : List w8) :
    ⊢ propData (GF := GF) γ (propEntryM d) -∗
      isMessage γ (absMsg .propose propMsgM [propEntryM d]) := by
  iintro #Hent
  unfold isMessage absMsg absMsgFrom
  isplitr
  · ipureintro
    -- (2026-11-12, G3 (a)) a normal entry
    exact ⟨rfl, List.cons_ne_nil _ _, by simp, fun e he => by
      rw [List.mem_singleton.1 he]; exact TrNoConf.of_normal γ rfl⟩
  iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => propData (GF := GF) γ e)).2
  iexact Hent

-- (2026-10-16, stage R5, D6) `isNode_propDataInv` is gone with the proposed slices' invariant.

/-- A proposal's conf-change entries' bytes, from their data's records (2026-10-13): each
entry of a proposal has its data (`entData`), which for a conf-change entry are bytes that
decode as its type says (`CCDecodes`). What `raft.Step` needs of a proposal (`ccEntsOk`).
(2026-10-16, stage R5, D6: the bytes are the entry's, so no invariant and no update; until then
the proposed slices' invariant gave them.) -/
theorem propData_ccEnts (γ : RaftNames) (ents : List EntryM) :
    ([∗list] e ∈ ents, propData (GF := GF) γ e) ⊢ ∃ cs, ccEntsOk ents cs := by
  induction ents with
  | nil =>
    iintro -
    iexists []
    unfold ccEntsOk
    iapply (BigSepL2.bigSepL2_nil (Φ := fun _ e o => ccEntOk (GF := GF) e o)).2
    iempintro
  | cons e es ih =>
    iintro #Hes
    icases (BigSepL.bigSepL_cons (Φ := fun _ e => propData (GF := GF) γ e)).1 $$ Hes
      with ⟨#He, #Hes'⟩
    icases ih $$ Hes' with ⟨%cs, #Hcs⟩
    -- (2026-10-27) either way the entry's bytes decode as its type says
    have Hdec : ∀ o, (propDataIs (GF := GF) γ e o ⊢ ⌜CCDecodes e.Type' e.Data'⌝) := by
      intro o
      cases o with
      | some d =>
        iintro He
        iunfold propDataIs at He
        icases He with ⟨%Hd, -⟩
        ipureintro; exact Hd.2.2
      | none =>
        iintro He
        iunfold propDataIs at He
        icases He with %Hz
        ipureintro; exact Hz.2
    have Hone : ∀ o, (propDataIs (GF := GF) γ e o ⊢ ∃ c, ccEntOk e c) := by
      intro o
      iintro He
      icases (Hdec o) $$ He with %Hdec
      by_cases H1 : e.Type' = W32 1
      · obtain ⟨m, Hm⟩ := Hdec.1 H1
        iexists some (.v1 m)
        simp only [ccEntOk]
        ipureintro; exact ⟨H1, Hm⟩
      by_cases H2 : e.Type' = W32 2
      · obtain ⟨m, Hm⟩ := Hdec.2.1 H2
        iexists some (.v2 m)
        simp only [ccEntOk]
        ipureintro; exact ⟨H2, Hm⟩
      iexists none
      unfold ccEntOk
      ipureintro
      rintro (h | h)
      · exact H1 h
      · exact H2 h
    iunfold propData at He
    icases He with ⟨%o, #He⟩
    icases (Hone o) $$ He with ⟨%c, #Hc⟩
    iexists c :: cs
    unfold ccEntsOk
    iapply (BigSepL2.bigSepL2_cons (Φ := fun _ e o => ccEntOk (GF := GF) e o)).2
    iframe Hc
    iexact Hcs

/-- `r.Step(m)` on a proposal (`m.From` set to the node's id, as `run` does), `r` the
node's raft struct: the batch owned, the proposal legitimately sent (its entries' data:
their updates deposited), its context. Either the one `Propose` built, or (2026-10-10)
one forwarded by a peer. (2026-10-16, stage R5: the message is the pointer `ml`, owned as
`raft.Step` takes a proposal (`msgIn ml 1 st`), already stamped (`Hfr`: `run` stores `From`
first, `msgPtsC_store_From`; `isMessage_propose_from` moves the abstraction); no proposed
slices' invariant (D6).) The error is `raft.Step`'s for a proposal (`"Herr"`): `nil` or
`ErrProposalDropped`, non-`nil` by `isInitialized` (`stepErr`; stage R7c, 2026-10-16). -/
theorem wp_rn_raft_Step_prop (wp_raft_Step : raft.Step.spec (GF := GF) (hG := hG))
    (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (r : Loc) (ml : Loc) (st : MsgSt)
    (Hty : st.msg.Type' = MsgProp) (Hfr : st.msg.From' = id)
    -- (2026-10-22, D38a) no responses (`raft.Step`'s `Hnors`)
    (Hrs : st.resps = [])
    (HtrG : γ.reTrace = none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
        ownRawNode γ rn id rs ∗ rn.[RawNode, go!"raft"] ↦□ r ∗
        msgInC γ.maxData.isSome ml (DFrac.own 1) st ∗
        isMessage γ (absMsg .propose st.msg st.ents) ∗
        -- (2026-10-19, D21 M6) its entries' tickets
        ([∗list] e ∈ st.ents, entTk γ e) ∗ £ 1 }}
      (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"Step")) (Val #ml))
    {{ (err : GoInterface), RET #err; ownRawNode γ rn id rs ∗ stepErr err }} := by
  -- (2026-11-10, Q8 stage 1 slice 11) `Step`'s untraced instance (`TracedUntracedRaftStep.lean`)
  have wp_raft_Step := raft.Step.untraced wp_raft_Step
  rcases st with ⟨m, ents, sn, ctx, rsp⟩
  simp only at Hty Hfr Hrs ⊢
  iintro %Φ ⟨#Hpkg, Hrn, #Hr, Hmin, #Hm, Htk, Hlc⟩ HΦ
  ihave #Hinit := isInitialized_access $$ Hpkg
  unfold isInitialized
  icases Hinit with ⟨%_, %_, %_, %_, %errPropDropped, %_, %_, %_, %_, %_, #Hinit⟩
  iNamed Hinit
  iNamed Hrn
  ihave #Hr' := rawNodeOwn_raft rn rnv $$ Hrn
  icombine Hr Hr' gives %Heq
  subst Heq
  icases ownRaftPhysC_sn cf rnv.raft' id s $$ Hphys with ⟨%Hns0, Hphys⟩
  ihave %Hpm := isMessage_propose_pure γ m ents $$ Hm
  obtain ⟨Hterm, Hne, Hlen⟩ := Hpm
  ihave #Hed : iprop([∗list] e ∈ ents, propData γ e) $$ []
  · iunfold isMessage at Hm
    simp only [absMsg, absMsgFrom]
    icases Hm with ⟨-, #Hed⟩
    iexact Hed
  icases propData_ccEnts γ ents $$ Hed with ⟨%cs, #Hcc⟩
  imod rdCred_zero_upd (GF := GF) γ with Hcr
  icases ownRaftPhysC_preFacts cf rnv.raft' id s (Hpvoff.guard rs.capplied gc (ds := ds)) $$ Hphys with ⟨%Hpf, Hphys⟩
  -- (out_size C3) the node's flag is the cluster's (`certLink`)
  icases ownStepGhost_certLink γ _ cf id s $$ Hghost with ⟨#Hlink, Hghost⟩
  iunfold certLink at Hlink
  icases Hlink with ⟨-, -, %Hszl, -⟩
  rw [← Hszl] at *
  wp_apply wp_raft_Step cf _ γ _ id s ml m ents ctx sn rsp
    (by simp only [StepMsg, stepMsgTypes]; rw [Hty]; simp [MsgProp])
    (by msg_ne') (by msg_ne')
    (by msg_ne') (by msg_ne')
    (by msg_ne') (by msg_ne')
    (by msg_ne') (by msg_ne')
    (by msg_ne') (by msg_ne')
    (by msg_ne')
    (fun _ => Hterm) (by msg_ne') (by msg_ne') (by msg_ne') (by msg_ne')
    (RestMsgOk.of_ne ⟨by msg_ne', by msg_ne', by msg_ne', by msg_ne', by msg_ne'⟩) Hwf
    (GMode.Pre.of_facts Hpf (by msg_ne') (by msg_ne') (RNMode.toG_tie Hcftie)) (fun h => absurd h (by msg_ne'))
    (by tr_none) (PeRec.of_ne (by msg_ne') (by msg_ne')) $$ [$Hphys $Hghost $Hlc Hmin Htk Hcr]
  · rw [Hty]
    simp only [ite_true]
    isplitr
    · imodintro
      iintro %h
      exact absurd h.1 (by simp [MsgProp, MsgTransferLeader])
    -- (2026-12-01, T2 phase 4b) F3: neither an append nor a snapshot
    isplitr
    · iapply msgF3s_of_ne _ _ (by first | (rw [Hty]; simp [MsgApp, MsgProp]) | (rcases Hty with h | h | h <;> rw [h] <;> simp [MsgApp]) | msg_ne | simp [MsgApp] | decide)
        (by first | (rw [Hty]; simp [MsgSnap, MsgProp]) | (rcases Hty with h | h | h <;> rw [h] <;> simp [MsgSnap]) | msg_ne | simp [MsgSnap] | decide)
    isplitl [Hmin Htk]
    · simp only [named]
      isplitl [Hmin]
      · rw [flag_moves movesB_MsgProp]; iexact Hmin
      isplitl [Htk]
      · isplitr
        · iexists cs
          iexact Hcc
        iexact Htk
      isplitr
      · ipureintro
        intro _
        exact ⟨Hne, Hlen⟩
      isplitr
      · ipureintro; intro _; exact Hrs
      isplitr
      · ipureintro
        intro Hc
        simp [MsgProp, MsgStorageApplyResp] at Hc
      · imodintro
        iintro %ty %Hty2 _
        rw [show mtypeOf MsgProp = some .propose from rfl] at Hty2
        cases Hty2
        iapply isMessage_ctx_intro _ .propose _ _ _ ⟨nofun, nofun⟩
        iexact Hm
    isplitl [Hcr]
    · simp [MsgProp, MsgReadIndex]; iexact Hcr
    · imodintro
      iintro %Hc
      simp [MsgProp, MsgSnap] at Hc
  iintro %err %s' %c' %md' ⟨Hphys, Hghost, %Hwf', %Href, %Hcc, %Hloc, %_, %_, %Htm, %_, -, %Hslg, Herr⟩
  icases ownRaftPhysC_sn _ rnv.raft' id s' $$ Hphys with ⟨%Hsn1, Hphys⟩
  ihave #Hstep : stepErr err $$ [Herr]
  · unfold stepErr
    icases Herr with (%Hnil | ⟨-, #Hpd⟩)
    · ileft; ipureintro; exact Hnil
    · iright
      unfold errProposalDropped
      icombine Hpd ErrPropDropped gives %Heq
      subst Heq
      iframe Hpd
      ipureintro; exact HErrPropDropped
  have Hc := Href.commit_mono
  have e1 := Href.keep (by msg_ne') (by msg_ne') (fun h => absurd h (by msg_ne')); subst e1
  have e2 := Hcc (by msg_ne'); subst c'
  obtain ⟨Hfr', Hap, -⟩ := Hloc.1 (fun h => absurd h (by msg_ne')) (.inl Hty)
  have Hap' := Hap (fun Hc => by rw [Hty] at Hc; simp [MsgProp, MsgStorageApplyResp] at Hc)
  ihave #Hstr' := ackInv_keep (rs' := rs) γ rfl Hstok (by rw [Hfr'.1]; exact Int.le_refl _)
    Hfr'.2.2.2.2.1 Hfr'.2.2.2.1 (logStoreRec_stored Hfr'.2.2.2.2.2.1) Hfr'.2.1 $$ Hstrecs
  ihave #Hhist' := restoredSnapHistory_keep γ id Hfr'.2.2.2.2.2.1 $$ Hhist
  ihave Hledger' := restoreLedger_keep γ id rs.sn (s := s) (s' := s')
    (by first | exact Href.voteLe.1 | exact Hcv.1.voteLe.1 | exact Hvr.1 | omega)
    (logStoreRec_ksn Hfr'.2.2.2.2.2.1) (by first | exact Href.commit_mono | exact Hcv.commit | exact Hc) (by first | exact Href.snapQueue | exact Hcv.queue | exact Hcv.1.snapQueue) $$ Hledger
  ihave #Hsloc' := snapLocOk_keep γ id (.inl Hfr'.2.2.2.1) $$ Hsloc
  -- (session bp6) a boot-pending node stays one (the role is kept: `LocalFrame`)
  icases ownRawNode_bootPendR γ rs gc fp ds cf rnv.raft' id s'
      (fun hd hb => BootPendR.local_step ((Hcftie hd).2.2 hb) rfl Hfr'.2.2.2.2.2.2.2.2.2.1 Hc)
      $$ Hphys Hghost
    with ⟨%Hbp', Hphys, Hghost⟩
  iapply HΦ
  isplitl
  rotate_left
  · iexact Hstep
  iapply ownRawNode_intro γ rn id rs s' cf fp rnv sv hprev steps
    (Hcftie := RNTie.mono Hcftie rfl rfl rfl rfl fun hd hb _ => Hbp' hd hb) Hwf' Hin Hasync
    (by rw [Hap']; exact Hdlen) (by rw [Hfr'.2.2.1]; exact Hunp)
    (by rw [Hfr'.2.2.2.1]; exact Hsnap)
    (stepsOk_mono s s' _ Hfr'.1 ⟨Hfr'.2.2.2.2.1, (logStoreRec_stored Hfr'.2.2.2.2.2.1)⟩ Hc Hap'
      (tc_le_of_gh Hfr'.2.2.2.2.2.2.2.2.1) Hstok)
    (by rw [Hfr'.1]; exact Htrm)
    (by rw [Hfr'.2.2.2.2.2.2.1]
        exact ⟨Hstor.1, by rw [Hsn1.2, Hfr'.2.2.2.2.2.2.2.2.1, ← Hns0.2]; exact Hstor.2⟩)
    (Hpvoff.keep rfl rfl Hfr'.2.2.2.2.2.2.2.1 Hfr'.2.2.2.2.2.2.2.2.1 Hfr'.1 Hfr'.2.2.2.2.2.2.2.2.2.1
      Hfr'.2.2.2.1 (PreGuardF.step (Htm (by msg_ne'))))
    (by rw [Hfr'.2.2.2.2.2.2.2.2.1]; exact Hrs_out) (by rw [Hfr'.2.2.2.2.2.2.2.2.1]; exact Hrs_unst)
    (Int.le_trans Hrs_clb Hc)
    (RNFl.keep Hrnfl Hfr'.2.2.2.2.2.2.2.2.2.2.1 Hfr'.2.2.2.2.2.2.2.2.2.2.2 Hap')
    (Hloan.keep Hfr'.2.2.2.2.2.2.2.2.1 Hfr'.2.2.2.1 Hfr'.2.2.2.2.2.2.2.2.2.2.1 (logStoreRec_stored Hfr'.2.2.2.2.2.1)
      Hfr'.2.2.1 Hap' Hc)
    (Hsdt.ofRec Hfr'.2.2.2.1 Hfr'.2.2.2.2.2.1) Hrole
    (Hphs.keep rfl rfl rfl (HsLe.of_step Href.voteLe Hc) Hfr'.2.2.2.1 (.inl Hfr'.2.1))
    (by rw [LocalFrame.ns Hfr']; exact Hgtr) (by rw [LocalFrame.ns Hfr']; exact Hglq) $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstr' Hloanc Hsloc' Hhist' Hledger' [Hdur] Hdd
  · -- (durability stage II (i)) the step keeps `durTie`'s fields
    iapply durTie_congr γ (rs := rs) (s := s) (by rfl) (by rfl) Hfr'.2.2.2.1 Hfr'.2.2.2.2.1 (logStoreRec_stored Hfr'.2.2.2.2.2.1) (by rw [Hfr'.1]; exact Int.le_refl _) Hfr'.2.1
          (Hslg.2 (by rw [Hty]; simp [MsgApp, MsgProp]) (by rw [Hty]; simp [MsgSnap, MsgProp])) $$ Hdur

end step

/-! ## `r.applyConfChange`, on the node (2026-10-13) -/

section applycc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-! ### The dynamic mode (2026-10-14, stage B7 part 2; moved here from
`RawNode__ApplyConfChange.lean` on 2026-10-15 for `node.run`'s `confc` arm) -/

/-- The dynamic model's reading of `ApplyCCOkC c'` (2026-10-14, stage B7 part 2): at a ghost part
over `c'`, a non-leader takes no step, a leader that stays a voter takes `reMatch`, `commit` by a
joint quorum of `c'` and `sendApps` (an `MsgApp` carrying its commit index, `ReplSends`), and a
removed or demoted leader takes `reMatch` and steps down (`StepR.stepDown`, with
`StepDownOnRemoval`) or (2026-10-25, T-M M2c) without it takes `reMatch` only and stays leader.
`applyCCOkC_step`'s `StepR` version: `StepR` has the step-down. -/
theorem applyCCOkC_stepR {Adm : List EntryM → CCState → Prop} {dec : CCDec} {B : Int} (c' : CfgM)
    (id : w64) (s s' : NState) (g : RGh) (H : ApplyCCOkC c' id s s')
    (hc : s.role = .leader → g.cfg.cfg = c') :
    StepR Adm dec id B (rOf s g) [] (rOf s' g) := by
  obtain ⟨prs, pvs, Hdom, Hmk, Hsw⟩ := H
  unfold SwitchOkC at Hsw
  by_cases Hl : s.role = .leader
  · rw [ite_eq_left (show ({ s with progress := prs, prvals := pvs, isLearner := learnerOfC c' id } :
        NState).role = .leader from Hl)] at Hsw
    have Hpl : (toPState s).role = .leader := by simp [toPState, Hl, proleRole]
    -- the new `Progress` values
    have H1 : StepCF c' id (toPState s) []
        (toPState { s with progress := prs, prvals := pvs, isLearner := learnerOfC c' id }) := by
      have e : toPState { s with progress := prs, prvals := pvs, isLearner := learnerOfC c' id } =
          { toPState s with matched := prvalsMatch pvs } := by simp [toPState, Hl]
      rw [e]
      refine .reMatch _ _ Hpl (fun v i hv => ?_)
      simp only [prvalsMatch, GMap.lookup_fmap'] at hv
      cases hp : pvs !! v with
      | none => rw [hp] at hv; cases hv
      | some p' =>
        rw [hp] at hv
        simp only [Option.map_some, Option.some.injEq] at hv
        subst hv
        rcases Hmk v p' hp with h0 | ⟨p, hp0, hm⟩
        · exact .inl h0
        · right
          simp [toPState, Hl, prvalsMatch, hp0, hm]
    have Hz := rOf_pci_zero s g
    by_cases Hv : id ∈ c'.voters
    · rw [ite_eq_left Hv] at Hsw
      obtain ⟨c, ms, pvs2, lt', Hc, Hms, Hmm, rfl⟩ := Hsw
      generalize Hs1 : ({ s with progress := prs, prvals := pvs, isLearner := learnerOfC c' id } :
        NState) = s1 at H1 Hc Hms Hmm
      have Hl1 : s1.role = .leader := by rw [← Hs1]; exact Hl
      have Hpl1 : (toPState s1).role = .leader := by simp [toPState, Hl1, proleRole]
      -- the commit
      have H2 : StepCF c' id (toPState s1) []
          (toPState { s1 with logst := { s1.logst with committed := c } }) := by
        rcases Hc with rfl | ⟨Hlt, Hle, Htm, Hq⟩
        · have e : ({ s1 with logst := { s1.logst with committed := s1.logst.committed } } : NState)
              = s1 := by cases s1; rfl
          rw [e]; exact .refl _
        · have e : toPState { s1 with logst := { s1.logst with committed := c } } =
              { toPState s1 with commit := c } := by simp [toPState, Hl1]
          rw [e]
          exact .commit _ c Hpl1 Hlt Hle Htm Hq
      generalize Hs2 : ({ s1 with logst := { s1.logst with committed := c } } : NState) = s2
        at H2 Hms
      have Hl2 : s2.role = .leader := by rw [← Hs2]; exact Hl1
      -- the appends
      have H3 : StepCF c' id (toPState s2) []
          (toPState { sendMsgs s2 ms with prvals := pvs2, lt := lt' }) := by
        have e : toPState { sendMsgs s2 ms with prvals := pvs2, lt := lt' } =
            toPState { sendMsgs s2 ms with prvals := pvs2 } := rfl
        rw [e, toPState_prvals (sendMsgs s2 ms) pvs2 (fun _ => by
          rw [Hmm]; rw [← Hs2]; rfl), toPState_sendMsgs]
        exact .sendApps _ ms (by simp [toPState, Hl2, proleRole]) Hms.replOk Hms.commitEq
          (Hms.snapTo (by
            rw [← Hs2, ← Hs1]
            show domSet prs ⊆ c'.voters ∪ c'.learners
            rw [Hdom]; exact GMap.subseteq_refl _))
      have HF := StepCF.trans _ _ _ _ _ H1 (StepCF.trans _ _ _ _ _ H2 H3)
      have HR := HF.toR (Adm := Adm) (dec := dec) (B := B) (rOf s g) rfl (hc Hl) Hz
      have Hfr : RFrame s { sendMsgs s2 ms with prvals := pvs2, lt := lt' } := by
        refine ⟨?_, ?_, fun _ => ⟨Hl, ?_⟩⟩ <;> (rw [← Hs2, ← Hs1]; try rfl)
      rw [rOf_frame _ _ g Hfr]
      exact HR
    · -- removed or demoted: `reMatch`, then the step-down with `StepDownOnRemoval`; (2026-10-25,
      -- T-M M2c) without it, `reMatch` only: the node stays leader
      rw [ite_eq_right Hv] at Hsw
      by_cases Hsd : ({ s with progress := prs, prvals := pvs, isLearner := learnerOfC c' id } :
        NState).sdr = true
      rotate_left
      · rw [if_neg Hsd] at Hsw
        subst Hsw
        generalize Hs1 : ({ s with progress := prs, prvals := pvs, isLearner := learnerOfC c' id } :
          NState) = s1 at H1 ⊢
        have HR1 := H1.toR (Adm := Adm) (dec := dec) (B := B) (rOf s g) rfl (hc Hl) Hz
        have Hfr1 : RFrame s s1 := by
          refine ⟨?_, ?_, fun _ => ⟨Hl, ?_⟩⟩ <;> (rw [← Hs1]; try rfl)
        rw [← rOf_frame _ _ g Hfr1] at HR1
        exact HR1
      rw [if_pos Hsd] at Hsw
      obtain ⟨pvs', rfl⟩ := Hsw
      generalize Hs1 : ({ s with progress := prs, prvals := pvs, isLearner := learnerOfC c' id } :
        NState) = s1 at H1 ⊢
      have HR1 := H1.toR (Adm := Adm) (dec := dec) (B := B) (rOf s g) rfl (hc Hl) Hz
      have Hfr1 : RFrame s s1 := by
        refine ⟨?_, ?_, fun _ => ⟨Hl, ?_⟩⟩ <;> (rw [← Hs1]; try rfl)
      rw [← rOf_frame _ _ g Hfr1] at HR1
      have Hl1 : s1.role = .leader := by rw [← Hs1]; exact Hl
      have Hrl : (rOf s1 g).p.role = .leader := by simp [rOf, toPState, Hl1, proleRole]
      have HR2 := StepR.stepDown (Adm := Adm) (dec := dec) (id := id) (B := B) (rOf s1 g) Hrl
      have Ht1 : s1.term = s.term := by rw [← Hs1]
      have e : RState.mk (pbecomeFollower (rOf s1 g).p (rOf s1 g).p.term (W64 0))
          (rOf s1 g).applied (W64 0) (rOf s1 g).snap (rOf s1 g).cidx (rOf s1 g).cfg (rOf s1 g).fp =
          rOf ({ becomeFollower s1 s1.term (W64 0) with prvals := pvs' } : NState) g := by
        have h1 := toPState_prvals (becomeFollower s1 s1.term (W64 0)) pvs'
          (fun h => by simp [becomeFollower] at h)
        have h2 := toPState_becomeFollower s1 s1.term (W64 0)
        unfold rOf
        rw [h1, h2]
        simp [pciR, becomeFollower, toPState, resetTo0, resetTo]
      rw [e] at HR2
      exact .trans _ _ _ _ _ HR1 HR2
  · rw [ite_eq_right (show ¬ ({ s with progress := prs, prvals := pvs, isLearner := learnerOfC c' id } :
        NState).role = .leader from Hl)] at Hsw
    subst Hsw
    have e : rOf { s with progress := prs, prvals := pvs, isLearner := learnerOfC c' id } g =
        rOf s g := by
      unfold rOf pciR
      simp [toPState, Hl]
    rw [e]
    exact .refl _

/-- What `ApplyCCOkC` keeps of the physical state, the removed leader's step-down included. -/
theorem applyCCOkC_frame {c' : CfgM} {id : w64} {s s' : NState} (H : ApplyCCOkC c' id s s')
    (Hwf : NStateWf s) :
    NStateWf s' ∧ s'.term = s.term ∧ s'.prevote = s.prevote ∧ s'.gh = s.gh ∧
      s'.logst = { s.logst with committed := s'.logst.committed } ∧
      uint.Z s.logst.committed ≤ uint.Z s'.logst.committed ∧
      -- (2026-10-17) no pre-candidate made (`RNPv`)
      (s'.role = .preCandidate → s.role = .preCandidate) ∧
      -- (2026-10-28, stage U3c) a follower stays one (`SnapFol`)
      (s.role = .follower → s'.role = .follower) := by
  rcases applyCCOkC_step (B := 0) c' id s s' H with ⟨-, Hr, Hsf, Htk, Ht, Hpv, Hg, Hl, Hc⟩ | ⟨Hl, Hv, Hsd, -⟩
  · exact ⟨⟨by rw [Hsf, Hr]; exact Hwf.1, by rw [Htk]; exact Hwf.2⟩, Ht, Hpv, Hg, Hl, Hc,
      fun h => by rw [← Hr]; exact h, fun h => by rw [Hr]; exact h⟩
  · obtain ⟨prs, pvs, -, -, Hsw⟩ := H
    unfold SwitchOkC at Hsw
    rw [ite_eq_left (show ({ s with progress := prs, prvals := pvs, isLearner := learnerOfC c' id } :
        NState).role = .leader from Hl), ite_eq_right Hv,
      if_pos (show ({ s with progress := prs, prvals := pvs, isLearner := learnerOfC c' id } :
        NState).sdr = true from Hsd)] at Hsw
    obtain ⟨pvs', rfl⟩ := Hsw
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [becomeFollower, resetTo0, resetTo, stepFuncOf]

/-- (2026-11-01, durability stage II (m)) `applyConfChange` keeps the term and the vote (a removed
leader steps down at its own term). -/
theorem applyCCOkC_voteLe {c' : CfgM} {id : w64} {s s' : NState} (H : ApplyCCOkC c' id s s') :
    PVoteLe (toPState s) (toPState s') := by
  rcases applyCCOkC_step (B := 0) c' id s s' H with ⟨Hst, -⟩ | ⟨Hl, Hv, Hsd, -⟩
  · exact StepC.voteLe Hst
  · obtain ⟨prs, pvs, -, -, Hsw⟩ := H
    unfold SwitchOkC at Hsw
    rw [ite_eq_left (show ({ s with progress := prs, prvals := pvs, isLearner := learnerOfC c' id } :
        NState).role = .leader from Hl), ite_eq_right Hv,
      if_pos (show ({ s with progress := prs, prvals := pvs, isLearner := learnerOfC c' id } :
        NState).sdr = true from Hsd)] at Hsw
    obtain ⟨pvs', rfl⟩ := Hsw
    exact PVoteLe.of_eq (by simp [toPState, becomeFollower, resetTo0, resetTo])
      (by simp [toPState, becomeFollower, resetTo0, resetTo])

/-- `ccStepB`'s answer is `ccApplyM`'s, of fewer than `2^62` tracked ids. -/
theorem ccStepB_some {op : CCOp} {s s' : CCState} (h : ccStepB op s = some s') :
    ccApplyM op.1 op.2 s = some s' ∧ GMap.size s'.cfg.ids < 2 ^ 62 := by
  unfold ccStepB at h
  cases h1 : ccApplyM op.1 op.2 s with
  | none => rw [h1] at h; cases h
  | some s2 =>
    rw [h1] at h
    simp only [Option.bind_some] at h
    split at h
    · cases h; exact ⟨rfl, by assumption⟩
    · cases h


/-- (2026-10-29, stage U7) A leader's term is past `0` (`ownRaftGhost_term_nz`), at the node's
struct state: what `applyConfChange`'s `switchToConfig` needs for `send`'s stamp. -/
theorem ownRaftGhost_leader_tnz (γ : RaftNames) (id : w64) (s : NState) {md : Bool} :
    ⊢ ownRaftGhost (GF := GF) γ id (toPState s) md -∗ ⌜s.role = .leader → s.term ≠ W64 0⌝ := by
  iintro Hg
  by_cases hl : s.role = .leader
  · ihave %H := ownRaftGhost_term_nz γ id (toPState s)
      (by rw [toPState_role, hl]; decide) $$ Hg
    ipureintro; exact fun _ => H
  · ipureintro; exact fun h => absurd h hl

/-- (2026-10-29, stage U7) `ownRaftGhost_leader_tnz` through `ownStepGhost`. -/
theorem ownStepGhost_leader_tnz (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState) :
    ⊢ ownStepGhost (GF := GF) γ md c id s -∗ ⌜s.role = .leader → s.term ≠ W64 0⌝ := by
  unfold ownStepGhost
  iintro ⟨Hg, -⟩
  iapply ownRaftGhost_leader_tnz $$ Hg


/-- (raft-final phase 2) `applyConfChange` keeps the leader witness (`leadW`): a `StepC` receiving
nothing, or a removed leader's step-down, which records no leader (`applyCCOkC_step`). -/
private theorem leadW_applyCC (γ : RaftNames) {c' : CfgM} {id : w64} {s s' : NState}
    (H : ApplyCCOkC c' id s s') :
    leadW (GF := GF) γ id (toPState s) ⊢ leadW γ id (toPState s') := by
  rcases applyCCOkC_step (B := 0) c' id s s' H with ⟨Hst, -⟩ | ⟨-, -, -, ps1, -, Hps⟩
  · iintro #Hl
    iapply leadW_stepC γ c' id 0 _ [] _ Hst $$ [] Hl
    iapply (BigSepL.bigSepL_nil (Φ := fun _ m => isMessage (GF := GF) γ m)).2
    iempintro
  · iintro -
    iapply leadW_none
    rw [Hps]; rfl

/-- (session bp6) `wp_applyConf_dyn`'s two arms, more decisions recorded. -/
theorem applyConf_arms_mono (γ : RaftNames) (rs : RNState) (dec : CCDec) (c0 : CCState) (k : Nat) (b' : Bool)
    (e : EntryM) (cs' : CCState) (ccm : ConfChangeV2M) (D : List EntryM) (M ds : DecMap)
    (Hpre : (rs.bpend = false ∧
        DynCCPreOp (effDec dec M) D rs.capplied rs.cfg (ccm.transition, ccm.changes) k e cs') ∨
      (rs.bpend = true ∧ rs.capplied = k ∧ CCGood rs.cfg ∧
        ccStepB (ccm.transition, ccm.changes) rs.cfg = some cs' ∧ k < D.length ∧ D[k]? = some e ∧
        IsConfEnt e ∧ ∃ (op' : CCOp) (G' : CCState),
          effDec dec M (D.take k) e = some (.apply op') ∧
          cfgFold (effDec dec M) c0 (D.take (k + 1)) = some G' ∧
          ((b' = true → k + 1 < γ.reBoot.length) ∧ (b' = false → G' = cs')))) (h : M ⊆ ds) :
    (rs.bpend = false ∧
        DynCCPreOp (effDec dec ds) D rs.capplied rs.cfg (ccm.transition, ccm.changes) k e cs') ∨
      (rs.bpend = true ∧ rs.capplied = k ∧ CCGood rs.cfg ∧
        ccStepB (ccm.transition, ccm.changes) rs.cfg = some cs' ∧ k < D.length ∧ D[k]? = some e ∧
        IsConfEnt e ∧ ∃ (op' : CCOp) (G' : CCState),
          effDec dec ds (D.take k) e = some (.apply op') ∧
          cfgFold (effDec dec ds) c0 (D.take (k + 1)) = some G' ∧
          ((b' = true → k + 1 < γ.reBoot.length) ∧ (b' = false → G' = cs'))) := by
  have hl := effDec_mono dec h
  rcases Hpre with ⟨hb, hp⟩ | ⟨hb, hk, hgd, htr, h2, h3, h4, op', G', hd, hf, hG⟩
  · exact .inl ⟨hb, hp.mono_dec hl⟩
  · exact .inr ⟨hb, hk, hgd, htr, h2, h3, h4, op', G', hl _ _ _ hd, cfgFold_mono hl hf, hG⟩

/-- (session bp6) **`wp_applyConf_dyn`'s two arms, read at the ghost part**: the ghost configuration
`gc` (the decided fold at the configuration index) steps by the decision at `k` to `gc'`, the tracker
by the change handed in to `cs'`; `gc'` is `cs'` unless the node stays boot-pending. -/
theorem applyConf_arms (γ : RaftNames) (rs : RNState) (dec : CCDec) (c0 : CCState) {h0 : CfgOk c0}
    (h1 : CCGood c0) (hm : rs.mode = .dyn dec c0 h0 h1) (k : Nat) (b' : Bool) (e : EntryM) (cs' : CCState)
    (ccm : ConfChangeV2M) (D : List EntryM) (ds : DecMap) (gc : CCState) (r : RState) {cf : CfgM}
    {s : NState} (Hcftie : RNTie γ rs gc cf s)
    (Hcfg : cfgFold (effDec dec ds) c0 (r.full.take rs.capplied) = some gc) (Hdp : D <+: r.full)
    (Hpre : (rs.bpend = false ∧
        DynCCPreOp (effDec dec ds) D rs.capplied rs.cfg (ccm.transition, ccm.changes) k e cs') ∨
      (rs.bpend = true ∧ rs.capplied = k ∧ CCGood rs.cfg ∧
        ccStepB (ccm.transition, ccm.changes) rs.cfg = some cs' ∧ k < D.length ∧ D[k]? = some e ∧
        IsConfEnt e ∧ ∃ (op' : CCOp) (G' : CCState),
          effDec dec ds (D.take k) e = some (.apply op') ∧
          cfgFold (effDec dec ds) c0 (D.take (k + 1)) = some G' ∧
          ((b' = true → k + 1 < γ.reBoot.length) ∧ (b' = false → G' = cs')))) :
    ∃ gc', rs.capplied ≤ k ∧ k < D.length ∧ D[k]? = some e ∧ IsConfEnt e ∧
      CfgKeep (effDec dec ds) D rs.capplied k gc ∧ ∃ op' : CCOp,
      effDec dec ds (D.take k) e = some (.apply op') ∧ ccStepB op' gc = some gc' ∧
      ccStepB (ccm.transition, ccm.changes) rs.cfg = some cs' ∧ CCGood rs.cfg ∧
      ((rs.bpend && b') = false → gc' = cs') ∧
      ((rs.bpend && b') = true → k + 1 < γ.reBoot.length) ∧
      (rs.bpend = true → rs.capplied = k) := by
  have hdy : rs.mode.isDyn = true := by rw [hm]; rfl
  rcases Hpre with ⟨hb, h1', h2', h3', h4', h5', ⟨op', hd', hs'⟩, h6'⟩ |
      ⟨hb, hk, hgd, htr, h2', h3', h4', op', G', hd', hf', hG'⟩
  · have he : gc = rs.cfg := Hcftie.gc_eq hb hdy
    have hgd : CCGood gc := cfgFold_good h1 Hcfg
    rw [he] at hgd
    refine ⟨cs', h1', h2', h3', h4', by rw [he]; exact h5', op', hd', by rw [he]; exact hs', h6',
      hgd, fun _ => rfl, fun h => (by rw [hb] at h; cases h), fun h => (by rw [hb] at h; cases h)⟩
  · have hfk : cfgFold (effDec dec ds) c0 (D.take k) = some gc := by
      obtain ⟨t, ht⟩ := Hdp
      rw [hk, ← ht, List.take_append_of_le_length (Nat.le_of_lt h2')] at Hcfg
      exact Hcfg
    have hsn : D.take (k + 1) = D.take k ++ [e] := by rw [List.take_add_one, h3']; rfl
    rw [hsn, cfgFold_snoc, hfk, Option.bind_some] at hf'
    unfold entStep at hf'
    rw [ite_eq_left h4', hd', Option.bind_some] at hf'
    refine ⟨G', by omega, h2', h3', h4', ?_, op', hd', hf', htr, hgd, fun h => ?_,
      fun h => hG'.1 (by rw [hb] at h; simpa using h), fun _ => hk⟩
    · unfold CfgKeep
      rw [hk, List.drop_eq_nil_of_le (by simp; omega)]
      rfl
    · rw [hb] at h
      simp only [Bool.true_and] at h
      exact hG'.2 h

/-- (session bp6) `wp_applyConf_dyn`'s record outside boot-pending. -/
theorem RNState.with_bpend_false (rs : RNState) {c : CCState} {k : Nat} {b : Bool}
    (h : rs.bpend = false) :
    ({ rs with cfg := c, capplied := k, bpend := rs.bpend && b } : RNState) =
      { rs with cfg := c, capplied := k } := by
  cases rs; cases h; rfl

/-- `r.applyConfChange(cc)` at a dynamic node (2026-10-14, stage B7 part 2): the configuration
takes the next conf entry's change (`StepR.applyConf`), then `switchToConfig`'s effect
(`applyCCOkC_stepR`, a removed leader's step-down included); the node's ghost state follows
(`ownRaftGhostR_stepR`), and `ownRawNode` is re-sealed at the new configuration and
configuration index. The node is no candidate (a candidate has no conf entry to apply: `RInv`'s
`cand`), no pre-candidate (pre-vote off), and a removed leader steps down (`sdrOk`). -/
theorem wp_applyConf_dyn
    (wp_raft_applyConfChange : raft.applyConfChange.specU (GF := GF) (hG := hG))
    (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (dec : CCDec) (c0 : CCState)
    (h0 : CfgOk c0) (h1 : CCGood c0) (hm : rs.mode = .dyn dec c0 h0 h1) (k : Nat) (b' : Bool)
    (e : EntryM) (cs' : CCState)
    (cc : Loc) (ccm : ConfChangeV2M) (dq : DFrac)
    -- (2026-10-28, stage U3d) of a committed log `D` within the commit index: the committed log
    -- handed out (while a snapshot `Ready` is lent, the loan's)
    (D : List EntryM)
    (ds : DecMap)
    -- (session bp6) the regular arm: outside boot-pending, the change the decision's at the tracker;
    -- or the boot arm: boot-pending at `k` itself, the tracker stepped by the change handed in, the
    -- ghost configuration by the decision at `k` (the decided fold of the next prefix, which is the
    -- tracker's result unless the node stays boot-pending)
    (Hpre : (rs.bpend = false ∧
        DynCCPreOp (effDec dec ds) D rs.capplied rs.cfg (ccm.transition, ccm.changes) k e cs') ∨
      (rs.bpend = true ∧ rs.capplied = k ∧ CCGood rs.cfg ∧
        ccStepB (ccm.transition, ccm.changes) rs.cfg = some cs' ∧ k < D.length ∧ D[k]? = some e ∧
        IsConfEnt e ∧ ∃ (op' : CCOp) (G' : CCState),
          effDec dec ds (D.take k) e = some (.apply op') ∧
          cfgFold (effDec dec ds) c0 (D.take (k + 1)) = some G' ∧
          ((b' = true → k + 1 < γ.reBoot.length) ∧ (b' = false → G' = cs'))))
    (s : NState) (cf : CfgM) (fp : List EntryM) (rnv : RawNode) (sv : SoftState) {gc : CCState}
    (hprev : HardStateM) (steps : List Loc)
    (Hwf : NStateWf s) (Hin : rs.mode = .static → id ∈ γ.reCfg) (Hasync : rnv.asyncStorageWrites' = false)
    (Hdlen : rs.delivered.length = (uint.Z s.logst.applying).toNat)
    (Hunp : rs.unpersisted = s.logst.unpersisted)
    (Hsnap : rs.psnap = false ∧ rs.slent = none → s.logst.snap = none)
    (Hstok : StepsOk s rs.steps)
    (Htrm : rs.term = s.term) (Hstor : rs.storage = s.logst.storage ∧ rs.sn = s.logst.sn)
    (Hpvoff : RNPv rs fp s) (Hrs_out : rs.outlb = s.gh.outlb)
    (Hrs_unst : rs.unst = s.gh.unst) (Hrs_clb : uint.Z rs.clb ≤ uint.Z s.logst.committed)
    (Hrnfl : RNFl rs s) (Hloan : LoanOk rs s) (Hsdt : SdtTie rs s)
    (Hrole : rs.role = sv.RaftState') (Hphs : PhsOk rs s)
    (HDc : (D.length : Int) ≤ uint.Z s.logst.committed)
    -- (2026-11-02, stage II (u)) `D` within the committed log handed out (`CapOk`)
    (HDl : ∀ l, rs.slent = some l → D.length ≤ l.dlv.length)
    (HDn : rs.slent = none → D.length ≤ rs.delivered.length)
    -- (2026-11-09, Q8 stage 0) the trace mode the cluster's, and the cluster untraced
    (Hgtr : s.gh.tr = γ.reTrace) (HtrG : γ.reTrace = none)
    -- (2026-11-09, Q8 stage 1 slice 5) no message recorded as just queued (`NGhost.lq`)
    (Hglq : s.gh.lq = [] := by tr_keep)
    -- (2026-12-04, raft boot-pending route (A)) `ownRawNode`'s configuration tie
    (Hcftie : RNTie γ rs gc cf s)
    -- (2026-12-13, W02 `hBF` stage 3) the new configuration's peers recorded (`ApplyCCPe`)
    (Hpe : ApplyCCPe cf cs' id s) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
        rawNodeOwn rn rnv ∗ ownRaftPhysCV cf cf.voters rnv.raft' id s ∗
        ownStepGhost γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩) cf id s ∗
        sdrOk rnv.raft' rs.mode ∗ rnv.prevSoftSt' ↦□ sv ∗ prevHS γ rnv.prevHardSt' hprev rs.phs ∗
        rnv.stepsOnAdvance' ↦* steps ∗
        ownSliceCap Loc rnv.stepsOnAdvance' (DFrac.own 1) ∗
        lentPend rs.slent (pendList γ id rs.bw steps rs.steps) ∗
        isCommitted γ rs.delivered ∗ ackInv γ rs s ∗
        loanCom γ rs.slent ∗ snapLocOk γ id s.logst.snap ∗ restoredSnapHistory γ id s.logst.ksn ∗
        restoreLedger γ id rs.sn s ∗ ownConfChangeV2 cc dq ccm ∗ £ 1 ∗
        isCommitted γ D ∗ durTie γ id rs s ∗ cview γ id CrashNames.d (1 : Qp).half rs.dur }}
      (App (Val (rnv.raft' @!! go.GoType.PointerType raft.ty @!! go!"applyConfChange")) (Val #cc))
    {{ (cs : Loc) (xs os ls lns : List w64), RET #cs;
        ownRawNode γ rn id
          { rs with cfg := cs', capplied := k + 1, bpend := rs.bpend && b' } ∗
        ownConfChangeV2 cc dq ccm ∗
        csPts cs (DFrac.own 1) (ConfStateM.mk xs ls os lns cs'.cfg.autoLeave) true ∗
        ⌜xs ≡ₚ elements cs'.cfg.incoming ∧ os ≡ₚ elements cs'.cfg.outgoing ∧
          ls ≡ₚ elements cs'.cfg.learners ∧ lns ≡ₚ elements cs'.cfg.learnersNext⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hrn, Hphys, Hghost, #Hsdrf, #Hsoft, #Hhard, Hsteps, Hcap, Hpend, #Hdeliv,
    #Hstrecs, #Hloanc, #Hsloc, #Hhist, Hledger, Hch, Hlc, #HDd, #Hdur, Hdd⟩ HΦ
  let g : RGh := ⟨rs.capplied, gc, fp, ds⟩
  ihave Hghost : ownStepGhost γ (.dyn dec c0 h0 g) cf id s $$ [Hghost]
  · rw [show (GMode.dyn dec c0 h0 g) = rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩ by rw [hm]; rfl]
    iexact Hghost
  icases ownRaftPhysC_logwf cf rnv.raft' id s $$ Hphys with ⟨%Hlw, Hphys⟩
  icases ownStepGhost_deliv γ dec c0 h0 g cf id s D HDc $$ HDd Hghost
    with ⟨%Hdp, Hghost⟩
  icases ownStepGhost_ns_last γ _ cf id s $$ Hghost with ⟨%Hli2, Hghost⟩
  icases ownStepGhost_lastTerm γ _ cf id s $$ Hghost with ⟨%Hlt0, Hghost⟩
  icases ownRaftPhysC_lastTerm cf rnv.raft' id s Hlt0 $$ Hphys with ⟨%Hlt, Hphys⟩
  ihave %Hltz := ownStepGhost_leader_tnz γ _ cf id s $$ Hghost
  icases (ownStepGhost_dyn γ dec c0 h0 g cf id s).1 $$ Hghost with ⟨%HDc, #HM, Hgr, #Hcl⟩
  obtain ⟨HD, Hnl⟩ := HDc
  iunfold ownRaftGhostR at Hgr
  icases Hgr with ⟨Hg, %HI, #Hfr⟩
  icases (entails_wand (persistent_entails_left (wand_entails
    (ownRaftGhost_logRecs (GF := GF) γ id (rOf s g).p true)))) $$ Hg with ⟨Hg, %-, #Hlr⟩
  icases ownRaftPhysC_preFacts cf rnv.raft' id s (Hpvoff.guard rs.capplied gc (ds := ds)) $$ Hphys with ⟨%Hpf, Hphys⟩
  -- (session bp6) the two arms: the ghost configuration `gc` steps by the decision at `k` to `gc'`,
  -- the tracker by the change handed in to `cs'`
  have hdy : rs.mode.isDyn = true := by rw [hm]; rfl
  obtain ⟨gc', Hk1, Hk2, Hke, Hconf, Hnoc, op', Hdec, Hstep', Hstep, Hgood, Hbp1, Hbp3, Hbp2⟩ :
      ∃ gc', rs.capplied ≤ k ∧ k < D.length ∧ D[k]? = some e ∧ IsConfEnt e ∧
        CfgKeep (effDec dec ds) D rs.capplied k gc ∧ ∃ op' : CCOp,
        effDec dec ds (D.take k) e = some (.apply op') ∧ ccStepB op' gc = some gc' ∧
        ccStepB (ccm.transition, ccm.changes) rs.cfg = some cs' ∧ CCGood rs.cfg ∧
        ((rs.bpend && b') = false → gc' = cs') ∧
        ((rs.bpend && b') = true → k + 1 < γ.reBoot.length) ∧
        (rs.bpend = true → rs.capplied = k) :=
    applyConf_arms γ rs dec c0 h1 hm k b' e cs' ccm D ds gc (rOf s g) Hcftie HI.cfg (by exact Hdp) Hpre
  -- the entry, in the node's full log
  have Hfull_k : (rOf s g).full[k]? = some e := by
    obtain ⟨t, ht⟩ := Hdp
    rw [← ht, List.getElem?_append_left Hk2]; exact Hke
  have Htake : (rOf s g).full.take k = D.take k := by
    obtain ⟨t, ht⟩ := Hdp
    rw [← ht, List.take_append_of_le_length (Nat.le_of_lt Hk2)]
  have Hkc : k < uint.nat s.logst.committed := by
    have := uint_nat_eq s.logst.committed; omega
  have Hnoc' : CfgKeep (effDec dec ds) (rOf s g).full g.cidx k (rOf s g).cfg :=
    Hnoc.prefix Hdp (Nat.le_of_lt Hk2)
  -- the configuration the code sees is the model's
  have Hcfg : cfgStateC cf = rs.cfg := by rw [← Hcftie.cfg hdy]; exact cfgStateC_of_good Hgood
  obtain ⟨Happ, Hsz⟩ := ccStepB_some Hstep
  -- no candidate: a candidate has no conf entry past `applied` (`RInv.cand`)
  have Hnc : s.role ≠ .candidate := by
    intro hc
    have hc' : (rOf s g).p.role = .candidate := by simp [rOf, toPState, hc, proleRole]
    obtain ⟨-, Hn, -⟩ := HI.cand hc'
    have Hac := HI.applied_cidx
    exact Hn k e (Nat.le_trans Hac Hk1) Hkc Hfull_k Hconf
  -- (2026-10-25, T-M M2b) no pre-candidate either: its campaign guard has no conf entry past
  -- `applied` (`PreGuardF`; until then pre-vote was off in the dynamic mode)
  have Hnpc : s.role ≠ .preCandidate := by
    intro hp
    have Hg : PreGuardF fp s := by have := Hpf.1; rw [hm] at this; exact this
    obtain ⟨-, Hn, -⟩ := Hg HI.full.1 hp
    have Hac := HI.applied_cidx
    exact Hn k e (Nat.le_trans Hac Hk1) Hkc Hfull_k Hconf
  imod rdCred_zero_upd (GF := GF) γ with Hcr0
  iapply (wp_ncfupd_post (App _ _) _ rfl)
  wp_apply +noauto wp_raft_applyConfChange cf rnv.raft' id s cc ccm dq cs'
      (by rw [Hcfg]; exact Happ) (by have := Hsz; omega) Hltz (fun hl => by rw [Hwf.1, hl])
      (fun h => by
        rcases h with h | h
        · exact absurd h Hnc
        · exact absurd h Hnpc) Hli2 Hlt Hpe
    (by tr_none) $$ [$Hphys $Hch] as %cs %xs %os %ls %lns %s' ⟨Hphys, Hch, Hcs, %Hcs0, %Hok⟩
  unfold ncfupd
  iintro Hnc
  -- the ghost step
  let g' : RGh := ⟨k + 1, gc', fp, ds⟩
  have Hadm : AdmS (effDec dec ds) c0 (fun l => l = (rOf s g).full.take (k + 1)) ((rOf s g).full.take (k + 1))
      gc' := by
    refine ⟨?_, rfl⟩
    unfold AdmFold
    have H0 := Hnoc'.fold Hk1 HI.cfg
    rw [show (rOf s g).full.take (k + 1) = (rOf s g).full.take k ++ [e] by
      rw [List.take_add_one, Hfull_k]; rfl, cfgFold_snoc, H0, Option.bind_some]
    unfold entStep
    rw [ite_eq_left Hconf, Htake, Hdec, Option.bind_some]
    exact Hstep'
  have HR1 : StepR (AdmS (effDec dec ds) c0 (fun l => l = (rOf s g).full.take (k + 1))) (effDec dec ds) id 0 (rOf s g) []
      (rOf s g') :=
    StepR.applyConf (rOf s g) k e op' gc' Hk1 Hkc Hfull_k Hconf
      Hnoc' (by rw [Htake]; exact Hdec) Hstep' Hadm
  have HR2 := applyCCOkC_stepR (B := 0) (Adm := AdmS (effDec dec ds) c0 (fun l => l = (rOf s g).full.take (k + 1)))
    (dec := effDec dec ds) cs'.cfg id s s' g' Hok (fun hl => by
      show gc'.cfg = cs'.cfg
      cases hb : rs.bpend
      · rw [Hbp1 (by rw [hb])]
      · have := ((Hcftie hdy).2.2 hb).2.2.2.2.1; rw [hl] at this; cases this)
  have HR := StepR.trans _ _ _ _ _ HR1 HR2
  ihave #Hrecs : □ ∀ (fp' : List EntryM), ⌜fp' = (rOf s g).full.take (k + 1)⌝ -∗
      logRecs (GF := GF) γ base0 fp' $$ []
  · ihave #Hfl := logRecs_full γ (rOf s g).p.base (rOf s g).fp (rOf s g).p.log HI.full $$ Hfr Hlr
    imodintro
    iintro %fp' %Hfp'
    subst Hfp'
    rw [show (rOf s g).full = (rOf s g).fp ++ (rOf s g).p.log from rfl]
    iapply logRecs_take γ _ (k + 1) $$ Hfl
  ihave Hgr : ownRaftGhostR γ (effDec dec ds) c0 id (rOf s g) $$ [Hg]
  · iunfold ownRaftGhostR
    iframe Hg Hfr
    ipureintro; exact HI
  imod (preceipt_zero_bound (GF := GF) γ.reBoot.length) with #Hrc0
  imod ownRaftGhostR_stepR γ dec ds c0 h0 HD _ id 0 (by decide) _ _ _ HR $$ Hnc Hrc0 HM Hrecs [] [Hcr0] []
    Hlc Hgr with ⟨Hnc, Hgr⟩
  · rw [List.nil_append]
    iapply (BigSepL.bigSepL_nil (Φ := fun _ m => recvMsg (GF := GF) γ m)).2
    iempintro
  · rw [List.nil_append, show rdCount ([] : List Msg) = 0 from rfl]; iexact Hcr0
  · rw [List.nil_append]; iapply msgsTks_nil
  iframe Hnc
  ihave Hghost : ownStepGhost γ (.dyn dec c0 h0 g') cs'.cfg id s' $$ [Hgr]
  · iapply (ownStepGhost_dyn γ dec c0 h0 g' cs'.cfg id s').2
    iframe Hgr HM
    isplitr
    · ipureintro; exact ⟨HD, Hnl.step Hok.gh (OutTrStep.of_none (Hgtr.trans HtrG))⟩
    -- (raft-final phase 2) the certificate link and the transfer records over the kept ghost
    -- fields, the leader witness across the step (`leadW_applyCC`)
    icases Hcl with ⟨#Hcl1, #Hlw, #Hxw⟩
    isplitr
    · rw [Hok.gh]; iexact Hcl1
    isplitr
    · iapply leadW_applyCC γ Hok $$ Hlw
    · iunfold xfW at Hxw
      iunfold xfW
      unfold xtW akW peW
      rw [Hok.gh]; iexact Hxw
  ihave Hghost : ownStepGhost γ (({ rs with cfg := cs', capplied := k + 1, bpend := rs.bpend && b' } : RNState).mode.toG
      ⟨({ rs with cfg := cs', capplied := k + 1, bpend := rs.bpend && b' } : RNState).capplied,
       gc', fp, ds⟩) cs'.cfg id s' $$ [Hghost]
  · rw [show (({ rs with cfg := cs', capplied := k + 1, bpend := rs.bpend && b' } : RNState).mode.toG
        ⟨({ rs with cfg := cs', capplied := k + 1, bpend := rs.bpend && b' } : RNState).capplied,
         gc', fp, ds⟩) = GMode.dyn dec c0 h0 g' by
      simp only; rw [hm]; rfl]
    iexact Hghost
  obtain ⟨Hwf', Ht', Hpv', Hgh', Hls', Hc', Hrl', Hfol'⟩ := applyCCOkC_frame Hok Hwf
  -- (2026-11-02, stage II (u)) the configuration index up to the entry applied, within `D`
  have Hcap' : CapOk { rs with cfg := cs', capplied := k + 1, bpend := rs.bpend && b' } s' := by
    have H3 := Hloan.2.2.2.2.2
    refine ⟨?_, fun l hl => ?_, fun hl p hp => ?_⟩
    · show ((k + 1 : Nat) : Int) ≤ _; omega
    · show k + 1 ≤ l.dlv.length; have := HDl l hl; omega
    · rw [Hls'] at hp
      have h3 := H3 hl p hp
      have := HDn hl
      exact ⟨by show ((k + 1 : Nat) : Int) ≤ _; omega, h3.2⟩
  have HL := Hloan.keep (rs' := rs) Hgh' (by rw [Hls']) (by rw [Hls']) (by rw [Hls']) (by rw [Hls'])
    (by rw [Hls']) Hc'
  ihave #Hstr' := ackInv_keep (rs' := rs) γ rfl Hstok (by rw [Ht']; exact Int.le_refl _)
    (by rw [Hls']) (by rw [Hls']) (by rw [Hls']) (by rw [Hls']; exact Int.le_refl _) $$ Hstrecs
  ihave #Hhist' : restoredSnapHistory γ id s'.logst.ksn $$ []
  · rw [Hls']; iexact Hhist
  ihave Hledger' := restoreLedger_keep γ id rs.sn (s := s) (s' := s')
    (by rw [Ht']; exact Int.le_refl _) (by rw [Hls']) Hc' HR2.snapQueue $$ Hledger
  ihave #Hsloc' := snapLocOk_keep γ id (o := s.logst.snap) (o' := s'.logst.snap) (.inl (by rw [Hls']))
    $$ Hsloc
  -- (session bp6) a node still boot-pending stays one: a follower stays one (`applyCCOkC_frame`)
  have Hh : ∀ _ : ({ rs with cfg := cs', capplied := k + 1, bpend := rs.bpend && b' } : RNState).mode.isDyn = true,
      ({ rs with cfg := cs', capplied := k + 1, bpend := rs.bpend && b' } : RNState).bpend = true →
      s'.role = .follower ∧ ({ rs with cfg := cs', capplied := k + 1, bpend := rs.bpend && b' } : RNState).capplied < γ.reBoot.length ∧
        γ.reBoot.length ≤ uint.nat s'.logst.committed ∧ ∀ e ∈ γ.reBoot, IsConfEnt e := by
    intro _ hb'
    have hlt := Hbp3 hb'
    simp only [Bool.and_eq_true] at hb'
    obtain ⟨-, -, h3, h4, hf, -⟩ := (Hcftie hdy).2.2 hb'.1
    refine ⟨Hfol' hf, hlt, ?_, h4⟩
    have := uint_nat_eq s.logst.committed; have := uint_nat_eq s'.logst.committed; omega
  icases ownRawNode_bootPendR γ { rs with cfg := cs', capplied := k + 1, bpend := rs.bpend && b' } gc' fp ds cs'.cfg rnv.raft' id s' Hh $$ Hphys Hghost
    with ⟨%Hbp', Hphys, Hghost⟩
  imodintro
  iapply HΦ $$ %cs %xs %os %ls %lns
  iframe Hch Hcs
  isplitl
  · iapply ownRawNode_intro γ rn id
      { rs with cfg := cs', capplied := k + 1, bpend := rs.bpend && b' } s' cs'.cfg fp rnv sv
      hprev steps (Hcftie := fun hd => ⟨rfl, fun hb => Hbp1 hb, fun hb => Hbp' hd hb⟩) Hwf' (fun h => by simp only at h; rw [hm] at h; cases h) Hasync
      (by rw [Hls']; exact Hdlen) (by rw [Hls']; exact Hunp) (by rw [Hls']; exact Hsnap)
      (Hgtr := by rw [Hgh']; exact Hgtr) (Hglq := by rw [Hgh']; exact Hglq)
      (stepsOk_mono s s' _ Ht' ⟨by rw [Hls'], by rw [Hls']⟩ Hc' (by rw [Hls']) (tc_le_of_gh Hgh') Hstok)
      (by rw [Ht']; exact Htrm) (by rw [Hls']; exact Hstor)
      ⟨fun _ _ hp => absurd (Hrl' hp) Hnpc, by rw [Hgh']; exact Hpvoff.2.1,
        by rw [Hgh', Ht']; exact Hpvoff.2.2.1, fun h => by rw [Hgh', Ht']; exact Hpvoff.2.2.2.1 (Hrl' h),
        fun h => Hfol' (Hpvoff.2.2.2.2 (by rw [Hls'] at h; exact h))⟩
      (by rw [Hgh']; exact Hrs_out) (by rw [Hgh']; exact Hrs_unst) (Int.le_trans Hrs_clb Hc')
      (by unfold RNFl; rw [Hls']; exact Hrnfl)
      ⟨HL.1, HL.2.1, HL.2.2.1, Hcap'⟩
      (by unfold SdtTie; rw [Hls']; exact Hsdt) Hrole
      (Hphs.keep rfl rfl rfl (HsLe.of_step (applyCCOkC_voteLe Hok) Hc') (by rw [Hls'])
        (.inl (by rw [Hls']; exact Int.le_refl _))) $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hcap Hpend Hdeliv Hstr' Hloanc Hsloc' Hhist' Hledger' [Hdur] Hdd
    · iapply durTie_congr γ (rs := rs) (s := s) (by rfl) (by rfl) (by rw [Hls']) (by rw [Hls'])
        (by rw [Hls']) (HsLe.of_step (applyCCOkC_voteLe Hok) Hc').1 (by rw [Hls']; exact Int.le_refl _) (LogG.of_eq (by rw [Hls']) (by rw [Hls'])) $$ Hdur
  ipureintro; exact Hcs0

/-! ### The static mode -/

/-- (D19p, 2026-10-18) A shrinking change keeps the tracker within the tracked bound: the new
progress map tracks the voters and some of the old learners. -/
theorem trackedOk_shrink {γ : RaftNames} {id : w64} {s s' : NState} {lrn' : GSet w64}
    (H : TrackedOk γ (CfgM.simple γ.reCfg (domSet s.progress \ γ.reCfg)) id)
    (Hlp : ∀ k, k ∈ lrn' → k ∈ domSet s.progress) (Hd : lrn' = domSet s'.progress \ γ.reCfg) :
    TrackedOk γ (CfgM.simple γ.reCfg (domSet s'.progress \ γ.reCfg)) id := by
  refine TrackedOk.simple_mono (fun k hk => ?_) H
  rw [← Hd] at hk
  by_cases hc : k ∈ γ.reCfg
  · exact Or.inl hc
  · exact Or.inr ((GMap.elem_of_difference _ _ _).2 ⟨Hlp k hk, hc⟩)

/-- After `applyConfChange`: the ghost step its result is (`applyCCOkC_step`,
`ownRaftGhost_step_0`), and `ownRawNode` re-sealed at the same client-facing state. -/
theorem rawNode_applyCC_reseal (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState)
    (s s' : NState) (ps : PState) (rnv : RawNode) (sv : SoftState) (hprev : HardStateM)
    (steps : List Loc) (Hm : rs.mode = .static)
    (Hrel : NStateRel s ps) (Hin : id ∈ γ.reCfg) (Hasync : rnv.asyncStorageWrites' = false)
    (Hdlen : rs.delivered.length = (uint.Z s.logst.applying).toNat)
    (Hunp : rs.unpersisted = s.logst.unpersisted)
    (Hsnap : rs.psnap = false ∧ rs.slent = none → s.logst.snap = none)
    (Hstok : StepsOk s rs.steps) (Htrm : rs.term = s.term) (Hstor : rs.storage = s.logst.storage ∧ rs.sn = s.logst.sn)
    {fp : List EntryM} (Hpvoff : RNPv rs fp s) (Hrs_out : rs.outlb = s.gh.outlb)
    (Hrs_unst : rs.unst = s.gh.unst) (Hrs_clb : uint.Z rs.clb ≤ uint.Z s.logst.committed)
    (Hrnfl : RNFl rs s) (Hloan : LoanOk rs s) (Hsdt : SdtTie rs s)
    (Hrole : rs.role = sv.RaftState') (Hphs : PhsOk rs s)
    (Hok : ApplyCCOkC (CfgM.simple γ.reCfg (domSet s'.progress \ γ.reCfg)) id s s')
    -- (D19p, 2026-10-18) the new tracker within the tracked bound
    (Htrk' : TrackedOk γ (CfgM.simple γ.reCfg (domSet s'.progress \ γ.reCfg)) id)
    (Hnl : NsLink γ s)
    -- (2026-11-09, Q8 stage 0) the trace mode the cluster's; (Q8 stage 1 slice 10) the cluster
    -- untraced (`NsLink`'s outbox numbers kept vacuously)
    (Hgtr : s.gh.tr = γ.reTrace) (HtrG : γ.reTrace = none)
    -- (2026-11-09, Q8 stage 1 slice 5) no message recorded as just queued (`NGhost.lq`)
    (Hglq : s.gh.lq = [] := by tr_keep) :
    ⊢ rawNodeOwn rn rnv -∗ ownRaftPhys γ.reCfg rnv.raft' id s' -∗ ownRaftGhost (GF := GF) γ id ps -∗
      sdrOk rnv.raft' rs.mode -∗
      rnv.prevSoftSt' ↦□ sv -∗ prevHS γ rnv.prevHardSt' hprev rs.phs -∗ rnv.stepsOnAdvance' ↦* steps -∗
      ownSliceCap Loc rnv.stepsOnAdvance' (DFrac.own 1) -∗
      lentPend rs.slent (pendList γ id rs.bw steps rs.steps) -∗
      isCommitted γ rs.delivered -∗
      ackInv γ rs s -∗
      loanCom γ rs.slent -∗
      -- (D22 S-b′3) the storage's certificate link
      certLink γ s.gh.sn -∗
      -- (2026-10-26, D22 J2) the pending snapshot's receiver-local fact
      snapLocOk γ id s.logst.snap -∗
      restoredSnapHistory γ id s.logst.ksn -∗
      restoreLedger γ id rs.sn s -∗
      -- (raft-final phase 2) the leader witness and the transfer records' witnesses
      leadW γ id (toPState s) -∗ xfW γ s -∗
      -- (2026-11-01, durability stage I fix G2) the durable state's tie
      durTie γ id rs s -∗ cview γ id CrashNames.d (1 : Qp).half rs.dur -∗ notCrashed -∗ £ 1 ={⊤}=∗
      notCrashed ∗ ownRawNode γ rn id rs := by
  obtain ⟨Hst, Hro, Hsf, Htk, Htm, Hpv, Hgh, Hls, Hc⟩ :=
    (applyCCOkC_step (B := 0) _ _ _ _ Hok).resolve_right
      (fun ⟨_, Hv, _⟩ => Hv (by rw [CfgM.voters_simple]; exact Hin))
  have Hprev : s'.logst.prev = s.logst.prev := by rw [Hls]
  have Hstored : s'.logst.stored = s.logst.stored := by rw [Hls]
  have Happ : s'.logst.applying = s.logst.applying := by rw [Hls]
  have Hunp' : s'.logst.unpersisted = s.logst.unpersisted := by rw [Hls]
  have Hsnap' : s'.logst.snap = s.logst.snap := by rw [Hls]
  have Hstor' : s'.logst.storage = s.logst.storage := by rw [Hls]
  have Hwf' : NStateWf s' := by
    obtain ⟨-, H1, H2⟩ := Hrel
    exact ⟨by rw [Hsf, Hro]; exact H1, by rw [Htk]; exact H2⟩
  iintro Hrn Hphys Hghost #Hsdrf #Hsoft #Hhard Hsteps Hcap Hpend #Hdeliv #Hstrecs #Hloanc #Hcl #Hsloc #Hhist Hledger #Hlw #Hxw #Hdur Hdd Hnc Hlc
  ihave #Hhist' : restoredSnapHistory γ id s'.logst.ksn $$ []
  · rw [Hls]; iexact Hhist
  ihave Hledger' := restoreLedger_keep γ id rs.sn (s := s) (s' := s')
    (by rw [Htm]; exact Int.le_refl _) (by rw [Hls]) Hc Hst.snapQueue $$ Hledger
  ihave #Hsloc' := snapLocOk_keep γ id (.inl Hsnap') $$ Hsloc
  -- (raft-final phase 2) the witnesses across the change (`leadW_applyCC`; `xw` kept)
  ihave #Hlw' := leadW_applyCC γ Hok $$ Hlw
  ihave #Hxw' : xfW (GF := GF) γ s' $$ []
  · iunfold xfW at Hxw; iunfold xfW; unfold xtW akW peW; rw [Hgh]; iexact Hxw
  ihave #Hcl' : certLink (GF := GF) γ s'.gh.sn $$ []
  · rw [Hgh]; iexact Hcl
  rw [← Hrel.1] at *
  imod (preceipt_zero_bound (GF := GF) γ.reBoot.length) with #Hrc0
  ihave %Hst0 := ownRaftGhost_static γ id _ $$ Hghost
  imod ownRaftGhost_step_0 γ _ (CfgStatic.simple γ _ Hst0) id Htrk' 0 (by decide) _ _ Hst
    $$ Hnc Hrc0 Hlc Hghost with ⟨Hnc, Hghost⟩
  imodintro
  iframe Hnc
  ihave #Hstr' := ackInv_keep (rs' := rs) γ rfl Hstok (by rw [Htm]; exact Int.le_refl _)
    Hprev Hsnap' Hstored (by rw [Hls]; exact Int.le_refl _) $$ Hstrecs
  iapply ownRawNode_intro_static γ rn id rs s' (toPState s') rnv sv hprev steps Hm ⟨rfl, Hwf'⟩ Hin Hasync
    (by rw [Happ]; exact Hdlen) (by rw [Hunp']; exact Hunp) (by rw [Hsnap']; exact Hsnap)
    (stepsOk_mono_le s s' _ (by rw [Htm]; exact Int.le_refl _) ⟨Hprev, Hstored⟩ Hc Happ (tc_le_of_gh Hgh) Hstok)
    (by rw [Htm]; exact Htrm) (by rw [Hls]; exact Hstor) (Hpvoff.keepS rfl rfl Hpv Hgh Htm Hro Hsnap' Hm)
    (by rw [Hgh]; exact Hrs_out) (by rw [Hgh]; exact Hrs_unst) (Int.le_trans Hrs_clb Hc)
    (by unfold RNFl; rw [Hls]; exact Hrnfl)
    (Hloan.keep Hgh (by rw [Hls]) (by rw [Hls]) (by rw [Hls]) (by rw [Hls]) (by rw [Hls]) Hc)
    (by unfold SdtTie; rw [Hls]; exact Hsdt) Hrole
    (Hphs.keep rfl rfl rfl (HsLe.of_step (applyCCOkC_voteLe Hok) Hc) Hsnap'
      (.inl (by rw [Hls]; exact Int.le_refl _)))
    Htrk' (Hnl.step Hgh (OutTrStep.of_none (Hgtr.trans HtrG))) (by rw [Hgh]; exact Hgtr)
    (by rw [Hgh]; exact Hglq)
    $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hcap Hpend Hdeliv Hstr' Hloanc Hcl' Hsloc' Hhist' Hledger' Hlw' Hxw' [Hdur] Hdd
  iapply durTie_congr γ (rs := rs) (s := s) (by rfl) (by rfl) (by rw [Hls]) (by rw [Hls])
    (by rw [Hls]) (HsLe.of_step (applyCCOkC_voteLe Hok) Hc).1 (by rw [Hls]; exact Int.le_refl _) (LogG.of_eq (by rw [Hls]) (by rw [Hls])) $$ Hdur

/-- `r.applyConfChange(cc)` on the node's raft struct, for a change that leaves the
configuration unchanged (`node.run`'s `confc` arm); the ghost step inside. -/
theorem wp_rn_raft_applyConfChange
    (wp_raft_applyConfChange : raft.applyConfChange.specU (GF := GF) (hG := hG))
    (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (r : Loc) (cc : Loc) (ccm : ConfChangeV2M)
    (Hst : γ.reDyn = none)
    (Hn : CCShrink γ.reCfg ccm.transition ccm.changes)
    (HtrG : γ.reTrace = none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
        ownRawNode γ rn id rs ∗ rn.[RawNode, go!"raft"] ↦□ r ∗ ownConfChangeV2 cc DFrac.discard ccm ∗
        £ 1 }}
      (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"applyConfChange")) (Val #cc))
    {{ (cs : Loc) (xs ls : List w64), RET #cs;
        ownRawNode γ rn id rs ∗ ownConfChangeV2 cc DFrac.discard ccm ∗
        csPts cs (DFrac.own 1) (ConfStateM.mk xs ls [] [] false) true ∗
          ⌜xs ≡ₚ elements γ.reCfg ∧ (∀ k ∈ ls, k ∉ γ.reCfg)⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hrn, #Hr, Hccs, Hlc⟩ HΦ
  icases ownRawNode_mode γ rn id rs $$ Hrn with ⟨%Hmd, Hrn⟩
  have Hm : rs.mode = .static := Hmd.2 Hst
  -- (2026-12-13, W02 `hBF` stage 3) the tracked ids and the voters recorded (`ApplyCCPe`): a static
  -- cluster has evidence for every id
  ihave Hrn := ownRawNode_peRecSet γ rn id rs (fun s => γ.reCfg ∪ domSet s.progress) (fun _ _ => rfl)
    $$ [] Hrn
  · imodintro; iintro %k -; iapply peerEvidence_static γ Hst k
  iunfold ownRawNodeWith at Hrn
  iNamed Hrn
  ihave #Hr' := rawNodeOwn_raft rn rnv $$ Hrn
  icombine Hr Hr' gives %Heq
  subst Heq
  icases ownRawNode_static_open γ rs Hm fp ds cf rnv.raft' id s $$ Hphys Hghost with
    ⟨Hphys, Hghost, %Htrk, %Hnl, #Hcl, #Hlw, #Hxw⟩
  have Hrel : NStateRel s (toPState s) := ⟨rfl, Hwf⟩
  have Hin := Hin Hm
  iapply (wp_ncfupd_post (App _ _) _ rfl)
  icases ownRaftPhys_progress_dom γ.reCfg rnv.raft' id s $$ Hphys with ⟨%Hsub, Hphys⟩
  icases ownRaftPhys_progress_size γ.reCfg rnv.raft' id s $$ Hphys with ⟨%Hsz, Hphys⟩
  obtain ⟨lrn', Hd', Hsz', Hn', Hlp⟩ := applyCC_of_shrink γ.reCfg s.progress _ _ Hn Hsub Hsz
  icases ownRaftGhost_ns_last γ id s Hnl $$ Hghost with ⟨%Hli2, Hghost⟩
  icases ownRaftGhost_lastTermN γ id s $$ Hghost with ⟨%Hlt0, Hghost⟩
  icases ownRaftPhys_lastTerm γ.reCfg rnv.raft' id s Hlt0 $$ Hphys with ⟨%Hlt, Hphys⟩
  ihave %Hltz := ownRaftGhost_leader_tnz γ id s $$ Hghost
  wp_apply +noauto (raft.applyConfChange.spec_simple wp_raft_applyConfChange) γ.reCfg rnv.raft' id
      s cc ccm DFrac.discard lrn' Hd' Hsz' Hn' Hltz (fun hl => by rw [Hwf.1, hl]) Hli2 Hlt
      (applyCCPe_simple _ (fun k hk => GMap.elem_of_union_l _ hk)
        (fun k hk => GMap.elem_of_union_r _ (Hlp k hk)) Hφ) Hin (by tr_none)
    $$ [$Hphys $Hccs] as %cs %xs %ls %s' ⟨Hphys, Hccs, Hcs, %Hcs0, %Hok, %Hdom'⟩
  unfold ncfupd
  iintro Hnc
  imod rawNode_applyCC_reseal γ rn id rs s s' _ rnv sv hprev steps Hm Hrel Hin Hasync Hdlen Hunp
    Hsnap Hstok Htrm Hstor Hpvoff Hrs_out Hrs_unst Hrs_clb Hrnfl Hloan Hsdt Hrole Hphs (Hdom' ▸ Hok)
    (trackedOk_shrink Htrk Hlp Hdom') Hnl Hgtr HtrG
    $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hloanc Hcl Hsloc Hhist Hledger Hlw Hxw Hdur Hdd Hnc Hlc with ⟨Hnc, Hrn⟩
  try wp_auto
  imodintro
  iframe Hnc
  iapply HΦ $$ %cs %xs %ls
  iframe Hrn Hccs Hcs
  ipureintro
  exact ⟨Hcs0.1, fun k hk => Hd' k ((GMap.elem_of_elements _ _).1 (Hcs0.2.mem_iff.1 hk))⟩

/-- The struct out of the node with the node's membership (`ownRawNode_borrow`'s and
`Hin`): for `_, ok := r.trk.Progress[r.id]`, which finds the node. (2026-11-11, Q8 stage 1 slice 25n)
At an untraced node (`HtrG`: the static form closes through `ownRawNode_intro_static`, untraced only). -/
theorem ownRawNode_borrow_in (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (r : Loc)
    (Hst : γ.reDyn = none) (HtrG : γ.reTrace = none) :
    ⊢ ownRawNode (GF := GF) γ rn id rs -∗ rn.[RawNode, go!"raft"] ↦□ r -∗
      ∃ s : NState, ⌜id ∈ γ.reCfg⌝ ∗ ownRaftPhys γ.reCfg r id s ∗
        (ownRaftPhys γ.reCfg r id s -∗ ownRawNode γ rn id rs) := by
  iintro H #Hr
  icases ownRawNode_mode γ rn id rs $$ H with ⟨%Hmd, H⟩
  have Hm : rs.mode = .static := Hmd.2 Hst
  iNamed H
  icases ownRawNode_static_open γ rs Hm fp ds cf rnv.raft' id s $$ Hphys Hghost with
    ⟨Hphys, Hghost, %Htrk, %Hnl, #Hcl, #Hlw, #Hxw⟩
  have Hrel : NStateRel s (toPState s) := ⟨rfl, Hwf⟩
  have Hin := Hin Hm
  ihave #Hr' := rawNodeOwn_raft rn rnv $$ Hrn
  icombine Hr Hr' gives %Heq
  subst Heq
  iexists s
  isplitr
  · ipureintro; exact Hin
  isplitl [Hphys]
  · iexact Hphys
  iintro Hphys
  iapply ownRawNode_intro_static γ rn id rs s _ rnv sv hprev steps Hm Hrel Hin Hasync Hdlen Hunp Hsnap
    Hstok Htrm Hstor Hpvoff Hrs_out Hrs_unst Hrs_clb Hrnfl Hloan Hsdt Hrole Hphs Htrk Hnl
    $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hloanc Hcl Hsloc Hhist Hledger Hlw Hxw Hdur Hdd

open Iris.ProofMode in
/-- I-R. (2026-12-13, W02 `hBF` stage 3) **The configurations around a committed conf entry are
committed** (dynamic mode): the ghost configuration `g.cfg`, kept from the applied index to the entry `k`
of a committed log `D`, and `gc'`, the one the entry's decision makes of it (`cfgCommitted`: the folds of
`D.take k` and `D.take (k + 1)`). Two distinct ones are `peerEvidence` for any id: what a dynamic
`applyConfChange`'s caller records the new configuration's ids with (`ApplyCCPe`). -/
theorem ownStepGhost_applyConf_cfgs (γ : RaftNames) (dec : CCDec) (c0 : CCState) (h0 : CfgOk c0)
    (g : RGh) (c : CfgM) (id : w64) (s : NState) (D : List EntryM) (k : Nat) (e : EntryM)
    (op' : CCOp) (gc' : CCState)
    (Hlen : (D.length : Int) ≤ uint.Z s.logst.committed)
    (Hk1 : g.cidx ≤ k) (Hk2 : k < D.length) (Hke : D[k]? = some e) (Hconf : IsConfEnt e)
    (Hnoc : CfgKeep (effDec dec g.decs) D g.cidx k g.cfg)
    (Hdec : effDec dec g.decs (D.take k) e = some (.apply op'))
    (Hstep' : ccStepB op' g.cfg = some gc') :
    ⊢ isCommitted (GF := GF) γ D -∗ ownStepGhost γ (.dyn dec c0 h0 g) c id s -∗
      (cfgCommitted γ g.cfg.cfg ∗ cfgCommitted γ gc'.cfg) ∗ ownStepGhost γ (.dyn dec c0 h0 g) c id s := by
  iintro #HDd Hghost
  icases ownStepGhost_deliv γ dec c0 h0 g c id s D Hlen $$ HDd Hghost with ⟨%Hdp, Hghost⟩
  icases (ownStepGhost_dyn γ dec c0 h0 g c id s).1 $$ Hghost with ⟨%HDc, #HM, Hgr, #Hcl⟩
  have HD := HDc.1
  iunfold ownRaftGhostR at Hgr
  icases Hgr with ⟨Hg, %HI, #Hfr⟩
  have H0 : cfgFold (effDec dec g.decs) c0 (D.take g.cidx) = some g.cfg := by
    have h := HI.cfg
    obtain ⟨t, ht⟩ := Hdp
    have e1 : (rOf s g).full.take (rOf s g).cidx = D.take g.cidx := by
      show (rOf s g).full.take g.cidx = _
      rw [← ht, List.take_append_of_le_length (by omega)]
    rw [e1] at h
    exact h
  have Hk : cfgFold (effDec dec g.decs) c0 (D.take k) = some g.cfg := Hnoc.fold Hk1 H0
  have Hk' : cfgFold (effDec dec g.decs) c0 (D.take (k + 1)) = some gc' := by
    rw [show D.take (k + 1) = D.take k ++ [e] by rw [List.take_add_one, Hke]; rfl, cfgFold_snoc, Hk,
      Option.bind_some]
    unfold entStep
    rw [ite_eq_left Hconf, Hdec, Option.bind_some]
    exact Hstep'
  isplitr
  · isplitr
    · iunfold cfgCommitted
      iright
      iexists D.take k, g.decs
      isplitr
      · iapply isCommitted_mono γ (D.take k) D (List.take_prefix _ _) $$ HDd
      isplitr
      · iexact HM
      ipureintro
      unfold CfgAt; rw [HD]; simp [DynCfg.ofFold, Hk]
    · iunfold cfgCommitted
      iright
      iexists D.take (k + 1), g.decs
      isplitr
      · iapply isCommitted_mono γ (D.take (k + 1)) D (List.take_prefix _ _) $$ HDd
      isplitr
      · iexact HM
      ipureintro
      unfold CfgAt; rw [HD]; simp [DynCfg.ofFold, Hk']
  iapply (ownStepGhost_dyn γ dec c0 h0 g c id s).2
  isplitr
  · ipureintro; exact HDc
  isplitr
  · iexact HM
  isplitl [Hg]
  · iunfold ownRaftGhostR
    iframe Hg Hfr
    ipureintro; exact HI
  iexact Hcl

open Iris.ProofMode in
/-- I-R. (2026-12-13, W02 `hBF` stage 3) **A dynamic change's two configurations committed**, read off
the node (`ownStepGhost_applyConf_cfgs`) at a node not boot-pending, under `DynCCPreOp`: the node's
configuration `rs.cfg` and the change's result `cs'`. -/
theorem ownRawNode_applyConf_cfgs (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState)
    (dec : CCDec) (c0 : CCState) (h0 : CfgOk c0) (h1 : CCGood c0) (hm : rs.mode = .dyn dec c0 h0 h1)
    (k : Nat) (e : EntryM) (cs' : CCState) (op : CCOp) (M : DecMap) (hb : rs.bpend = false)
    (D : List EntryM) (HDs : D = rsDlv rs ∨ D = rs.delivered)
    (Hpre : DynCCPreOp (effDec dec M) D rs.capplied rs.cfg op k e cs') :
    ⊢ decLb (GF := GF) γ M -∗ ownRawNode γ rn id rs -∗
      (cfgCommitted γ rs.cfg.cfg ∗ cfgCommitted γ cs'.cfg) ∗ ownRawNode γ rn id rs := by
  iintro #HM H
  iNamed H
  have hdy : rs.mode.isDyn = true := by rw [hm]; rfl
  icases ownStepGhost_absorbM γ rs.mode ⟨rs.capplied, gc, fp, ds⟩ cf id s M
    $$ [$HM $Hghost] with ⟨%Hsub, Hghost⟩
  have HsubM : M ⊆ ds ∪ M := by
    rcases Hsub with h | h
    · exact h
    · rw [hm] at h; cases h
  have Hpre' := Hpre.mono_dec (effDec_mono dec HsubM)
  icases ownRaftPhysC_logwf cf rnv.raft' id s $$ Hphys with ⟨%Hlw, Hphys⟩
  ihave #HDd0 : isCommitted γ (rsDlv rs) $$ []
  · unfold rsDlv
    cases hs : rs.slent with
    | none => iexact Hdeliv
    | some l => icases Hloanc with ⟨#H, -⟩; iexact H
  have HDc0 : ((rsDlv rs).length : Int) ≤ uint.Z s.logst.committed := by
    unfold rsDlv
    cases hs : rs.slent with
    | none => rw [Hdlen]; have := uint_Z_nonneg s.logst.applying; omega
    | some l =>
      obtain ⟨-, -, Hi, -, -, -, -, Hdl, -⟩ := Hloan.2.2.1 l hs
      simp only; rw [Hdl]; have := uint_Z_nonneg l.snap.Metadata'.Index'; omega
  ihave #HDd : isCommitted γ D $$ []
  · rcases HDs with rfl | rfl
    · iexact HDd0
    · iexact Hdeliv
  have HDc : (D.length : Int) ≤ uint.Z s.logst.committed := by
    rcases HDs with rfl | rfl
    · exact HDc0
    · rw [Hdlen]; have := uint_Z_nonneg s.logst.applying; omega
  have he : gc = rs.cfg := Hcftie.gc_eq hb hdy
  obtain ⟨Hk1, Hk2, Hke, Hconf, Hnoc, ⟨op', Hdec, Hstep'⟩, -⟩ := Hpre'
  let g : RGh := ⟨rs.capplied, gc, fp, ds ∪ M⟩
  ihave Hghost : ownStepGhost γ (.dyn dec c0 h0 g) cf id s $$ [Hghost]
  · rw [show (GMode.dyn dec c0 h0 g) = rs.mode.toG { (⟨rs.capplied, gc, fp, ds⟩ : RGh) with decs := ds ∪ M }
      by rw [hm]; rfl]
    iexact Hghost
  icases ownStepGhost_applyConf_cfgs γ dec c0 h0 g cf id s D k e op' cs' HDc Hk1 Hk2 Hke Hconf
      (by show CfgKeep _ _ _ _ gc; rw [he]; exact Hnoc) Hdec (by show ccStepB op' gc = _; rw [he]; exact Hstep')
    $$ HDd Hghost with ⟨⟨#Hc1, #Hc2⟩, Hghost⟩
  isplitr
  · isplitr
    · rw [← he]; iexact Hc1
    · iexact Hc2
  ihave Hghost : ownStepGhost γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds ∪ M⟩) cf id s $$ [Hghost]
  · iExactEq Hghost
    rw [hm]; rfl
  iapply ownRawNode_intro_tr γ rn id rs s cf fp rnv sv hprev steps Hwf Hin Hasync Hdlen Hunp Hsnap
    Hstok Htrm Hstor Hpvoff Hrs_out Hrs_unst Hrs_clb Hrnfl Hloan
    Hsdt Hrole Hphs $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist Hledger Hdur Hrntr Hdd

/-- `r.applyConfChange(cc)` on the node's raft struct in the dynamic mode (2026-10-15, stage N;
`node.run`'s `confc` arm): `wp_applyConf_dyn` on `ownRawNode`, the changes read-only. -/
theorem wp_rn_raft_applyConfChange_dyn
    (wp_raft_applyConfChange : raft.applyConfChange.specU (GF := GF) (hG := hG))
    (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (r : Loc) (cc : Loc) (ccm : ConfChangeV2M)
    (dec : CCDec) (c0 : CCState) (h0 : CfgOk c0)
    (h1 : CCGood c0) (hm : rs.mode = .dyn dec c0 h0 h1) (k : Nat) (b' : Bool) (e : EntryM)
    (cs' : CCState) (M : DecMap)
    -- (2026-10-28, stage U3d) of the committed log handed out (while a snapshot `Ready` is lent,
    -- the loan's: `rsDlv`); (2026-10-28, the decision switch) over the decisions `M`, which the
    -- node's ghost part absorbs
    -- (session bp6) or, boot-pending at `k`, the boot arm (`wp_applyConf_dyn`)
    (Hpre : (rs.bpend = false ∧ DynCCPreOp (effDec dec M) (rsDlv rs) rs.capplied rs.cfg
        (ccm.transition, ccm.changes) k e cs') ∨
      (rs.bpend = true ∧ rs.capplied = k ∧ CCGood rs.cfg ∧
        ccStepB (ccm.transition, ccm.changes) rs.cfg = some cs' ∧ k < (rsDlv rs).length ∧
        (rsDlv rs)[k]? = some e ∧ IsConfEnt e ∧ ∃ (op' : CCOp) (G' : CCState),
          effDec dec M ((rsDlv rs).take k) e = some (.apply op') ∧
          cfgFold (effDec dec M) c0 ((rsDlv rs).take (k + 1)) = some G' ∧
          ((b' = true → k + 1 < γ.reBoot.length) ∧ (b' = false → G' = cs'))))
    (HtrG : γ.reTrace = none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
        ownRawNode γ rn id rs ∗ rn.[RawNode, go!"raft"] ↦□ r ∗ ownConfChangeV2 cc DFrac.discard ccm ∗
        £ 1 ∗ decLb γ M }}
      (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"applyConfChange")) (Val #cc))
    {{ (cs : Loc) (xs os ls lns : List w64), RET #cs;
        ownRawNode γ rn id
          { rs with cfg := cs', capplied := k + 1, bpend := rs.bpend && b' } ∗
        ownConfChangeV2 cc DFrac.discard ccm ∗
        csPts cs (DFrac.own 1) (ConfStateM.mk xs ls os lns cs'.cfg.autoLeave) true ∗
        ⌜xs ≡ₚ elements cs'.cfg.incoming ∧ os ≡ₚ elements cs'.cfg.outgoing ∧
          ls ≡ₚ elements cs'.cfg.learners ∧ lns ≡ₚ elements cs'.cfg.learnersNext⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hrn, #Hr, Hccs, Hlc, #HM⟩ HΦ
  -- (2026-12-13, W02 `hBF` stage 3) when the configuration changes, its ids recorded (`ApplyCCPe`): the
  -- old and the new configurations are committed and distinct, `peerEvidence` for any id
  ihave Hrn : ownRawNodeWith (fun s => rs.bpend = false → cs'.cfg ≠ rs.cfg.cfg →
      ∀ j, j ∈ cs'.cfg.ids → (s.gh.pe !! j).isSome = true) γ rn id rs $$ [Hrn]
  · by_cases hb : rs.bpend = false
    · by_cases hne : cs'.cfg = rs.cfg.cfg
      · ihave Hrn := ownRawNode_with_true γ rn id rs $$ Hrn
        iapply ownRawNodeWith_mono _ _ (fun _ _ _ h => absurd hne h) $$ Hrn
      · have Hpb : DynCCPreOp (effDec dec M) (rsDlv rs) rs.capplied rs.cfg (ccm.transition, ccm.changes)
            k e cs' := by
          rcases Hpre with ⟨-, h⟩ | ⟨h, -⟩
          · exact h
          · rw [hb] at h; cases h
        icases ownRawNode_applyConf_cfgs γ rn id rs dec c0 h0 h1 hm k e cs' (ccm.transition, ccm.changes) M hb (rsDlv rs) (.inl rfl) Hpb $$ HM Hrn
          with ⟨⟨#Hc1, #Hc2⟩, Hrn⟩
        ihave Hrn := ownRawNode_peRecSet γ rn id rs (fun _ => cs'.cfg.ids) (fun _ _ => rfl) $$ [] Hrn
        · imodintro
          iintro %j -
          iunfold peerEvidence
          iright
          iexists rs.cfg.cfg, cs'.cfg
          iframe Hc1 Hc2
          ipureintro; exact fun h => hne h.symm
        iapply ownRawNodeWith_mono _ _ (fun _ h _ _ => h) $$ Hrn
    · ihave Hrn := ownRawNode_with_true γ rn id rs $$ Hrn
      iapply ownRawNodeWith_mono _ _ (fun _ _ h => absurd h hb) $$ Hrn
  iunfold ownRawNodeWith at Hrn
  iNamed Hrn
  have hdy0 : rs.mode.isDyn = true := by rw [hm]; rfl
  have Hpe : ApplyCCPe cf cs' id s := fun hl _ hne v hv _ =>
    Hφ (Hcftie.bpend_of_nonfol hdy0 (fun h => by rw [hl] at h; cases h)) (by rw [Hcftie.cfg hdy0]; exact hne) v hv
  -- (2026-10-28, the decision switch) the decisions join the ghost part
  icases ownStepGhost_absorbM γ rs.mode ⟨rs.capplied, gc, fp, ds⟩ cf id s M
    $$ [$HM $Hghost] with ⟨%Hsub, Hghost⟩
  have Hpre' := applyConf_arms_mono γ rs dec c0 k b' e cs' ccm (rsDlv rs) M (ds ∪ M) Hpre (by
    rcases Hsub with h | h
    · exact h
    · rw [hm] at h; cases h)
  generalize ds ∪ M = ds at Hpre' ⊢
  ihave #Hr' := rawNodeOwn_raft rn rnv $$ Hrn
  icombine Hr Hr' gives %Heq
  subst Heq
  -- the committed log handed out, committed and within the commit index
  ihave #HDd : isCommitted γ (rsDlv rs) $$ []
  · unfold rsDlv
    cases hs : rs.slent with
    | none => iexact Hdeliv
    | some l => icases Hloanc with ⟨#H, -⟩; iexact H
  icases ownRaftPhysC_logwf cf rnv.raft' id s $$ Hphys with ⟨%Hlw, Hphys⟩
  have HDc : ((rsDlv rs).length : Int) ≤ uint.Z s.logst.committed := by
    unfold rsDlv
    cases hs : rs.slent with
    | none => rw [Hdlen]; have := uint_Z_nonneg s.logst.applying; omega
    | some l =>
      obtain ⟨-, -, Hi, -, -, -, -, Hdl, -⟩ := Hloan.2.2.1 l hs
      simp only; rw [Hdl]; have := uint_Z_nonneg l.snap.Metadata'.Index'; omega
  iapply wp_applyConf_dyn wp_raft_applyConfChange γ rn id rs dec c0 h0 h1 hm k b' e cs' cc ccm
      DFrac.discard (rsDlv rs) ds Hpre' s cf fp rnv sv hprev steps Hwf Hin Hasync Hdlen Hunp Hsnap Hstok
      Htrm Hstor Hpvoff Hrs_out Hrs_unst Hrs_clb Hrnfl Hloan Hsdt Hrole Hphs HDc
      (fun l hl => by simp [rsDlv, hl])
      (fun hl => by simp [rsDlv, hl]) Hgtr HtrG (Hcftie := Hcftie) (Hpe := Hpe)
    $$ [$Hpkg $Hrn $Hphys $Hghost $Hsdrf $Hsoft $Hhard $Hsteps $Hsteps_cap $Hpend $Hdeliv
      $Hstrecs $Hloanc $Hsloc $Hhist $Hledger $Hccs $Hlc $HDd $Hdur $Hdd]
  inext
  iintro %cs %xs %os %ls %lns ⟨Hrn, Hccs, Hcs, %Hcs⟩
  iapply HΦ $$ %cs %xs %os %ls %lns
  iframe Hrn Hccs Hcs
  ipureintro; exact Hcs

end applycc

/-! ## `run`'s states -/

section states
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- `rs.asyncStorageWrites`, read from the node (`false`). -/
theorem ownRawNode_async (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) :
    ⊢ ownRawNode (GF := GF) γ rn id rs -∗
      ∃ rnv : RawNode, rawNodeOwn rn rnv ∗ ⌜rnv.asyncStorageWrites' = false⌝ ∗
        (rawNodeOwn rn rnv -∗ ownRawNode γ rn id rs) := by
  iintro H
  iNamed H
  iexists rnv
  isplitl [Hrn]
  · iexact Hrn
  isplitr
  · ipureintro; exact Hasync
  iintro Hrn
  iapply ownRawNode_intro_tr γ rn id rs s cf fp rnv sv hprev steps Hwf Hin Hasync Hdlen Hunp Hsnap
    Hstok Htrm Hstor Hpvoff Hrs_out Hrs_unst Hrs_clb Hrnfl Hloan
    Hsdt Hrole Hphs $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist Hledger Hdur Hrntr Hdd

/-- (D22 S-d4) A node with nothing queued has nothing lent (`LoanOk`: a loan's acknowledgement is
queued until `Advance`). -/
theorem ownRawNode_slent_nil (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState)
    (h : rs.steps = []) :
    ⊢ ownRawNode (GF := GF) γ rn id rs -∗ ⌜rs.slent = none⌝ ∗ ownRawNode γ rn id rs := by
  iintro H
  iNamed H
  isplitr
  · ipureintro; exact Hloan.none_of_nil h
  iapply ownRawNode_intro_tr γ rn id rs s cf fp rnv sv hprev steps Hwf Hin Hasync Hdlen Hunp Hsnap
    Hstok Htrm Hstor Hpvoff Hrs_out Hrs_unst Hrs_clb Hrnfl Hloan
    Hsdt Hrole Hphs $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist Hledger Hdur Hrntr Hdd

/-- (2026-11-01, durability stage II (n)) A node given up at the stop: its volatile protocol state
(`ownRaftGhost`, which `raft_stop` takes; `stopAns`), with (2026-11-30, T2 step 2b) its view of the
last cut state. -/
theorem ownRawNode_ghost (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) :
    ⊢ ownRawNode (GF := GF) γ rn id rs -∗ ∃ (s : PState) (md : Bool), ownRaftGhost γ id s md ∗
      ∃ D : RaftState, cview γ id CrashNames.d (1 : Qp).half D := by
  iintro H
  iNamed H
  iunfold ownStepGhost at Hghost
  icases Hghost with ⟨Hg, -⟩
  iexists _, _
  iframe Hg
  iexists rs.dur
  iexact Hdd

/-- (D22 S-d4) The pure facts of a `Ready`'s snapshot as the application gets it (`LoanOut`). -/
theorem rdSnapOut_pure (γ : RaftNames) (rs : RNState) (rd : Ready) (ce es : List EntryM)
    (L : Option SnapLoan) :
    rdSnapOut (GF := GF) γ rs rd ce es L ⊢
      ⌜(L = none → rd.Snapshot' = null) ∧ (∀ l, L = some l → LoanOut rs rd ce es l)⌝ ∗
      rdSnapOut γ rs rd ce es L := by
  cases L with
  | none =>
    simp only [rdSnapOut]
    iintro %H
    isplitr
    · ipureintro; exact ⟨(fun _ => H), (fun _ h => by cases h)⟩
    ipureintro; exact H
  | some l =>
    simp only [rdSnapOut]
    iintro ⟨Hs, #Hc, %Hns, %H⟩
    isplitr
    · ipureintro; exact ⟨(fun h => by cases h), (fun l' h => by cases h; exact H)⟩
    iframe Hs Hc
    isplitr; · ipureintro; exact Hns
    ipureintro; exact H

/-- A `Ready` `run` computed and abandoned but keeps armed (`readyc` set): what
`ownRawNodeIdle_ready` needs of it, and, by the lower bounds of `rs`, that it holds no
messages (`SliceShape`, `k ≤ rs.outlb`) and no entries (`es ≠ [] → rs.unst`) once the
node is idle; and its read states with their facts (2026-10-13, persistent: from
`readyWithoutAccept`). (2026-10-16, stage R5: its hard state `hsOpt`, its entries `entsRO`,
its read states `readStatesPts`, no snapshot `nil`.) (D22 S-d4, 2026-10-21) A snapshot only with
`unst` raised (`ownRawNodeReady_abandon_keep`), so none once the node is idle. -/
def staleOk (γ : NodeNames) (rd : Ready) (rs : RNState) : IProp GF :=
  iprop(∃ (ce es : List EntryM) (k : Nat) (hrd : HardStateM),
    readySelf γ.raft γ.id rd.SoftState' ∗
    (⌜rd.SoftState' = null⌝ ∨ ∃ v : SoftState, rd.SoftState' ↦□ v) ∗
    hsOptC rd.HardState' hrd ∗
    -- (D22 S-b) its witness, as `readyWithoutAccept` computed it
    hsWit γ.raft (phsNext rs.phs hrd) (rs.delivered ++ ce).length ∗
    entsRO rd.CommittedEntries' ce ∗ ownSliceCap Loc rd.CommittedEntries' (DFrac.own 1) ∗
    isCommitted γ.raft (rs.delivered ++ ce) ∗ entsRO rd.Entries' es ∗
    (∃ sts : List ReadStateM, readStatesPts rd.ReadStates' sts ∗
      [∗list] st ∈ sts, readStateRaw γ.raft st) ∗
    ⌜(rd.Snapshot' ≠ null → rs.unst = true) ∧
      (es ≠ [] → rs.unst = true) ∧ SliceShape rd.Messages' k ∧ k ≤ rs.outlb ∧
      (∀ e, ce.getLast? = some e → uint.Z e.Index' ≤ uint.Z rs.clb ∧
        uint.Z e.Index' = (rs.delivered.length : Int) + (ce.length : Int)) ∧
      -- (2026-11-01, durability stage II (m)) the hard state after it is the node's lower bound,
      -- above `prevHardSt`'s (`ownRawNodeIdle_ready`'s premises)
      phsNext rs.phs hrd = rs.hlb ∧ HsLe rs.phs rs.hlb⌝)

/-- A `Ready` `readyWithoutAccept` just computed: its outputs. (2026-10-16, stage R5: the
messages handed out (D8), owned at `readyDq`, with `rd.Messages`' slice and capacity; the
entries `entsRO`; the read states `readStatesPts`; the hard state `hsOpt`.) (D22 S-d4,
2026-10-21) And its snapshot, if any (the loan `L`, `rdSnapOut`; until then `rd.Snapshot'`
`nil`), none without a restore since the last `Ready`. -/
def freshOk (γ : NodeNames) (rd : Ready) (rs : RNState) (ce es : List EntryM)
    (ms : List QMsg) (L : Option SnapLoan) : IProp GF :=
  iprop(entsRO rd.CommittedEntries' ce ∗ isCommitted γ.raft (rs.delivered ++ ce) ∗
    entsROz γ.raft.maxData.isSome rd.Entries' es ∗ rd.Messages' ↦* ms.map QMsg.loc ∗
    ownSliceCap Loc rd.Messages' (DFrac.own 1) ∗
    -- (out_size C3, 2026-11-12; until then `msgOwn` with their `snapUf`s) at a content (`msgOwnZ`)
    ([∗list] q ∈ ms, msgOwnZ γ.raft.maxData.isSome q.loc (readyDq q.st) q.st) ∗
    -- (2026-11-01, durability stage II (n)) the messages' `isRaftMsg` no longer here: they come
    -- with the cut, at the send (`ownRawNodeReady_handout`, `readyCut`)
    (∃ sts : List ReadStateM, readStatesPts rd.ReadStates' sts ∗
      [∗list] st ∈ sts, readStateRaw γ.raft st) ∗
    -- (D22 S-b) with its witness (`hsWit`)
    (∃ hrd : HardStateM, hsOptC rd.HardState' hrd ∗
      hsWit γ.raft (phsNext rs.phs hrd) (dlvAfter rs.delivered ce L).length) ∗
    rdSnapOut γ.raft rs rd ce es L ∗
    ⌜(∀ q ∈ ms, uint.Z q.st.msg.Term' ≤ uint.Z rs.tc) ∧ (rs.psnap = false → L = none)⌝)

/-- (2026-11-01, durability stage II (n)) `run`'s share of the durable state the driver recorded
(`NodeNames.dur`, `.bw`): with no `Ready` handed out (`busy = false`), its half of `dur` at the node's
record, `bw` whole and the generation's free queue, from which it cuts the next batch
(`readyCut`); with one handed out, its half of `bw`, recording the durable state and role the batch
enters (`readyCut`'s other half), which comes back at `Advance` (`advDep`, `advRet`). -/
def durRest (γ : NodeNames) (rs : RNState) (busy : Bool) : IProp GF :=
  if busy then iprop(dghostVar γ.bw (DFrac.own (1 : Qp).half) (rs.bw, (rs.dur, rs.role)))
  else iprop(dghostVar γ.dur (DFrac.own (1 : Qp).half) (rs.dur, rs.role) ∗
    (∃ W : DurMaps × (RaftState × StateType), dghostVar γ.bw (DFrac.own 1) W) ∗
    slotFree γ.raft γ.id γ.gen)

/-- `durRest` reads only the node's durable record. -/
theorem durRest_congr (γ : NodeNames) {rs rs' : RNState} (b : Bool) (hd : rs'.dur = rs.dur)
    (hr : rs'.role = rs.role) (hw : rs'.bw = rs.bw) :
    ⊢ durRest (GF := GF) γ rs b -∗ durRest γ rs' b := by
  unfold durRest; rw [hd, hr, hw]; iintro H; iexact H

theorem durRest_false_open (γ : NodeNames) (rs : RNState) :
    ⊢ durRest (GF := GF) γ rs false -∗
      dghostVar γ.dur (DFrac.own (1 : Qp).half) (rs.dur, rs.role) ∗
      (∃ W : DurMaps × (RaftState × StateType), dghostVar γ.bw (DFrac.own 1) W) ∗
      slotFree γ.raft γ.id γ.gen := by
  unfold durRest; simp only [Bool.false_eq_true, ↓reduceIte]; iintro H; iexact H

theorem durRest_false_intro (γ : NodeNames) (rs : RNState) :
    ⊢ dghostVar (GF := GF) γ.dur (DFrac.own (1 : Qp).half) (rs.dur, rs.role) -∗
      (∃ W : DurMaps × (RaftState × StateType), dghostVar γ.bw (DFrac.own 1) W) -∗
      slotFree γ.raft γ.id γ.gen -∗ durRest γ rs false := by
  unfold durRest; simp only [Bool.false_eq_true, ↓reduceIte]; iintro H1 H2 H3; iframe H1 H2 H3

theorem durRest_true_open (γ : NodeNames) (rs : RNState) :
    ⊢ durRest (GF := GF) γ rs true -∗
      dghostVar γ.bw (DFrac.own (1 : Qp).half) (rs.bw, (rs.dur, rs.role)) := by
  unfold durRest; simp only [↓reduceIte]; iintro H; iexact H

theorem durRest_true_intro (γ : NodeNames) (rs : RNState) :
    ⊢ dghostVar (GF := GF) γ.bw (DFrac.own (1 : Qp).half) (rs.bw, (rs.dur, rs.role)) -∗
      durRest γ rs true := by
  unfold durRest; simp only [↓reduceIte]; iintro H; iexact H

omit [GooseInterp] [GooseSemantics] [StorageModel GF] in
/-- The durable state after a `Ready` is at the term of the hard state after it. -/
theorem readyDurable_term (S : RaftState) (h' : HardStateM) (L : Option SnapLoan)
    (es : List EntryM) : (readyDurable S h' L es).term = h'.Term' := by
  unfold readyDurable RaftState.next; cases L <;> rfl

/-- (2026-11-01, durability stage II (n)) A fresh `Ready`'s hard state after it is at the node's term,
within the term ceiling: the batch's entered term is covered by the budget (`readyCut`). -/
theorem ownRawNodeReady_term_tc (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (rd : Ready)
    (ce es : List EntryM) (ms : List QMsg) (hb : Bool) (L : Option SnapLoan) (h : HardStateM) :
    hsOptC rd.HardState' h ∗ ownRawNodeReady (GF := GF) γ rn id rs rd ce es ms hb L ⊢
      ⌜uint.Z (phsNext rs.phs h).Term' ≤ uint.Z rs.tc⌝ := by
  iintro ⟨#Hh, H⟩
  iunfold ownRawNodeReady at H
  icases H with ⟨%s, %c, %fp, %ds, %rnv, %sv, %hprev, H⟩
  iNamed H
  icases Hrdhard with ⟨%hrd, #Hh', -, %Heq⟩
  ihave %He := hsOptC_agree rd.HardState' h hrd $$ [$Hh $Hh']
  subst He
  ipureintro
  rw [Heq, Hpvoff.2.1]
  exact Hpvoff.2.2.1

/-- Both halves of `rof`: no `Ready` handed out. -/
def rofFull (γ : NodeNames) : IProp GF :=
  iprop(∃ x : List EntryM × List EntryM × List EntryM × HardStateM × Option SnapLoan,
    dghostVar γ.rof (DFrac.own (1 : Qp).half) x ∗ dghostVar γ.rof (DFrac.own (1 : Qp).half) x)

/-- `run`'s state besides the node, at the loop's head (`ac`: `advancec`, `rc`: `readyc`,
`rd`: `rd`): no `Ready` handed out (`ac` nil; then `rc` is nil or a stale `Ready` is
armed), or one handed out and its `Advance` awaited (`ac` is `n.advancec`). (D22 S-d4) With none
handed out none is lent; `run`'s record of the one handed out names its loan (`rs.slent`). -/
def headRest (γ : NodeNames) (nv : node) (rs : RNState) (ac rc : GoChan) (rd : Ready) :
    IProp GF :=
  iprop((termLB γ.bud rs.tc ∗ snapStepped γ.raft γ.id rs.psnap) ∗ ⌜rs.storage = γ.stor ∧ (γ.raft.reBoot.length : Int) ≤ uint.Z rs.clb⌝ ∗ runCfg γ rs ∗
    ((⌜ac = chan.nil ∧ rs.steps = [] ∧ rs.unpersisted = [] ∧ rs.slent = none⌝ ∗
        dghostVar γ.dlv (DFrac.own (1 : Qp).half) (rs.delivered, rs.phs) ∗ rofFull γ ∗
        durRest γ rs false ∗
        (⌜rc = chan.nil⌝ ∨ (⌜rc = nv.readyc'⌝ ∗ staleOk γ rd rs)))
     ∨ (⌜ac = nv.advancec' ∧ rc = chan.nil ∧ rs.unst = false⌝ ∗ durRest γ rs true ∗
        ∃ d ce : List EntryM, ⌜rs.delivered = d ++ ce⌝ ∗
          dghostVar γ.rof (DFrac.own (1 : Qp).half) (d, ce, rs.unpersisted, rs.phs, rs.slent))))

/-- `run`'s loop invariant, but for its local variables. -/
def runHead (γ : NodeNames) (id : w64) (nv : node) (ac rc : GoChan) (rd : Ready) : IProp GF :=
  iprop(∃ rs : RNState, ownRawNode γ.raft nv.rn' id rs ∗ headRest γ nv rs ac rc rd)

/-- `run`'s state after its first statement (`HasReady`, `readyWithoutAccept`): the node
may also be at a fresh `Ready` (`ownRawNodeReady`) or idle with a stale one armed. (D22 S-d4) A
fresh one with its snapshot, if any (`L`). -/
def runMid (γ : NodeNames) (id : w64) (nv : node) (ac rc : GoChan) (rd : Ready) : IProp GF :=
  iprop((⌜ac = nv.advancec'⌝ ∗ runHead γ id nv ac rc rd) ∨
    (⌜ac = chan.nil⌝ ∗ ∃ rs : RNState, (termLB γ.bud rs.tc ∗ snapStepped γ.raft γ.id rs.psnap) ∗
      ⌜(rs.storage = γ.stor ∧ (γ.raft.reBoot.length : Int) ≤ uint.Z rs.clb) ∧ rs.steps = [] ∧ rs.unpersisted = [] ∧ rs.slent = none⌝ ∗
      dghostVar γ.dlv (DFrac.own (1 : Qp).half) (rs.delivered, rs.phs) ∗ rofFull γ ∗ runCfg γ rs ∗
      durRest γ rs false ∗
      ((⌜rc = chan.nil⌝ ∗ ownRawNode γ.raft nv.rn' id rs) ∨
       (⌜rc = nv.readyc'⌝ ∗ ∃ (ce es : List EntryM) (ms : List QMsg) (L : Option SnapLoan),
          ownRawNodeReady γ.raft nv.rn' id rs rd ce es ms false L ∗ freshOk γ rd rs ce es ms L) ∨
       (⌜rc = nv.readyc'⌝ ∗ ownRawNodeIdle γ.raft nv.rn' id rs ∗ staleOk γ rd rs))))

theorem headRest_termLB (γ : NodeNames) (nv : node) (rs : RNState) (ac rc : GoChan)
    (rd : Ready) :
    ⊢ headRest (GF := GF) γ nv rs ac rc rd -∗ termLB γ.bud rs.tc ∗ headRest γ nv rs ac rc rd := by
  iintro H
  unfold headRest
  icases H with ⟨⟨#Hlb, #Hps⟩, H⟩
  iframe Hlb Hps H

/-- (D19i part 1) The floor is not raised past `applied` at the loop's head (`runCfg_flw`). -/
theorem headRest_flw (γ : NodeNames) (nv : node) (rs : RNState) (ac rc : GoChan) (rd : Ready) :
    ⊢ headRest (GF := GF) γ nv rs ac rc rd -∗ ⌜rs.flw = false⌝ ∗ headRest γ nv rs ac rc rd := by
  iintro H
  unfold headRest
  icases H with ⟨#Hlb, %Hst, Hcfg, H⟩
  iunfold runCfg at Hcfg
  icases Hcfg with ⟨%Hm0, Hcfg⟩
  isplitr
  · ipureintro; exact Hm0.2.1
  iframe Hlb H
  isplitr
  · ipureintro; exact Hst
  iunfold runCfg
  iframe Hcfg
  ipureintro; exact Hm0

/-- (D22 S-d4) A node that takes snapshots is outside the no-snapshot mode (`runCfg`; until
2026-10-28, stage U3d, also in the static mode): what `run`'s `MsgSnap` step needs. -/
theorem headRest_snapIn (γ : NodeNames) (nv : node) (rs : RNState) (ac rc : GoChan) (rd : Ready) :
    ⊢ headRest (GF := GF) γ nv rs ac rc rd -∗
      ⌜rs.mode = γ.mode⌝ ∗
      headRest γ nv rs ac rc rd := by
  iintro H
  unfold headRest
  icases H with ⟨#Hlb, %Hst, Hcfg, H⟩
  iunfold runCfg at Hcfg
  icases Hcfg with ⟨%Hm0, Hcfg⟩
  isplitr
  · ipureintro; exact Hm0.1
  iframe Hlb H
  isplitr
  · ipureintro; exact Hst
  iunfold runCfg
  iframe Hcfg
  ipureintro; exact Hm0

/-- A step changes only the node's term and (2026-10-17) the term ceiling, which the budget
covers. -/
theorem headRest_term (γ : NodeNames) (nv : node) (rs : RNState) (ac rc : GoChan) (rd : Ready)
    (t tc : w64) :
    ⊢ headRest (GF := GF) γ nv rs ac rc rd -∗ termLB γ.bud tc -∗
      headRest γ nv { { rs with tc := tc } with term := t } ac rc rd := by
  iintro H #Hlb
  unfold headRest
  icases H with ⟨⟨-, #Hps⟩, %Hst, H⟩
  iframe Hlb Hps
  isplitr
  · ipureintro; exact Hst
  iExactEq H
  rfl

/-- (D22 S-d4) A network step: the term, the term ceiling, and after a `MsgSnap` (`b`, only at a
node that takes snapshots) a snapshot may be pending. -/
theorem headRest_step (γ : NodeNames) (nv : node) (rs : RNState) (ac rc : GoChan) (rd : Ready)
    (t tc : w64) (b : Bool) :
    ⊢ headRest (GF := GF) γ nv rs ac rc rd -∗ termLB γ.bud tc -∗ snapStepped γ.raft γ.id b -∗
      headRest γ nv { { rs with tc := tc } with term := t, psnap := rs.psnap || b } ac rc rd := by
  iintro H #Hlb #Hnew
  unfold headRest
  icases H with ⟨⟨-, #Hps⟩, %Hst, Hcfg, H⟩
  ihave #Hnext := snapStepped_or γ.raft γ.id rs.psnap b $$ Hps Hnew
  iframe Hlb Hnext
  isplitr
  · ipureintro; exact Hst
  isplitl [Hcfg]
  · -- (raft-final phase 2) `runCfg` no longer reads `psnap`
    iunfold runCfg at Hcfg
    iunfold runCfg
    iExactEq Hcfg; rfl
  iExactEq H
  rfl

/-- With no `Ready` handed out (`ac` nil). -/
theorem headRest_nil (γ : NodeNames) (nv : node) (rs : RNState) (rc : GoChan) (rd : Ready)
    (Hnn : nv.advancec' ≠ chan.nil) :
    ⊢ headRest (GF := GF) γ nv rs chan.nil rc rd -∗
      (termLB γ.bud rs.tc ∗ snapStepped γ.raft γ.id rs.psnap) ∗
      ⌜(rs.storage = γ.stor ∧ (γ.raft.reBoot.length : Int) ≤ uint.Z rs.clb) ∧ rs.steps = [] ∧ rs.unpersisted = [] ∧ rs.slent = none⌝ ∗
      dghostVar γ.dlv (DFrac.own (1 : Qp).half) (rs.delivered, rs.phs) ∗ rofFull γ ∗ runCfg γ rs ∗
      durRest γ rs false ∗
      (⌜rc = chan.nil⌝ ∨ (⌜rc = nv.readyc'⌝ ∗ staleOk γ rd rs)) := by
  iintro H
  unfold headRest
  icases H with ⟨#Hlb, %Hst, Hcfg, (⟨%Hs, Hdlv, Hrof, Hdr, Hrc⟩ | ⟨%Hs, -⟩)⟩
  · iframe Hlb Hdlv Hrof Hrc Hcfg Hdr
    ipureintro; exact ⟨Hst, Hs.2⟩
  · exact absurd Hs.1.symm Hnn

/-- With a `Ready` handed out (`ac` not nil): `runMid` as it is. -/
theorem runHead_mid_busy (γ : NodeNames) (id : w64) (nv : node) (ac rc : GoChan) (rd : Ready)
    (Hac : ac ≠ chan.nil) :
    ⊢ runHead (GF := GF) γ id nv ac rc rd -∗ runMid γ id nv ac rc rd := by
  iintro H
  unfold runMid
  ileft
  unfold runHead
  icases H with ⟨%rs, Hrn, Hrest⟩
  unfold headRest
  icases Hrest with ⟨#Hlb, %Hst, Hcfg, (⟨%Hs, Hdlv, Hrof, Hdr, Hrc⟩ | ⟨%Hs, Hdr, Hd⟩)⟩
  · exact absurd Hs.1 Hac
  isplitr
  · ipureintro; exact Hs.1
  iexists rs
  iframe Hrn Hlb Hcfg
  isplitr
  · ipureintro; exact Hst
  iright
  iframe Hd Hdr
  ipureintro; exact Hs

/-- Abandoning a fresh `Ready` (keeping it armed, `ownRawNodeReady_abandon_keep`), or
leaving the idle node: back to `runHead`. -/
theorem runMid_head (γ : NodeNames) (id : w64) (nv : node) (ac rc : GoChan) (rd : Ready)
    (Hgid : γ.id = id) :
    ⊢ runMid (GF := GF) γ id nv ac rc rd -∗ runHead γ id nv ac rc rd := by
  iintro H
  unfold runMid
  icases H with (⟨-, H⟩ | ⟨%Hac, %rs, #Hlb, %Hrs, Hdlv, Hrof, Hcfg, Hdr, H⟩)
  · iexact H
  obtain ⟨Hst, Hsteps, Hunp, Hsl⟩ := Hrs
  unfold runHead
  icases H with (⟨%Hrc, Hrn⟩ | ⟨%Hrc, %ce, %es, %ms, %L, Hrn, Hf⟩ | ⟨%Hrc, Hrn, Hstale⟩)
  · iexists rs
    iframe Hrn
    unfold headRest
    iframe Hlb Hcfg
    isplitr
    · ipureintro; exact Hst
    ileft
    iframe Hdlv Hrof Hdr
    isplitr
    · ipureintro; exact ⟨Hac, Hsteps, Hunp, Hsl⟩
    ileft; ipureintro; exact Hrc
  · unfold freshOk
    icases Hf with ⟨#Hce, #Hcommitted, #Hents, Hmsgs, Hmsgs_cap, Hown, #Hrsts,
      ⟨%hrd0, #Hrdh0, #Hhsw⟩, Hsnz, %Hfacts⟩
    -- (D22 S-d4) no snapshot unless one is handed out (`rdSnapOut`)
    -- (2026-10-31) and the witness's committed log at least the one before it
    ihave %Hsz : ⌜(L = none → rd.Snapshot' = null) ∧
        (rs.delivered ++ ce).length ≤ (dlvAfter rs.delivered ce L).length⌝ $$ [Hsnz]
    · cases L with
      | none =>
        iunfold rdSnapOut at Hsnz; icases Hsnz with %H; ipureintro
        exact ⟨fun _ => H, Nat.le_refl _⟩
      | some l =>
        iunfold rdSnapOut at Hsnz; icases Hsnz with ⟨-, -, -, %Hlo⟩; ipureintro
        refine ⟨fun h => (by cases h), ?_⟩
        obtain ⟨-, Hce0, Hpre, -⟩ := Hlo
        subst Hce0
        show (rs.delivered ++ []).length ≤ l.dlv.length
        rw [List.append_nil]; exact Hpre.length_le
    ihave #Hhsw' := hsWit_mono γ.raft _ _ _ Hsz.2 $$ Hhsw
    replace Hsz := Hsz.1
    ihave %Hshape := ownSlice_shape _ _ _ $$ Hmsgs
    ihave #Hrdself : readySelf γ.raft γ.id rd.SoftState' $$ [Hrn]
    · rw [Hgid]
      iapply ownRawNodeReady_self γ.raft nv.rn' id rs rd ce es ms false L $$ Hrn
    icases ownRawNodeReady_abandon_keep γ.raft nv.rn' id rs rd ce es ms L Hsteps Hunp
      $$ Hmsgs Hmsgs_cap Hown Hrn with
      ⟨Hce_cap, #Hrdsoft, %n, %u, %c, %hb, ⟨%hrd1, #Hrdh1, -, %Hhb⟩, %Hnuc, Hrn⟩
    ihave %Hhh := hsOptC_agree rd.HardState' hrd0 hrd1 $$ [Hrdh0 Hrdh1]
    · isplitl [] <;> iassumption
    subst Hhh
    iexists { rs with outlb := n, unst := u, clb := c, hlb := hb }
    iframe Hrn
    unfold headRest
    rw [show runCfg γ { rs with outlb := n, unst := u, clb := c, hlb := hb } = runCfg (GF := GF) γ rs
      from rfl]
    iframe Hlb Hcfg
    isplitr
    · ipureintro; exact ⟨Hst.1, Int.le_trans Hst.2 Hnuc.2.2.2.2.2⟩
    ileft
    iframe Hdlv Hrof
    isplitr
    · ipureintro; exact ⟨Hac, Hsteps, Hunp, Hsl⟩
    isplitl [Hdr]
    · iapply durRest_congr γ (rs := rs) (rs' := { rs with outlb := n, unst := u, clb := c, hlb := hb }) false rfl rfl rfl $$ Hdr
    iright
    isplitr
    · ipureintro; exact Hrc
    ihave #HentsR := entsROz_entsRO _ _ _ $$ Hents
    unfold staleOk
    iexists ce, es, ms.length, hrd0
    iframe Hrdself Hrdsoft Hrdh0 Hhsw' Hce Hce_cap Hcommitted HentsR Hrsts
    ipureintro
    refine ⟨fun h => Hnuc.2.2.1 ?_, Hnuc.2.1, by simpa using Hshape, Hnuc.1, Hnuc.2.2.2.1, Hhb,
      Hnuc.2.2.2.2.1⟩
    cases L with
    | none => exact absurd (Hsz rfl) h
    | some _ => rfl
  · iexists rs
    ihave Hrn := ownRawNodeIdle_ownRawNode γ.raft nv.rn' id rs $$ Hrn
    iframe Hrn
    unfold headRest
    iframe Hlb Hcfg
    isplitr
    · ipureintro; exact Hst
    ileft
    iframe Hdlv Hrof Hdr
    isplitr
    · ipureintro; exact ⟨Hac, Hsteps, Hunp, Hsl⟩
    iright
    isplitr
    · ipureintro; exact Hrc
    iexact Hstale

/-- A `Ready`'s messages are of terms within the budget: at most the node's. (2026-10-16,
stage R5: with the messages' ownership, as `readyData` holds them.) -/
theorem readyMsgs_termLB (γ : NodeNames) (t : w64) (ms : List QMsg)
    (H : ∀ q ∈ ms, uint.Z q.st.msg.Term' ≤ uint.Z t) :
    ⊢ ([∗list] q ∈ ms, msgOwnZ (GF := GF) γ.raft.maxData.isSome q.loc (readyDq q.st) q.st) -∗
      termLB γ.bud t -∗
      [∗list] q ∈ ms, msgOwnZ γ.raft.maxData.isSome q.loc (readyDq q.st) q.st ∗
        termLB γ.bud q.st.msg.Term' := by
  induction ms with
  | nil =>
    iintro - -
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | cons q ms ih =>
    iintro Ho #Hlb
    icases BigSepL.bigSepL_cons.1 $$ Ho with ⟨Hq, Ho⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hq]
    · iframe Hq
      iapply termLB_le γ.bud t q.st.msg.Term' (H q (List.mem_cons_self ..)) $$ Hlb
    · iapply ih (fun m' hm => H m' (List.mem_cons_of_mem _ hm)) $$ Ho Hlb

/-- What `readyc` and `advancec` may be. -/
theorem runMid_chans (γ : NodeNames) (id : w64) (nv : node) (ac rc : GoChan) (rd : Ready) :
    ⊢ runMid (GF := GF) γ id nv ac rc rd -∗
      ⌜(rc = chan.nil ∨ rc = nv.readyc') ∧ (ac = chan.nil ∨ ac = nv.advancec')⌝ := by
  iintro H
  unfold runMid
  icases H with (⟨%Hac, H⟩ | ⟨%Hac, %rs, -, -, -, -, -, -, H⟩)
  · unfold runHead
    icases H with ⟨%rs, -, Hrest⟩
    unfold headRest
    icases Hrest with ⟨-, -, -, (⟨%Hs, -, -, -, (%Hrc | ⟨%Hrc, -⟩)⟩ | ⟨%Hs, -⟩)⟩
    · ipureintro; exact ⟨.inl Hrc, .inr Hac⟩
    · ipureintro; exact ⟨.inr Hrc, .inr Hac⟩
    · ipureintro; exact ⟨.inl Hs.2.1, .inr Hac⟩
  icases H with (⟨%Hrc, -⟩ | ⟨%Hrc, -⟩ | ⟨%Hrc, -⟩)
  · ipureintro; exact ⟨.inl Hrc, .inl Hac⟩
  · ipureintro; exact ⟨.inr Hrc, .inl Hac⟩
  · ipureintro; exact ⟨.inr Hrc, .inl Hac⟩

/-- `readyc` armed: a fresh `Ready`, or an idle node and a stale one. -/
theorem runMid_ready (γ : NodeNames) (id : w64) (nv : node) (ac : GoChan) (rd : Ready)
    (Hnn : nv.readyc' ≠ chan.nil) (Hnn' : nv.advancec' ≠ chan.nil) :
    ⊢ runMid (GF := GF) γ id nv ac nv.readyc' rd -∗
      ⌜ac = chan.nil⌝ ∗ ∃ rs : RNState, (termLB γ.bud rs.tc ∗ snapStepped γ.raft γ.id rs.psnap) ∗
        ⌜(rs.storage = γ.stor ∧ (γ.raft.reBoot.length : Int) ≤ uint.Z rs.clb) ∧ rs.steps = [] ∧ rs.unpersisted = [] ∧ rs.slent = none⌝ ∗
        dghostVar γ.dlv (DFrac.own (1 : Qp).half) (rs.delivered, rs.phs) ∗ rofFull γ ∗ runCfg γ rs ∗
        durRest γ rs false ∗
        ((∃ (ce es : List EntryM) (ms : List QMsg) (L : Option SnapLoan),
            ownRawNodeReady γ.raft nv.rn' id rs rd ce es ms false L ∗ freshOk γ rd rs ce es ms L) ∨
         (ownRawNodeIdle γ.raft nv.rn' id rs ∗ staleOk γ rd rs)) := by
  iintro H
  unfold runMid
  icases H with (⟨%Hac, H⟩ | ⟨%Hac, %rs, #Hlb, %Hrs, Hdlv, Hrof, Hcfg, Hdr, H⟩)
  · unfold runHead
    icases H with ⟨%rs, -, Hrest⟩
    unfold headRest
    icases Hrest with ⟨-, -, -, (⟨%Hs, -⟩ | ⟨%Hs, -⟩)⟩
    · exact absurd (Hac.symm.trans Hs.1) Hnn'
    · exact absurd Hs.2.1 Hnn
  isplitr
  · ipureintro; exact Hac
  iexists rs
  iframe Hlb Hdlv Hrof Hcfg Hdr
  isplitr
  · ipureintro; exact Hrs
  icases H with (⟨%Hrc, -⟩ | ⟨%Hrc, Hf⟩ | ⟨%Hrc, Hrn, Hstale⟩)
  · exact absurd Hrc Hnn
  · ileft; iexact Hf
  · iright; iframe Hrn Hstale

/-- `advancec` armed: a `Ready` handed out. (D22 S-d4) `run`'s record names its loan. -/
theorem runMid_busy (γ : NodeNames) (id : w64) (nv : node) (rc : GoChan) (rd : Ready)
    (Hnn : nv.advancec' ≠ chan.nil) :
    ⊢ runMid (GF := GF) γ id nv nv.advancec' rc rd -∗
      ∃ (rs : RNState) (d ce : List EntryM), ownRawNode γ.raft nv.rn' id rs ∗
        (termLB γ.bud rs.tc ∗ snapStepped γ.raft γ.id rs.psnap) ∗ runCfg γ rs ∗
        ⌜(rs.storage = γ.stor ∧ (γ.raft.reBoot.length : Int) ≤ uint.Z rs.clb) ∧ rc = chan.nil ∧ rs.unst = false ∧ rs.delivered = d ++ ce⌝ ∗
        dghostVar γ.rof (DFrac.own (1 : Qp).half) (d, ce, rs.unpersisted, rs.phs, rs.slent) ∗
        durRest γ rs true := by
  iintro H
  unfold runMid
  icases H with (⟨-, H⟩ | ⟨%Hac, -⟩)
  · unfold runHead
    icases H with ⟨%rs, Hrn, Hrest⟩
    unfold headRest
    icases Hrest with ⟨#Hlb, %Hst, Hcfg, (⟨%Hs, -⟩ | ⟨%Hs, Hdr, %d, %ce, %Hd, Hrof⟩)⟩
    · exact absurd Hs.1 Hnn
    iexists rs, d, ce
    iframe Hrn Hlb Hrof Hcfg Hdr
    ipureintro; exact ⟨Hst, Hs.2.1, Hs.2.2, Hd⟩
  · exact absurd Hac Hnn

/-- The leader fields, in any of `run`'s states. -/
theorem runMid_lead (γ : NodeNames) (id : w64) (nv : node) (ac rc : GoChan) (rd : Ready)
    (r : Loc) :
    ⊢ runMid (GF := GF) γ id nv ac rc rd -∗ nv.rn'.[RawNode, go!"raft"] ↦□ r -∗
      leadFields r (runMid γ id nv ac rc rd) := by
  iintro H #Hr
  unfold runMid
  icases H with (⟨%Hac, H⟩ | ⟨%Hac, %rs, #Hlb, %Hrs, Hdlv, Hrof, Hcfg, Hdr, H⟩)
  · unfold runHead
    icases H with ⟨%rs, Hrn, Hrest⟩
    ihave Hlf := ownRawNode_lead γ.raft nv.rn' id rs r $$ Hrn Hr
    iunfold leadFields at Hlf
    icases Hlf with ⟨%ld, %t, Hl, Ht, Hback⟩
    unfold leadFields
    iexists ld, t
    iframe Hl Ht
    iintro Hl Ht
    ileft
    isplitr
    · ipureintro; exact Hac
    iexists rs
    iframe Hrest
    iapply Hback $$ Hl Ht
  icases H with (⟨%Hrc, Hrn⟩ | ⟨%Hrc, %ce, %es, %ms, %L, Hrn, Hf⟩ | ⟨%Hrc, Hrn, Hstale⟩)
  · ihave Hlf := ownRawNode_lead γ.raft nv.rn' id rs r $$ Hrn Hr
    iunfold leadFields at Hlf
    icases Hlf with ⟨%ld, %t, Hl, Ht, Hback⟩
    unfold leadFields
    iexists ld, t
    iframe Hl Ht
    iintro Hl Ht
    iright
    isplitr
    · ipureintro; exact Hac
    iexists rs
    iframe Hlb Hdlv Hrof Hcfg Hdr
    isplitr
    · ipureintro; exact Hrs
    ileft
    isplitr
    · ipureintro; exact Hrc
    iapply Hback $$ Hl Ht
  · ihave Hlf := ownRawNodeReady_lead γ.raft nv.rn' id rs rd ce es ms false r L $$ Hrn Hr
    iunfold leadFields at Hlf
    icases Hlf with ⟨%ld, %t, Hl, Ht, Hback⟩
    unfold leadFields
    iexists ld, t
    iframe Hl Ht
    iintro Hl Ht
    iright
    isplitr
    · ipureintro; exact Hac
    iexists rs
    iframe Hlb Hdlv Hrof Hcfg Hdr
    isplitr
    · ipureintro; exact Hrs
    iright; ileft
    isplitr
    · ipureintro; exact Hrc
    iexists ce, es, ms, L
    iframe Hf
    iapply Hback $$ Hl Ht
  · ihave Hlf := ownRawNodeIdle_lead γ.raft nv.rn' id rs r $$ Hrn Hr
    iunfold leadFields at Hlf
    icases Hlf with ⟨%ld, %t, Hl, Ht, Hback⟩
    unfold leadFields
    iexists ld, t
    iframe Hl Ht
    iintro Hl Ht
    iright
    isplitr
    · ipureintro; exact Hac
    iexists rs
    iframe Hlb Hdlv Hrof Hcfg Hdr
    isplitr
    · ipureintro; exact Hrs
    iright; iright
    isplitr
    · ipureintro; exact Hrc
    iframe Hstale
    iapply Hback $$ Hl Ht

end states

/-! ## The configuration `run` shares with the driver (2026-10-15, stage N) -/

section cfgshare
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

omit [GooseInterp] [GooseSemantics] go_gctx in
/-- A conf change's premises on the driver's view (a prefix `D` of the committed log handed
out, the configuration index `ca` of the last applied conf change, the configuration kept from it to
`k`) carry over to `run`'s `RawNode`, whose committed log `D'` extends `D` and whose configuration
index `ca'` is at or behind `ca`, over entries keeping the configuration (2026-11-24, option D of
`notes/raft-restart-confpoint.md`; until then `ca'` past `ca` over skipped entries; until 2026-10-28
over no conf entry). -/
theorem dynCCPreOp_transfer {dec : CCDec} {D D' : List EntryM} {ca ca' : Nat}
    {cfg : CCState} {op : CCOp} {k : Nat} {e : EntryM} {cs' : CCState}
    (Hp : DynCCPreOp dec D ca cfg op k e cs') (Hpre : D <+: D') (Hca : ca' ≤ ca)
    (Hnc : CfgKeep dec D' ca' ca cfg) : DynCCPreOp dec D' ca' cfg op k e cs' := by
  obtain ⟨Hk1, Hk2, Hke, Hconf, Hnoc, ⟨op', Hdec, Hstep'⟩, Hstep⟩ := Hp
  have Hke' : D'[k]? = some e := prefix_getElem? Hpre Hke
  have Hlen : D.length ≤ D'.length := Hpre.length_le
  refine ⟨by omega, by omega, Hke', Hconf, Hnc.trans (Hnoc.prefix Hpre (by omega)) Hca Hk1, ?_, Hstep⟩
  obtain ⟨t, rfl⟩ := Hpre
  rw [List.take_append_of_le_length (by omega)]
  exact ⟨op', Hdec, Hstep'⟩

omit [GooseInterp] [GooseSemantics] go_gctx in
/-- `NoConfIn` over two adjacent ranges. -/
theorem NoConfIn_trans {D : List EntryM} {a b c : Nat} (H1 : NoConfIn D a b)
    (H2 : NoConfIn D b c) : NoConfIn D a c := by
  intro k e hk1 hk2 he
  by_cases h : k < b
  · exact H1 k e hk1 h he
  · exact H2 k e (by omega) hk2 he

omit [GooseInterp] [GooseSemantics] go_gctx in
/-- `NoConfIn` over a smaller range. -/
theorem NoConfIn_mono {D : List EntryM} {a b a' b' : Nat} (H : NoConfIn D a b)
    (ha : a ≤ a') (hb : b' ≤ b) : NoConfIn D a' b' := by
  intro k e hk1 hk2 he
  exact H k e (by omega) (by omega) he

omit [GooseInterp] [GooseSemantics] go_gctx in
theorem NoConfIn_empty (D : List EntryM) (a : Nat) : NoConfIn D a a := by
  intro k e hk1 hk2 _
  omega

/-- The node's mode, out of `run`'s state. -/
theorem headRest_mode (γ : NodeNames) (nv : node) (rs : RNState) (ac rc : GoChan) (rd : Ready) :
    ⊢ headRest (GF := GF) γ nv rs ac rc rd -∗ ⌜rs.mode = γ.mode⌝ ∗ headRest γ nv rs ac rc rd := by
  iintro H
  unfold headRest
  icases H with ⟨#Hlb, %Hst, Hcfg, H⟩
  iunfold runCfg at Hcfg
  icases Hcfg with ⟨%Hm, Hcfg⟩
  isplitr
  · ipureintro; exact Hm.1
  iframe Hlb
  isplitr
  · ipureintro; exact Hst
  iframe H
  iunfold runCfg
  iframe Hcfg
  ipureintro; exact Hm

/-- `runCfg` out of `run`'s state, to be put back at a new configuration and configuration
index (the rest of the state does not read them). -/
theorem headRest_cfg (γ : NodeNames) (nv : node) (rs : RNState) (ac rc : GoChan) (rd : Ready)
    (cfg' : CCState) (ca' : Nat) :
    ⊢ headRest (GF := GF) γ nv rs ac rc rd -∗ runCfg γ rs ∗
      (∀ b : Bool, runCfg γ { rs with cfg := cfg', capplied := ca', bpend := b } -∗
        headRest γ nv { rs with cfg := cfg', capplied := ca', bpend := b } ac rc rd) := by
  iintro H
  unfold headRest
  icases H with ⟨#Hlb, %Hst, Hcfg, H⟩
  iframe Hcfg
  iintro %b Hcfg
  iframe Hlb Hcfg
  isplitr
  · ipureintro; exact Hst
  iExactEq H
  rfl

/-- The `confc` arm in the dynamic mode: the driver's view of the configuration (`cap`'s half)
agrees with `run`'s, so the change's premises hold of the `RawNode` (`dynCCPreOp_transfer`);
the shared configuration moves to the entry applied, `(k + 1, cs')`. (2026-10-28, stage U3d) Over
the committed log handed out (`rsDlv`: while a snapshot `Ready` is lent, the loan's; until then no
snapshot was lent in the dynamic mode). -/
theorem runCfg_confc (γ : NodeNames) (rs : RNState) (ds : List EntryM) (ca : Nat)
    (cfg : CCState) (op : CCOp) (k : Nat) (e : EntryM) (cs' : CCState) (dec : CCDec)
    (c0 : CCState) (h0 : CfgOk c0) (h1 : CCGood c0) (hm : γ.mode = .dyn dec c0 h0 h1) (M : DecMap)
    (Hp : DynCCPreOp (effDec dec M) ds ca cfg op k e cs')
    -- (session bp7) at a boot-pending view, the boot facts
    (Hbt : DynCCBoot γ.raft (effDec dec M) c0 ds ca cfg k cs') :
    ⊢ runCfg (GF := GF) γ rs -∗ monoListLbOwn γ.dlm ds -∗ decLb γ.raft M -∗
      dghostVar γ.cap (DFrac.own (1 : Qp).half) (ca, cfg) -∗
      -- (session bp7) `applyConfChange`'s two arms (`wp_rn_raft_applyConfChange_dyn(_g)`): the
      -- regular one outside boot-pending, the boot one with the flag `b'` inside it
      ∃ (M' : DecMap) (b' : Bool), decLb γ.raft M' ∗
        ⌜(rs.bpend = false ∧ DynCCPreOp (effDec dec M') (rsDlv rs) rs.capplied rs.cfg op k e cs') ∨
          (rs.bpend = true ∧ rs.capplied = k ∧ CCGood rs.cfg ∧ ccStepB op rs.cfg = some cs' ∧
            k < (rsDlv rs).length ∧ (rsDlv rs)[k]? = some e ∧ IsConfEnt e ∧
            ∃ (op' : CCOp) (G' : CCState), effDec dec M' ((rsDlv rs).take k) e = some (.apply op') ∧
              cfgFold (effDec dec M') c0 ((rsDlv rs).take (k + 1)) = some G' ∧
              ((b' = true → k + 1 < γ.raft.reBoot.length) ∧ (b' = false → G' = cs')))⌝ ∗
      |==> (runCfg γ { rs with cfg := cs', capplied := k + 1, bpend := rs.bpend && b' } ∗
        dghostVar γ.cap (DFrac.own (1 : Qp).half) (k + 1, cs') ∗ monoNatLbOwn γ.cam (k + 1)) := by
  iintro Hcfg #Hlb #HM Hcap
  iunfold runCfg at Hcfg
  icases Hcfg with ⟨%Hm0, Hdlm, #Hdk, %ca_r, Hcap_r, Hcam, %Hinv, #Hinv2, %Hbpc⟩
  ihave %Heq := dghostVar_agree _ _ _ _ _ $$ Hcap_r Hcap
  simp only [Prod.mk.injEq] at Heq
  obtain ⟨rfl, rfl⟩ := Heq
  ihave %Hpfx := mono_list_auth_lb_valid _ _ _ _ $$ Hdlm Hlb
  -- (2026-10-28, the decision switch) the driver's decisions and `run`'s kept range, joined
  icases cfgKeepIn_join γ.raft γ.mode _ _ _ _ M $$ [HM Hinv2] with ⟨%M', #HM', %Hsub, %Hnu⟩
  · iframe HM Hinv2
  have Hp' := dynCCPreOp_transfer (Hp.mono_dec (effDec_mono dec Hsub)) Hpfx.2 Hinv.1
    (Hnu dec c0 h0 h1 hm)
  -- (session bp7) the arm, by the node's flag
  obtain ⟨b', Harms, Hb'⟩ : ∃ b' : Bool,
      ((rs.bpend = false ∧ DynCCPreOp (effDec dec M') (rsDlv rs) rs.capplied rs.cfg op k e cs') ∨
        (rs.bpend = true ∧ rs.capplied = k ∧ CCGood rs.cfg ∧ ccStepB op rs.cfg = some cs' ∧
          k < (rsDlv rs).length ∧ (rsDlv rs)[k]? = some e ∧ IsConfEnt e ∧
          ∃ (op' : CCOp) (G' : CCState), effDec dec M' ((rsDlv rs).take k) e = some (.apply op') ∧
            cfgFold (effDec dec M') c0 ((rsDlv rs).take (k + 1)) = some G' ∧
            ((b' = true → k + 1 < γ.raft.reBoot.length) ∧ (b' = false → G' = cs')))) ∧
      ((rs.bpend && b') = true → bootPendV γ.raft (k + 1) cs') := by
    cases hb : rs.bpend
    · exact ⟨false, .inl ⟨rfl, Hp'⟩, fun h => by simp at h⟩
    · obtain ⟨-, hcap, hbv⟩ := Hbpc hb
      obtain ⟨hca, G', b', hf, hb1, hb2⟩ := Hbt hbv
      obtain ⟨Hk1', Hk2', Hke', Hconf', -, ⟨op', hdec', -⟩, Hstep'⟩ := Hp
      have hl := effDec_mono dec Hsub
      have Hlen := Hpfx.2.length_le
      have Htk : ∀ j, j ≤ ds.length → (rsDlv rs).take j = ds.take j := by
        intro j hj
        obtain ⟨t, ht⟩ := Hpfx.2
        rw [← ht, List.take_append_of_le_length hj]
      have hgd : CCGood rs.cfg := by rw [hbv.2.1]; exact ccGood_cfgState _
      refine ⟨b', .inr ⟨rfl, by omega, hgd, Hstep', by omega, prefix_getElem? Hpfx.2 Hke', Hconf',
        op', G', ?_, ?_, fun h => (hb1 h).1, hb2⟩, fun h => (hb1 (by simpa using h)).2⟩
      · rw [Htk k (by omega)]; exact hl _ _ _ hdec'
      · rw [Htk (k + 1) (by omega)]; exact cfgFold_mono hl hf
  iexists M', b'
  iframe HM'
  isplitr
  · ipureintro; exact Harms
  obtain ⟨Hk1, Hk2, -⟩ := Hp'
  have Hck := Hp.1
  imod dghostVar_update_halves (k + 1, cs') γ.cap _ _ $$ Hcap_r Hcap with ⟨Hcap_r, Hcap⟩
  imod mono_nat_own_update (k + 1) (by omega) $$ Hcam with ⟨Hcam, #Hlb'⟩
  imodintro
  iframe Hcap Hlb'
  iunfold runCfg
  isplitr
  · ipureintro
    exact ⟨Hm0.1, Hm0.2.1, Hm0.2.2.1, Hm0.2.2.2⟩
  isplitl [Hdlm]
  · iExactEq Hdlm; rfl
  isplitr
  · iExactEq Hdk; rfl
  iexists k + 1
  iframe Hcap_r Hcam
  isplitr
  · ipureintro; exact ⟨Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _)⟩
  isplitl []
  · iapply cfgKeepIn_le _ _ _ _ (Nat.le_refl _)
  ipureintro
  intro hb
  exact ⟨by show rs.mode.isDyn = true; rw [Hm0.1, hm]; rfl, rfl, Hb' hb⟩

/-- The `readyc` arm: the committed log handed out grows by the `Ready`'s committed entries
(the configuration and its index unchanged); a lower bound of it for the driver. (D22 S-d4,
2026-10-21) With a snapshot (`L`, recorded as the node's loan, `RNState.slent`): to the committed
log up to it (`dlvAfter`), which extends `delivered`; none without a restore since the last
`Ready`, so none at a node that takes no snapshots. -/
theorem runCfg_extend (γ : NodeNames) (rs rs' : RNState) (ce : List EntryM) (L : Option SnapLoan)
    (Hsl0 : rs.slent = none)
    (Hd : rs'.delivered = rs.delivered ++ ce) (Hm : rs'.mode = rs.mode) (Hc : rs'.cfg = rs.cfg)
    (Hca : rs'.capplied = rs.capplied) (Hfw : rs'.flw = rs.flw)
    (Hps : rs'.psnap = false) (Hsl : rs'.slent = L)
    (HL : ∀ l, L = some l → ce = [] ∧ rs.delivered <+: l.dlv)
    (HpL : rs.psnap = false → L = none)
    -- (U8 v2) the storage's names kept, and raft's certified terms of what is handed out
    (Hsn' : rs'.sn = rs.sn) (X : List EntryM) (HX : dlvAfter rs.delivered ce L = rs.delivered ++ X)
    (Hbp : rs'.bpend = rs.bpend := by rfl) :
    ⊢ dlvKeysAt (GF := GF) γ.sn rs.delivered.length X -∗ runCfg γ rs ==∗
      runCfg γ rs' ∗ monoListLbOwn γ.dlm (dlvAfter rs.delivered ce L) ∗
      dlvKeys γ.sn (dlvAfter rs.delivered ce L) := by
  iintro #HX' Hcfg
  iunfold runCfg at Hcfg
  icases Hcfg with ⟨%Hm0, Hdlm, #Hdk, %ca_r, Hcap_r, Hcam, %Hinv, #Hinv2, %Hbpc⟩
  obtain ⟨Hmd, Hflw, -, Hsnm⟩ := Hm0
  ihave #Hdk : dlvKeys γ.sn rs.delivered $$ [Hdk]
  · iExactEq Hdk; rw [rsDlv_none Hsl0]
  rw [rsDlv_none Hsl0]
  rw [rsDlv_none Hsl0] at Hinv
  have Hext : rs.delivered <+: dlvAfter rs.delivered ce L := by
    cases L with
    | none => exact List.prefix_append _ _
    | some l => exact (HL l rfl).2
  imod monoListAuthOwn_update (dlvAfter rs.delivered ce L) Hext $$ Hdlm with ⟨Hdlm, #Hlb⟩
  ihave #Hdk' : dlvKeys γ.sn (dlvAfter rs.delivered ce L) $$ []
  · rw [HX]; iapply (dlvKeysAt_app γ.sn 0 rs.delivered X).2
    rw [Nat.zero_add]; iframe Hdk HX'
  imodintro
  iframe Hlb Hdk'
  have Hrs' : rsDlv rs' = dlvAfter rs.delivered ce L := by
    unfold rsDlv
    rw [Hsl]
    cases L with
    | none => exact Hd
    | some l => rfl
  iunfold runCfg
  rw [Hrs', Hd, Hm, Hc, Hca, Hsl, Hbp]
  iframe Hdlm Hdk'
  isplitr
  · ipureintro
    refine ⟨Hmd, by rw [Hfw]; exact Hflw, ?_, by rw [Hsn']; exact Hsnm⟩
    intro l hl
    obtain ⟨rfl, Hp⟩ := HL l hl
    simpa using Hp
  iexists ca_r
  iframe Hcap_r Hcam
  isplitr
  · ipureintro
    exact ⟨Hinv.1, fun h => Nat.le_trans (Hinv.2 h) Hext.length_le⟩
  isplitl []
  -- (2026-11-24, option D) ahead of `run`'s index only within the committed log handed out
  · by_cases hgap : rs.capplied < ca_r
    · iapply cfgKeepIn_prefix γ.raft γ.mode Hext (Hinv.2 hgap)
      iexact Hinv2
    · iapply cfgKeepIn_le _ _ _ _ (by omega)
  ipureintro; exact Hbpc

/-- (D22 S-d4) What `runCfg` says of snapshots: none pending or lent at a node that takes none,
and one that takes them is outside the no-snapshot mode (until 2026-10-28, stage U3d, also in the
static mode). (Until D22 S-d4
`runCfg_psnap`/`runCfg_slent`: none at all.) -/
theorem runCfg_snap (γ : NodeNames) (rs : RNState) :
    ⊢ runCfg (GF := GF) γ rs -∗
      -- (raft-final, 2026-10-29, U9: until then also no snapshot at a node that takes none,
      -- `NodeNames.snapIn`)
      ⌜rs.mode = γ.mode⌝ ∗
      runCfg γ rs := by
  iintro Hcfg
  iunfold runCfg at Hcfg
  icases Hcfg with ⟨%Hm0, Hdlm, Hrest⟩
  isplitr
  · ipureintro; exact Hm0.1
  iunfold runCfg
  iframe Hdlm Hrest
  ipureintro; exact Hm0

/-- The `advancec` arm, before `Advance` (2026-11-24, option D of `notes/raft-restart-confpoint.md`):
the driver's view moved at the rendezvous to at least the committed log handed out (`ca_d`, a lower
bound of the index), and `runCfg` keeping the configuration from `run`'s index to the view's, A1 at the
`RawNode` (until then from the driver's skipped entries). -/
theorem runCfg_a1 (γ : NodeNames) (rs : RNState) (ca_d : Nat) (hsl : rs.slent = none)
    (HA : rs.mode.isDyn = true → rs.delivered.length ≤ ca_d) :
    ⊢ runCfg (GF := GF) γ rs -∗ monoNatLbOwn γ.cam ca_d -∗
      cfgKeepIn γ.raft rs.mode rs.delivered rs.capplied rs.delivered.length rs.cfg ∗
      runCfg γ rs := by
  iintro Hcfg #Hlb
  iunfold runCfg at Hcfg
  icases Hcfg with ⟨%Hm0, Hdlm, #Hdk, %ca_r, Hcap_r, Hcam, %Hinv, #Hinv2, %Hbpc⟩
  ihave %Hle := monoNatLbOwn_valid _ _ _ _ $$ Hcam Hlb
  isplitr
  · cases hd : rs.mode.isDyn with
    | false => iapply cfgKeepIn_static γ.raft hd
    | true =>
      have h1 := HA hd
      have h2 := Hle.2
      rw [rsDlv_none hsl] at Hinv
      rcases Nat.eq_or_lt_of_le Hinv.1 with h | h
      · iapply cfgKeepIn_le _ _ _ _ (by omega)
      · have e : rs.delivered.length = ca_r := by have := Hinv.2 h; omega
        iExactEq Hinv2
        rw [Hm0.1, rsDlv_none hsl, e]
  iunfold runCfg
  iframe Hdlm Hdk
  isplitr
  · ipureintro; exact Hm0
  iexists ca_r
  iframe Hcap_r Hcam Hinv2
  ipureintro; exact ⟨Hinv, Hbpc⟩

/-- (session bp7) The `advancec` arm, before `Advance`: a boot-pending node's committed log handed
out not past its configuration index (`RawNode.Advance.spec`'s boot premise): the driver's view, at
the index (`runCfg`), was not moved past it at the rendezvous (`advanceP`'s boot clause). -/
theorem runCfgR_bpend (γ : NodeNames) (rs : RNState) (ca_d : Nat)
    (HA : rs.slent = none → rs.mode.isDyn = true → rs.delivered.length ≤ ca_d) :
    ⊢ runCfgR (GF := GF) γ rs -∗ monoNatLbOwn γ.cam ca_d -∗
      ⌜rs.bpend = true → rs.slent = none → rs.delivered.length ≤ rs.capplied⌝ ∗ runCfgR γ rs := by
  iintro Hcfg #Hlb
  by_cases hc : rs.slent = none
  · ihave Hcfg := (runCfgR_of_runCfg (GF := GF) γ rs (.inl hc)).1 $$ Hcfg
    iunfold runCfg at Hcfg
    icases Hcfg with ⟨%Hm0, Hdlm, #Hdk, %ca_r, Hcap_r, Hcam, %Hinv, #Hinv2, %Hbpc⟩
    ihave %Hle := monoNatLbOwn_valid _ _ _ _ $$ Hcam Hlb
    isplitr
    · ipureintro
      intro hb _
      obtain ⟨hd, he, -⟩ := Hbpc hb
      have h1 := HA hc hd
      have h2 := Hle.2
      simp only at he
      omega
    iapply (runCfgR_of_runCfg (GF := GF) γ rs (.inl hc)).2
    iunfold runCfg
    iframe Hdlm Hdk
    isplitr
    · ipureintro; exact Hm0
    iexists ca_r
    iframe Hcap_r Hcam Hinv2
    ipureintro; exact ⟨Hinv, Hbpc⟩
  · iframe Hcfg
    ipureintro
    intro _ h
    exact absurd h hc

/-- (2026-10-28, stage U3d) The `advancec` arm, before `Advance`, from `run`'s side after the
rendezvous (`runCfgR`): A1 at the `RawNode` (`runCfg_a1`), after a `Ready` without a snapshot. -/
theorem runCfgR_a1 (γ : NodeNames) (rs : RNState) (ca_d : Nat)
    (HA : rs.slent = none → rs.mode.isDyn = true → rs.delivered.length ≤ ca_d) :
    ⊢ runCfgR (GF := GF) γ rs -∗ monoNatLbOwn γ.cam ca_d -∗
      -- (raft-final phase 2: the design's A1, as `RawNode.Advance.spec`'s `"#HA1"`; until then
      -- unguarded, from `runCfgLoan`'s A1 after a snapshot `Ready`)
      □ (⌜rs.slent = none⌝ -∗
        cfgKeepIn γ.raft rs.mode rs.delivered rs.capplied rs.delivered.length rs.cfg) ∗
      runCfgR γ rs := by
  iintro Hcfg #Hlb
  by_cases hc : rs.slent = none
  · ihave Hcfg := (runCfgR_of_runCfg (GF := GF) γ rs (.inl hc)).1 $$ Hcfg
    icases runCfg_a1 γ { rs with flw := false } ca_d hc (HA hc) $$ Hcfg Hlb with ⟨#HA1, Hcfg⟩
    ihave Hcfg := (runCfgR_of_runCfg (GF := GF) γ rs (.inl hc)).2 $$ Hcfg
    iframe Hcfg
    imodintro
    iintro -
    iexact HA1
  · iframe Hcfg
    imodintro
    iintro %h
    exact absurd h hc

/-- The `advancec` arm, after `Advance`: the configuration index moved up to the committed log
handed out, where the driver's view already is (2026-11-24, option D: the rendezvous moved it,
`ca_d`; until then the index moved over skipped entries, the view behind), not at all in the static
mode. (D22 S-d4, 2026-10-21) After a snapshot `Ready` the loan is returned and the committed log
handed out is the loan's (`advRS`), which the authority is already over (`rsDlv`); (2026-10-28, stage
U3d) dynamically the configuration the snapshot's, which the rendezvous already shared
(`runCfgLoan`). -/
theorem runCfg_advance (γ : NodeNames) (rs : RNState) (t : w64) (ca : Nat)
    (Hca : (rs.slent = none → rs.capplied ≤ ca ∧ ca ≤ max rs.capplied rs.delivered.length) ∧
      (∀ l, rs.slent = some l → rs.mode.isDyn = true → ca = l.dlv.length) ∧
      (rs.mode = .static → ca = rs.capplied))
    (Hcm : rs.slent = none → rs.mode.isDyn = true → ca = max rs.capplied rs.delivered.length)
    (ca_d : Nat) (HA : rs.slent = none → rs.mode.isDyn = true → rs.delivered.length ≤ ca_d) :
    ⊢ monoNatLbOwn (GF := GF) γ.cam ca_d -∗ runCfgR γ rs -∗ runCfg γ (advRS rs t ca) := by
  iintro #Hlb Hcfg
  cases hsl : rs.slent with
  | none =>
    ihave Hcfg := (runCfgR_of_runCfg (GF := GF) γ rs (.inl hsl)).1 $$ Hcfg
    iunfold runCfg at Hcfg
    icases Hcfg with ⟨%Hm0, Hdlm, #Hdk, %ca_r, Hcap_r, Hcam, %Hinv, #Hinv2, %Hbpc⟩
    ihave %Hle := monoNatLbOwn_valid _ _ _ _ $$ Hcam Hlb
    obtain ⟨Hmd, -, -, Hsnm⟩ := Hm0
    simp only [rsDlv, hsl] at Hmd Hsnm Hinv ⊢
    rw [advRS_none t ca hsl]
    have Hcases : ca = rs.capplied ∨ ca = ca_r := by
      cases hm : rs.mode with
      | static => exact .inl (Hca.2.2 hm)
      | dyn _ _ _ _ =>
        right
        have h1 := Hcm hsl (by rw [hm]; rfl)
        have h2 := HA hsl (by rw [hm]; rfl)
        have h3 := Hle.2
        have h4 := Hinv.1
        rcases Nat.eq_or_lt_of_le h4 with h | h
        · omega
        · have := Hinv.2 h; omega
    iunfold runCfg
    isplitr
    · ipureintro
      exact ⟨Hmd, rfl, fun l h => by simp [hsl] at h, Hsnm⟩
    isplitl [Hdlm]
    · iExactEq Hdlm; simp only [rsDlv, hsl]
    isplitr
    · iExactEq Hdk; simp only [rsDlv, hsl]
    iexists ca_r
    iframe Hcap_r Hcam
    simp only [rsDlv, hsl]
    rcases Hcases with h | h
    · rw [h]
      iframe Hinv2
      ipureintro; exact ⟨Hinv, Hbpc⟩
    · subst h
      isplitr
      · ipureintro; exact ⟨Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _)⟩
      isplitl []
      · iapply cfgKeepIn_le _ _ _ _ (Nat.le_refl _)
      ipureintro
      intro hb
      obtain ⟨hd, -, hv⟩ := Hbpc hb
      exact ⟨hd, rfl, hv⟩
  | some l =>
    have Hadv : advRS rs t ca =
        { rs with
          steps := [], term := t, capplied := ca, flw := false,
          slent := none, unpersisted := [], delivered := l.dlv,
          cfg := rs.mode.foldCfg l.decs l.dlv rs.cfg, bpend := false } := by
      unfold advRS; rw [hsl]
    rw [Hadv]
    cases hd : rs.mode.isDyn with
    | false =>
      -- statically the index and the configuration do not move
      ihave Hcfg := (runCfgR_of_runCfg (GF := GF) γ rs (.inr hd)).1 $$ Hcfg
      iunfold runCfg at Hcfg
      icases Hcfg with ⟨%Hm0, Hdlm, #Hdk, %ca_r, Hcap_r, Hcam, %Hinv, #Hinv2, -⟩
      obtain ⟨Hmd, -, -, Hsnm⟩ := Hm0
      simp only [rsDlv, hsl] at Hmd Hsnm Hinv
      have Hst : rs.mode = .static := by
        cases hm : rs.mode with
        | static => rfl
        | dyn _ _ _ _ => rw [hm] at hd; cases hd
      have Hca0 : ca = rs.capplied := Hca.2.2 Hst
      rw [show rs.mode.foldCfg l.decs l.dlv rs.cfg = rs.cfg by rw [Hst]; rfl]
      iunfold runCfg
      isplitr
      · ipureintro
        exact ⟨Hmd, rfl, fun l' h => by simp at h, Hsnm⟩
      isplitl [Hdlm]
      · iExactEq Hdlm; simp only [rsDlv, hsl]
      isplitr
      · iExactEq Hdk; simp only [rsDlv, hsl]
      iexists ca_r
      iframe Hcap_r Hcam
      simp only [rsDlv]
      rw [Hca0]
      isplitr
      · ipureintro; exact Hinv
      isplitl []
      · iapply cfgKeepIn_static γ.raft (by rw [← Hmd]; exact hd)
      ipureintro; intro h; cases h
    | true =>
      -- dynamically at the snapshot's index and configuration, which the rendezvous shared
      ihave Hcfg := (runCfgR_loan (GF := GF) γ rs l hsl hd).1 $$ Hcfg
      iunfold runCfgLoan at Hcfg
      icases Hcfg with ⟨%Hm, Hdlm, #Hdk, Hcap_r, Hcam⟩
      obtain ⟨Hmd, -, Hsnm⟩ := Hm
      have Hca0 : ca = l.dlv.length := Hca.2.1 l hsl hd
      iunfold runCfg
      isplitr
      · ipureintro
        exact ⟨Hmd, rfl, fun l' h => by simp at h, Hsnm⟩
      isplitl [Hdlm]
      · iExactEq Hdlm; simp only [rsDlv]
      isplitr
      · iExactEq Hdk; simp only [rsDlv]
      iexists l.dlv.length
      iframe Hcap_r Hcam
      simp only [rsDlv]
      rw [Hca0]
      isplitr
      · ipureintro; exact ⟨Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _)⟩
      isplitl []
      · iapply cfgKeepIn_le _ _ _ _ (Nat.le_refl _)
      ipureintro; intro h; cases h

end cfgshare

end EtcdGrove
end Perennial
