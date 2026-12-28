-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/raft__Step.lean` (etc/copy-part.py; rerun it, do not edit).
/- Port of election_proof/proof_raft__Step.v.

The per-message-type lemmas are **proof structure, not specification**. `Step` is one
Go function and therefore has exactly one spec, in `Spec/raft__Step.lean`; giving each
branch its own spec would put several Hoare triples for `r.Step` in several files,
which is the thing this layout exists to prevent. The branches live in modules of their
own (`Proof/raft__Step/`, Rocq `proof_raft__Step_helpers/`), so that they check in
parallel; only this module (and the modules of that directory) may import them.

**The replication branches (2026-10-02).** `MsgProp` is `raft__Step/MsgProp.lean`;
`MsgApp`, `MsgHeartbeat`, `MsgAppResp`, `MsgHeartbeatResp` and `MsgBeat` were written in
parallel against statements fixed in advance, so this file's dispatch for each of them is
a lemma (`dispatch_App`, ...), and `raft.Step.wp_proof` applies it. The ghost-side work
-- deriving each branch's protocol premises from `ownRaftGhost` and `isMessage`, and
taking `ownRaftGhost_step` with the branch's `recv` -- is in those lemmas.

Lean notes:
* The callee specs (Rocq `STEP_POSTULATES`) are bundled as `raft.Step.Postulates`
  (`raft__Step/Base.lean`, with `stepPost`, `StepProof.ghost_step_recv`,
  `StepProof.finish_branch`, `StepProof.finish_branch0` and the `w32_ne` macro). The
  fourteen branch lemmas `StepProof.wp_Step_<Msg>` are in `raft__Step/<Msg>.lean`, one
  module per Rocq file of `proof_raft__Step_helpers/` (names kept: `MsgVote_gt`,
  `repl_lemmas`, ...).
* The proof works at `HeapGS HasLC.hasLC GF` with `[AllG GF]`, as the spec does.
* Rocq's dispatch lemmas take the branch lemma as a hypothesis `HB`; here they take the
  postulates `P` and call the imported branch lemma.

raft v3.7 (2026-10-15, stage R4 phase 3): the message is a pointer `ml` with `"Hmsg_in" ∷ msgIn ml
(if MsgProp then 1 else □) ⟨m, ents, sn, ctx, rs⟩`, which every branch takes whole (the old
`Entries`/`Context` points-tos and the `Entries` capacity are its parts); the `MsgSnap` premise is
pure (`sn = some sv`, `scfg = sv...lists`). The getter specs and `MessageType.Enum` are extra
hypotheses of `raft.Step.wp_proof`, bundled as `raft.Step.ReplPbPostulates` (`ReplLemmas.lean`,
the replication branches') and `raft.Step.PbPostulates` (`ElectionLemmas.lean`, the election
branches').
-/
module

public import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.Facts
public import RaftNoAx.Proof.go_etcd_io.raft.v3.raft__Step.MsgHup
public import RaftNoAx.Proof.go_etcd_io.raft.v3.raft__Step.MsgVote
public import RaftNoAx.Proof.go_etcd_io.raft.v3.raft__Step.MsgVoteResp
public import RaftNoAx.Proof.go_etcd_io.raft.v3.raft__Step.VoteWin
public import RaftNoAx.Proof.go_etcd_io.raft.v3.raft__Step.MsgProp
public import RaftNoAx.Proof.go_etcd_io.raft.v3.raft__Step.MsgApp
public import RaftNoAx.Proof.go_etcd_io.raft.v3.raft__Step.MsgHeartbeat
public import RaftNoAx.Proof.go_etcd_io.raft.v3.raft__Step.MsgAppResp
public import RaftNoAx.Proof.go_etcd_io.raft.v3.raft__Step.AppRespMid
public import RaftNoAx.Proof.go_etcd_io.raft.v3.raft__Step.MsgHeartbeatResp
public import RaftNoAx.Proof.go_etcd_io.raft.v3.raft__Step.MsgBeat
public import RaftNoAx.Proof.go_etcd_io.raft.v3.raft__Step.MsgCheckQuorum
public import RaftNoAx.Proof.go_etcd_io.raft.v3.raft__Step.MsgSnap
public import RaftNoAx.Proof.go_etcd_io.raft.v3.raft__Step.MsgPreVote
public import RaftNoAx.Proof.go_etcd_io.raft.v3.raft__Step.MsgPreVoteResp
public import RaftNoAx.Proof.go_etcd_io.raft.v3.raft__Step.MsgStorageAppendResp
public import RaftNoAx.Proof.go_etcd_io.raft.v3.raft__Step.MsgStorageApplyResp
public import RaftNoAx.Proof.go_etcd_io.raft.v3.raft__Step.MsgReadIndex
public import RaftNoAx.Proof.go_etcd_io.raft.v3.raft__Step.MsgReadIndexResp
public import RaftNoAx.Proof.go_etcd_io.raft.v3.raft__Step.MsgRest
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedUntraced
public import RaftNoAx.Proof.go_etcd_io.raft.v3.LemmasXt
public import RaftNoAx.Proof.go_etcd_io.raft.v3.AkFrame

@[expose] public section

-- Build speed: the unused-variables linter cost 0.5s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
open StepProof

set_option hygiene false in
/-- `RespStep` for a type that is none of the three responses (2026-10-10): by `Hty`. -/
local macro "resp_other" : tactic =>
  `(tactic| exact RespStep.of_type (by rw [Hty]; w32_ne) (by rw [Hty]; w32_ne)
    (by rw [Hty]; w32_ne))

set_option hygiene false in
/-- (2026-11-11, slice 30c) The closing wand's `AckEnd` for a type other than the storage
acknowledgements, by the branch's type hypothesis. -/
local macro "ack_ty" : tactic =>
  `(tactic| exact fun _ => Perennial.EtcdGrove.AckEnd.of_ty (fun h => by
    unfold Perennial.EtcdGrove.AckTy at h
    first
    | exact h.elim HtyA HtyB
    | (rcases h with h | h <;>
        (first | rw [Hty] at h | rw [HtyX] at h) <;>
        exact absurd h (by w32_ne))
    | (rcases h with h | h <;> rcases HtyL with h' | h' | h' <;> rw [h'] at h <;>
        exact absurd h (by w32_ne))))

set_option hygiene false in
/-- (#33 parity B1 (ii)) The branch's type is not `ty` (`MsgPreVote`, `MsgTransferLeader`): by its
type hypothesis, or by an earlier dispatch test's negation in the context. -/
local macro "close_ty_ne" : tactic =>
  `(tactic| first
    | assumption
    | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne)
    | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne))

set_option hygiene false in
/-- (Q8 stage 1 slice 13) The closing wand's `StepEnd` for a type it says nothing of (`StepEndTy`),
by the branch's type hypothesis. -/
local macro "not_end_ty" : tactic =>
  `(tactic| (intro h; unfold Perennial.EtcdGrove.StepEndTy at h; first
    | (rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        (first | rw [Hty] at h | rw [HtyA] at h | rw [HtyB] at h | rw [HtyX] at h) <;>
        exact absurd h (by w32_ne))))

set_option hygiene false in
/-- (#33 parity B1 (ii)) The closing wand's `StepEnd` from the branch's `StepEndG` (`Hend`): the
pre-vote and transfer fields by the type. -/
local macro "end_mk" : tactic =>
  `(tactic| exact ⟨fun h _ => Hend (.inl h), fun h => absurd h (by close_ty_ne), fun _ h => absurd h (by close_ty_ne),
    fun h => absurd h (by first | exact Hnx | exact Perennial.EtcdGrove.XtRec.of_ne (by close_ty_ne)),
    fun _ h => absurd h (by close_ty_ne)⟩)

set_option hygiene false in
/-- (antithesis parity B1, option (b)) `"%Hxwframe"` at a branch of a type other than the transfer
request and the append response: vacuous, by the branch's type hypothesis. -/
local macro "xwf_ne" : tactic =>
  `(tactic| exact fun h => h.elim
    (fun h => absurd h (by first | close_ty_ne | (rw [Hns]; w32_ne) | (rw [HtyApp]; w32_ne)))
    (fun h => absurd h.1 (by first | close_ty_ne | (rw [Hns]; w32_ne) | (rw [HtyApp]; w32_ne))))

set_option hygiene false in
/-- The closing wand's `StepEnd` for a type it says nothing of. -/
local macro "end_ty" : tactic =>
  `(tactic| exact ⟨fun h _ => absurd h (by not_end_ty), fun h => absurd h (by close_ty_ne),
    fun _ h => absurd h (by close_ty_ne), fun h => absurd h (Perennial.EtcdGrove.XtRec.of_ne (by close_ty_ne)),
    fun _ h => absurd h (by close_ty_ne)⟩)

section dispatch
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-! ### The dispatch for the branches written elsewhere

Each proves `Step`'s spec for one message type from its branch lemma. The branch
lemmas' statements are their own (2026-10-02). `MsgApp` and `MsgHeartbeat` also take
`FollowerVotesOk` (`Protocol/Model.lean`), and one guard each (marked GUARD, also in the
branch statements): the protocol fact behind the conflict premise
(`app_no_conflict_below_commit`) and the commit premise (`heartbeat_commit_le_last`)
holds only for a message no older than the receiver's term -- a stale `MsgApp` from a
deposed leader can conflict below the commit index -- and a stale message never reaches
`maybeAppend`/`commitTo` (`Step`'s preamble drops it), so the branch lemma needs the
premise only under `uint.Z s.term ≤ uint.Z m.Term`. -/

private theorem dispatch_App {nc : Bool} (P : raft.Step.Postulates (GF := GF) (hG := hG))
    (Q : raft.Step.ReplPbPostulates (GF := GF) (hG := hG))
    (γ : RaftNames) (c : CfgM) (r : Loc) (id : w64) (s : NState)
    (ml : Loc) (m : MessageM) (ents : List EntryM) (sn : Option SnapshotM) (ctx : List w8)
    (rs : List Loc) (Φ : val → IProp GF) (R : StepG GF) (Gout : NState → IProp GF)
    (md : GMode) (Hdh : ∀ s', DynHypFor md c m s s') (Hwf : NStateWf s) (Hty : m.Type' = MsgApp)
    (Hm : m.To' = id ∧ m.Term' ≠ W64 0 ∧ m.From' ≠ W64 0 ∧ m.From' ≠ id) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 -∗
      ownRaftPhysCV c c.voters r id s -∗
      ownRaftGhost γ id (toPState s) md.isDyn -∗ ghostRest γ md c id s -∗
      msgInC s.gh.sn.sz ml DFrac.discard ⟨m, ents, sn, ctx, rs⟩ -∗
      isMessage γ (absMsg .app m ents) -∗
      -- (2026-12-01, T2 phase 4b) its F3 (`raft.Step`'s `"#Hf3"`)
      msgF3 γ (absMsg .app m ents) -∗
      R.G -∗ stepGates c r id s m ents sn ctx rs (ghostIn γ md c id s R) nc -∗
      stepClose γ md c id m ents ctx s R Gout -∗
      ▷ stepPostT γ md c r id s m (AppTrunc m ents s) Gout Φ -∗
      WP (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"Step")) (Val #ml))
        {{ v, ncfupd ⊤ ⊤ (Φ v) }} := by
  obtain ⟨Hto, Hterm, Hfnz, Hfid⟩ := Hm
  iintro #Hinit Hphys Hghost Hrest Hmsg #Hm #Hf3 HG Hgates Hclose HΦ
  -- `maybeAppend`'s batch facts: carried by the message
  ihave %Hbatch := app_recv_wf γ id (toPState s) (absMsg .app m ents) rfl Hto $$ Hghost Hm
  obtain ⟨Hpwf, Hnw⟩ := Hbatch
  -- the conflict fact: the protocol's, for a message no older than us
  have Hconf_lem : ⊢ ownRaftGhost (GF := GF) γ id (toPState s) md.isDyn -∗
      isMessage γ (absMsg .app m ents) -∗
      ⌜uint.Z s.term ≤ uint.Z m.Term' →
       uint.Z s.logst.committed ≤ uint.Z m.Index' →
       PlogMatches s.logst.prev (s.logst.sents ++ s.logst.uents)
         (entryID.mk m.LogTerm' m.Index') →
       plogFindConflict s.logst.prev (s.logst.sents ++ s.logst.uents) ents = W64 0 ∨
       uint.Z s.logst.committed <
         uint.Z (plogFindConflict s.logst.prev (s.logst.sents ++ s.logst.uents) ents)⌝ := by
    iintro Hg #Hm
    by_cases hc : uint.Z s.term ≤ uint.Z m.Term' ∧ uint.Z s.logst.committed ≤ uint.Z m.Index'
    · ihave %Hc := app_no_conflict_below_commit γ id (toPState s) (absMsg .app m ents) rfl Hto
        hc.1 hc.2 $$ Hg Hm
      ipureintro
      exact fun _ _ => Hc
    · ipureintro
      exact fun h1 h2 => absurd ⟨h1, h2⟩ hc
  ihave %Hconf := Hconf_lem $$ Hghost Hm
  -- a follower's tally is empty: the code's `r.lead = m.From` and the model's
  -- `padoptLeader` agree
  ihave %Hfv0 := ownRaftGhost_follower_votes γ id (toPState s) $$ Hghost
  have Hfv : s.role = .follower → s.votes = ∅ := followerVotesOk_phys s Hfv0
  ihave HG := gate_open γ md c id s R $$ Hghost Hrest HG
  wp_apply (wp_Step_MsgApp P Q c r id s ml m sn ctx rs ents (ghostIn γ md c id s R) Hty Hto Hterm Hfnz Hfid Hwf Hpwf Hnw
      Hconf Hfv) $$ [$Hphys $Hmsg $HG $Hgates] as %err %s' ⟨Hphys, %Hend, %Hwf', %Hst, %Herr, %Hfr, %Htm, %Htr, HGo⟩
  obtain ⟨recv, Hrecv, Hstep⟩ := Hst
  unfold ncfupd
  iintro Hnc
  imod gate_close γ md c id m ents ctx s R Gout s' (plogLastIndexZ (toPState s).base (toPState s).log) recv (fun _ => Hstep) (by end_mk) (by first | (rw [Hty]; w32_ne) | exact Hty | exact HnP) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne)) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne) | exact Hn.2.1 | exact HnA) (by ack_ty) $$ Hclose HGo with ⟨Hghost, Hrest, HGq, %Hot⟩
  iapply finish_branchT γ md c r id s s' m _ recv err Gout Φ (AppTrunc m ents s) Htr (Hot := Hot) (Hdh s') Hwf'
    Hrecv Hstep (fun _ => Hfr) (fun _ => Htm) (by resp_other) Hfr.nsst $$ Hnc Hm Hf3 Hghost Hrest Hphys
    [] HGq HΦ
  ileft; ipureintro; exact Herr

/-- A leader of the message's term is its sender: a heartbeat or a snapshot of the
receiver's own term cannot reach a leader (`isLeader_unique`). -/
private theorem not_leader_of_msg (γ : RaftNames) (id : w64) (s : NState)
    (m : MessageM) (Hfid : m.From' ≠ id) {md : Bool} :
    ⊢ ownRaftGhost (GF := GF) γ id (toPState s) md -∗ isLeader γ m.From' m.Term' -∗
      ⌜m.Term' = s.term → s.role ≠ .leader⌝ := by
  iintro Hg #Hl2
  by_cases Hnl : m.Term' = s.term ∧ s.role = .leader
  · obtain ⟨Heq, Hr⟩ := Hnl
    ihave #Hl1 := ownRaftGhost_isLeader γ id (toPState s)
      (by rw [toPState_role, Hr]; rfl) $$ Hg
    rw [show m.Term' = (toPState s).term by rw [Heq]; rfl]
    ihave %Hid := isLeader_unique γ id m.From' (toPState s).term $$ Hl1 Hl2
    exfalso; exact Hfid Hid.symm
  · ipureintro
    exact fun Heq Hr => Hnl ⟨Heq, Hr⟩

/-- A heartbeat is the sender's as a leader of its term (`isMessage`). -/
private theorem isMessage_heartbeat_isLeader (γ : RaftNames) (m : MessageM)
    (ents : List EntryM) (ctx : List w8 := []) :
    isMessage (GF := GF) γ (absMsg .heartbeat m ents ctx) ⊢ isLeader γ m.From' m.Term' := by
  unfold isMessage absMsg absMsgFrom
  iintro ⟨H, -⟩
  iexact H

/-- The same, for a snapshot. -/
private theorem isMessage_snap_isLeader (γ : RaftNames) (m : MessageM)
    (sv : SnapshotM) (voters : CSLists) :
    isMessage (GF := GF) γ (absSnap m sv voters) ⊢ isLeader γ m.From' m.Term' := by
  unfold isMessage absSnap absSnapFrom
  iintro ⟨H, -⟩
  iexact H

private theorem dispatch_Heartbeat {nc : Bool} (P : raft.Step.Postulates (GF := GF) (hG := hG))
    (Q : raft.Step.ReplPbPostulates (GF := GF) (hG := hG))
    (γ : RaftNames) (c : CfgM) (r : Loc) (id : w64) (s : NState)
    (ml : Loc) (m : MessageM) (ents : List EntryM) (sn : Option SnapshotM) (ctx : List w8)
    (rs : List Loc) (Φ : val → IProp GF) (R : StepG GF) (Gout : NState → IProp GF)
    (md : GMode) (Hdh : ∀ s', DynHypFor md c m s s') (Hwf : NStateWf s)
    (Hty : m.Type' = MsgHeartbeat)
    (Hm : m.To' = id ∧ m.Term' ≠ W64 0 ∧ m.From' ≠ W64 0 ∧ m.From' ≠ id) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 -∗
      ownRaftPhysCV c c.voters r id s -∗
      ownRaftGhost γ id (toPState s) md.isDyn -∗ ghostRest γ md c id s -∗
      msgInC s.gh.sn.sz ml DFrac.discard ⟨m, ents, sn, ctx, rs⟩ -∗
      isMessage γ (absMsg .heartbeat m ents ctx) -∗
      R.G -∗ stepGates c r id s m ents sn ctx rs (ghostIn γ md c id s R) nc -∗
      stepClose γ md c id m ents ctx s R Gout -∗
      ▷ stepPost γ md c r id s m Gout Φ -∗
      WP (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"Step")) (Val #ml))
        {{ v, ncfupd ⊤ ⊤ (Φ v) }} := by
  obtain ⟨Hto, Hterm, Hfnz, Hfid⟩ := Hm
  iintro #Hinit Hphys Hghost Hrest Hmsg #Hmc HG Hgates Hclose HΦ
  have Hcl_lem : ⊢ notCrashed -∗ ownRaftGhost (GF := GF) γ id (toPState s) md.isDyn -∗
      isMessage γ (absMsg .heartbeat m ents ctx) ={⊤}=∗
      notCrashed ∗ ownRaftGhost (GF := GF) γ id (toPState s) md.isDyn ∗
      ⌜uint.Z s.term ≤ uint.Z m.Term' →
       uint.Z m.Commit' ≤ plogLastIndexZ s.logst.prev (s.logst.sents ++ s.logst.uents)⌝ := by
    iintro Hnc Hg #Hm
    by_cases Hle : uint.Z s.term ≤ uint.Z m.Term'
    · -- a leader receiving a heartbeat of its own term: the sender is a second leader
      -- of the term, which `isLeader_unique` excludes
      ihave #Hl2 := isMessage_heartbeat_isLeader γ m ents ctx $$ Hm
      ihave %Hnl := not_leader_of_msg γ id s m Hfid $$ Hg Hl2
      imod heartbeat_commit_le_last ⊤ γ id (toPState s) (absMsg .heartbeat m ents ctx)
        CoPset.subseteq_top CoPset.subseteq_top rfl Hto Hle (fun Heq Hr => Hnl Heq ((proleRole_leader _).1 Hr))
        $$ Hnc Hg Hm with ⟨Hnc, Hg, %Hc⟩
      imodintro
      iframe Hnc Hg
      ipureintro
      exact fun _ => Hc
    · imodintro
      iframe Hnc Hg
      ipureintro
      exact fun h => absurd h Hle
  -- (2026-11-21) with the generation running, before the step
  iapply wp_ncfupd (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"Step")) (Val #ml)) _ rfl
  unfold ncfupd
  iintro Hnc
  imod Hcl_lem $$ Hnc Hghost Hmc with ⟨Hnc, Hghost, %Hcl⟩
  imodintro
  iframe Hnc
  ihave %Hfv0 := ownRaftGhost_follower_votes γ id (toPState s) $$ Hghost
  have Hfv : s.role = .follower → s.votes = ∅ := followerVotesOk_phys s Hfv0
  ihave HG := gate_open γ md c id s R $$ Hghost Hrest HG
  wp_apply (wp_Step_MsgHeartbeat P Q c r id s ml m sn ctx rs ents (ghostIn γ md c id s R) Hty Hto Hterm Hfnz Hfid Hwf Hcl Hfv)
    $$ [$Hphys $Hmsg $HG $Hgates] as %err %s' ⟨Hphys, %Hend, %Hwf', %Hst, %Herr, %Hfr, %Htm, HGo⟩
  obtain ⟨recv, Hrecv, Hstep⟩ := Hst
  try unfold ncfupd
  iintro Hnc
  imod gate_close γ md c id m ents ctx s R Gout s' (plogLastIndexZ (toPState s).base (toPState s).log) recv (fun _ => Hstep) (by end_mk) (by first | (rw [Hty]; w32_ne) | exact Hty | exact HnP) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne)) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne) | exact Hn.2.1 | exact HnA) (by ack_ty) $$ Hclose HGo with ⟨Hghost, Hrest, HGq, %Hot⟩
  iapply finish_branch γ md c r id s s' m _ recv err Gout Φ (Hot := Hot) (Hdh s') Hwf' Hrecv Hstep
    (fun _ => Hfr) (fun _ => Htm) (by resp_other) Hfr.nsst $$ Hnc Hmc Hghost Hrest Hphys
    [] HGq HΦ
  ileft; ipureintro; exact Herr

private theorem dispatch_AppResp {nc : Bool} (P : raft.Step.Postulates (GF := GF) (hG := hG))
    (Q : raft.Step.ReplPbPostulates (GF := GF) (hG := hG))
    (γ : RaftNames) (c : CfgM) (r : Loc) (id : w64) (s : NState)
    (ml : Loc) (m : MessageM) (ents : List EntryM) (sn : Option SnapshotM) (ctx : List w8)
    (rs : List Loc) (Φ : val → IProp GF) (R : StepG GF) (Gout : NState → IProp GF)
    (md : GMode) (Hdh : ∀ s', DynHypFor md c m s s') (Hwf : NStateWf s)
    (Hty : m.Type' = MsgAppResp)
    (Hm : m.To' = id ∧ m.Term' ≠ W64 0 ∧ m.From' ≠ W64 0 ∧ (m.Reject' = true → m.From' ≠ id))
    (Hnsb : s.gh.ns = true → γ.reNoSnap = true)
    -- (2026-11-12, trace-check implementation step 3) `raft.Step.spec`'s premise
    (Hltr : m.Type' = MsgAppResp → s.gh.tr ≠ none → s.lt = W64 0)
    -- (antithesis parity B1, option (b)) not an append response `Step` records first (`XtRec`)
    (Hnx : ¬ XtRec id m s)
    -- (2026-12-13, W02 `hBF` stage 3) `raft.Step.spec`'s `PeRec`
    (Hpe : PeRec id m s) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 -∗
      ownRaftPhysCV c c.voters r id s -∗
      ownRaftGhost γ id (toPState s) md.isDyn -∗ ghostRest γ md c id s -∗
      msgIn ml DFrac.discard ⟨m, ents, sn, ctx, rs⟩ -∗
      isMessage γ (absMsg .appResp m ents) -∗
      R.G -∗ stepGates c r id s m ents sn ctx rs (ghostIn γ md c id s R) nc -∗
      stepClose γ md c id m ents ctx s R Gout -∗
      ▷ stepPost γ md c r id s m Gout Φ -∗
      WP (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"Step")) (Val #ml))
        {{ v, ncfupd ⊤ ⊤ (Φ v) }} := by
  obtain ⟨Hto, Hterm, Hfnz, Hrej⟩ := Hm
  iintro #Hinit Hphys Hghost Hrest Hmsg #Hm HG Hgates Hclose HΦ
  -- (2026-10-13) the read-only facts a commit's release needs, from the ghost state
  have Hlrd_lem : ⊢ ownRaftGhost (GF := GF) γ id (toPState s) md.isDyn -∗
      ⌜s.role = .leader → RdOk c.voters s.rd ∧ s.term ≠ W64 0⌝ := by
    iintro Hg
    by_cases hl : s.role = .leader
    · ihave %H1 := ghost_rdOk γ id s hl c.voters $$ Hg
      ipureintro; intro _; exact H1
    · ipureintro; exact fun h => absurd h hl
  ihave %Hlrd := Hlrd_lem $$ Hghost
  -- (2026-10-16, stage R8a, D11) an accepted acknowledgement of the leader's term is within its
  -- log: the message's ghost witness (`ackIn`, `isMessage_appResp_ackIn`) at the leader
  -- (`ownRaftGhost_ackIn_le`), in `logLast` through `lastIndex() + 1` not wrapping
  icases ownRaftPhysC_prvals_ok c r id s $$ Hphys with ⟨-, %Hnw, Hphys⟩
  have Hack_lem : ⊢ ownRaftGhost (GF := GF) γ id (toPState s) md.isDyn -∗
      isMessage γ (absMsg .appResp m ents) -∗
      ⌜s.role = .leader → m.Term' = s.term →
        (m.Reject' = false → uint.Z m.Index' ≤ uint.Z (logLast s.logst)) ∧
        (m.Reject' = true → s.gh.ns = true →
          2 ≤ uint.Z m.Index' ∧ 1 ≤ uint.Z m.RejectHint' ∧ uint.Z m.RejectHint' ≤ uint.Z m.Index' ∧
          (∀ t0, plogTermAt s.logst.prev (s.logst.sents ++ s.logst.uents) (W64 1) = some t0 →
            uint.Z t0 ≤ 1))⌝ ∗
      ownRaftGhost γ id (toPState s) md.isDyn := by
    iintro Hg #Hmsg
    -- (2026-10-19, D21 M3) a rejection in the no-snapshot mode: the message's clause
    -- (`isMessage_appResp_rej_inv`), and the leader's term at `1` (`ownRaftGhost_term1`)
    icases ownRaftGhost_term1 γ id (toPState s) $$ Hg with ⟨%Ht1, Hg⟩
    ihave %Hrejp : ⌜m.Reject' = true → s.gh.ns = true →
        2 ≤ uint.Z m.Index' ∧ 1 ≤ uint.Z m.RejectHint' ∧ uint.Z m.RejectHint' ≤ uint.Z m.Index' ∧
        (∀ t0, plogTermAt s.logst.prev (s.logst.sents ++ s.logst.uents) (W64 1) = some t0 →
          uint.Z t0 ≤ 1)⌝ $$ []
    · by_cases hrj : m.Reject' = true
      · icases isMessage_appResp_rej_inv γ (absMsg .appResp m ents) rfl hrj $$ Hmsg with %Hc
        ipureintro
        intro _ hns
        have Hne := RaftNames.noSnap_boot (Hnsb hns)
        obtain ⟨h1, h2, h3⟩ := Hc (Hnsb hns)
        have Hbl := List.length_pos_iff.mpr Hne
        exact ⟨by simp only [absMsg, absMsgFrom] at h1; omega, h2, h3, Ht1 Hne⟩
      · ipureintro; intro h; exact absurd h hrj
    by_cases hl : s.role = .leader
    rotate_left
    · iframe Hg; ipureintro; exact fun h => absurd h hl
    by_cases ht : m.Term' = s.term
    rotate_left
    · iframe Hg; ipureintro; exact fun _ h => absurd h ht
    by_cases hr : m.Reject' = false
    rotate_left
    · iframe Hg; ipureintro; exact fun _ _ => ⟨fun h => absurd h hr, Hrejp⟩
    ihave #Hai := isMessage_appResp_ackIn γ (absMsg .appResp m ents) rfl hr $$ Hmsg
    ihave Hai' := ackIn_cast γ (show (absMsg .appResp m ents).term = (toPState s).term from ht)
      (show (absMsg .appResp m ents).index = m.Index' from rfl) $$ Hai
    icases ownRaftGhost_ackIn_le γ id (toPState s) m.Index'
        (by rw [toPState_role, proleRole_leader]; exact hl) $$ Hg Hai' with ⟨%H, Hg⟩
    iframe Hg
    ipureintro
    intro _ _
    refine ⟨fun _ => ?_, Hrejp⟩
    rw [Hnw.logLast_Z]
    simp only [toPState, plogLastIndexZ, List.length_append] at H
    push_cast at H
    omega
  icases Hack_lem $$ Hghost Hm with ⟨%Hack, Hghost⟩
  -- (2026-11-11, slice 28c) the tracker's peers within the configuration and the dynamic mode's facts at
  -- `s`, for a close past `maybeCommit`
  icases ownRaftPhysC_dom c r id s $$ Hphys with ⟨%Hpc0, Hphys⟩
  icases ghostRest_dynFacts γ md c id s $$ Hrest with ⟨%Hdyn0, Hrest⟩
  -- (option (b)) no transferee, or a response from the node itself: `stepLeader`'s timeout premise
  -- is vacuous (`From ≠ 0`; the transferee is not the node, `ownRaftPhysC_lt_ne`)
  icases ownRaftPhysC_lt_ne c r id s $$ Hphys with ⟨%Hltid, Hphys⟩
  have Hxta : s.role = .leader → m.Term' = s.term → m.Reject' = false → m.From' = s.lt →
      m.Index' = logLast s.logst → (s.gh.xt !! (m.From', s.term)).isSome := by
    intro _ _ _ hft _
    exfalso
    by_cases hlt : s.lt = W64 0
    · exact Hfnz (hft.trans hlt)
    · have htr : s.gh.tr = none := by
        cases h : s.gh.tr with
        | none => rfl
        | some _ => exact absurd (Hltr Hty (by rw [h]; simp)) hlt
      exact Hnx ⟨Hty, fun h => Hltid (hft.symm.trans h), .inl ⟨hlt, htr⟩⟩
  ihave HG := gate_open γ md c id s R $$ Hghost Hrest HG
  -- (2026-11-30, #66 tier 2, T2 stage 2) not at a leader (`XtRec`): `stepLeader`'s record premise vacuous
  have Hak : s.role = .leader → m.Term' = s.term → m.From' ≠ id → (m.Reject' = true ∨ m.Index' ≠ W64 0) →
      (s.gh.ak !! (m.From', s.term)).isSome := fun hl ht hfi _ => absurd ⟨Hty, hfi, .inr ⟨hl, ht⟩⟩ Hnx
  wp_apply (wp_Step_MsgAppResp P Q c r id s ml m sn ctx rs ents (ghostIn γ md c id s R) Hlrd Hack Hltr Hxta Hak Hpe Hty Hto Hterm Hfnz Hrej Hwf)
    $$ [$Hphys $Hmsg $HG $Hgates] as %err %s' ⟨Hphys, %Hend, %Hwf', %Hst, %Herr, %Hresp, %Hfr, %Htm, HGo⟩
  obtain ⟨recv, Hrecv, Hstep⟩ := Hst
  -- (slice 28c) the ghost state back at `s`, or past `maybeCommit` (`CloseMid`'s third case); (slice
  -- 30c) the branch's result guarded (`stepOutG`: `G0`/`G1` only off `LeadRan`)
  unfold ncfupd
  iintro Hnc
  imod gate_close_mid γ md c id m ents ctx s R Gout s' (plogLastIndexZ (toPState s).base (toPState s).log) recv
      (fun _ => Hstep) (by end_mk) (by ack_ty) $$ Hclose HGo
    with ⟨Hgh, HGq, %Hot⟩
  icases Hgh with (⟨-, Hgs⟩ | ⟨%s1, %Hmid, Hgs⟩)
  · iunfold ownStepGhost at Hgs
    icases Hgs with ⟨Hghost, Hrest⟩
    iapply finish_branch γ md c r id s s' m _ recv err Gout Φ (Hot := Hot) (Hdh s') Hwf' Hrecv Hstep
      (fun _ => Hfr) (fun _ => Htm) Hresp Hfr.nsst $$ Hnc Hm Hghost Hrest Hphys
      [] HGq HΦ
    ileft; ipureintro; exact Herr
  · -- (slice 28c) past `maybeCommit`, the ghost state there: the release and the appends from there, the
    -- mode unchanged, the whole step the model's witness
    iunfold ownStepGhost at Hgs
    icases Hgs with ⟨Hghost, Hrest⟩
    obtain ⟨-, hrole, hterm', hrej', hdom1, pvs1, b, N, Hpm1, rfl, hlog⟩ :=
      (Hmid.resolve_left (fun h => absurd (Hty.symm.trans h.1) (by w32_ne))).resolve_left
        (fun h => absurd (Hty.symm.trans h.1) (by w32_ne))
    have Hng := Hfr.nsst
    iapply StepProof.finish_branch_mid γ md c r id s (commitAt { s with prvals := pvs1 } b N) _ m err Gout Φ
      (fun _ _ _ _ hmd _ HI => (StepProof.gmodePre_appResp (md := md) (ents := ents) Hty
          (by rw [StepProof.commitAt_role, hrole]; decide)
            (GMode.Tie.of_eq fun dec c0 h0 g hmd => BootFol.cfg_of
              (Hdh s dec c0 h0 g hmd _ (Hdyn0 dec c0 h0 g hmd)).1 (by rw [hrole]; decide))).dynHyp
        (fun h => absurd (Hty.symm.trans h) (by w32_ne))
        (fun h => absurd (Hty.symm.trans h) (by w32_ne)) hmd HI)
      Hwf' (StepProof.appResp_rest _ pvs1 b N Hty hrole hterm' hrej' hdom1 Hpm1 Hend hlog Hpc0)
      (fun _ => Hfr) (fun _ => Htm) Hresp
      ⟨Hng.1.trans (StepProof.commitAt_gh' s pvs1 b N).symm,
        Hng.2.trans (StepProof.commitAt_storage s pvs1 b N).symm⟩
      (StepProof.outTrStep_commitAt s pvs1 b N _ Hot) (fun _ h => StepProof.stepOut_appResp_md Hty h)
      (StepProof.stepOut_of_stepCD_appResp Hstep Hty (fun dec c0 h0 g hmd =>
        Hdh _ dec c0 h0 g hmd _ (Hdyn0 dec c0 h0 g hmd)))
      (LogG.of_stepC Hstep.1 (fun x hx => by rw [Hrecv x hx]; simp [absMsg, absMsgFrom]))
      $$ Hnc Hghost Hrest Hphys [] HGq HΦ
    ileft; ipureintro; exact Herr

/-- (antithesis parity B1, option (b)) **An append response from another node while the node has a
transferee** (`XtRec`): `dispatch_AppResp` at the state with the transferee's acknowledgement recorded
(`gh.xt := Y`, `Hrec`), the ghost state at `s` through the gates and the close and recorded after it
(at `s` or past `maybeCommit`). -/
private theorem dispatch_AppRespX {nc : Bool} (P : raft.Step.Postulates (GF := GF) (hG := hG))
    (Q : raft.Step.ReplPbPostulates (GF := GF) (hG := hG))
    (γ : RaftNames) (c : CfgM) (r : Loc) (id : w64) (s : NState)
    (ml : Loc) (m : MessageM) (ents : List EntryM) (sn : Option SnapshotM) (ctx : List w8)
    (rs : List Loc) (Φ : val → IProp GF) (R : StepG GF) (Gout : NState → IProp GF)
    (md : GMode) (Hdh : ∀ s', DynHypFor md c m s s') (Hwf : NStateWf s)
    (Hty : m.Type' = MsgAppResp)
    (Hm : m.To' = id ∧ m.Term' ≠ W64 0 ∧ m.From' ≠ W64 0 ∧ (m.Reject' = true → m.From' ≠ id))
    (Hnsb : s.gh.ns = true → γ.reNoSnap = true)
    -- (2026-11-12, trace-check implementation step 3) `raft.Step.spec`'s premise
    (Hltr : m.Type' = MsgAppResp → s.gh.tr ≠ none → s.lt = W64 0)
    (Hxr : XtRec id m s) (Y A : GSet (w64 × w64))
    (HdhY : ∀ s', DynHypFor md c m { s with gh := { s.gh with xt := Y, ak := A } } s')
    (HYa : s.role = .leader → m.Term' = s.term → m.Reject' = false → m.From' = s.lt →
      m.Index' = logLast s.logst → (Y !! (m.From', s.term)).isSome)
    -- (2026-11-30, #66 tier 2, T2 stage 2) the append-response record (`NGhost.ak := A`)
    (HAa : s.role = .leader → m.Term' = s.term → m.From' ≠ id → (m.Reject' = true ∨ m.Index' ≠ W64 0) →
      (A !! (m.From', s.term)).isSome)
    (Hpe : PeRec id m s) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 -∗
      ownRaftPhysCV c c.voters r id { s with gh := { s.gh with xt := Y, ak := A } } -∗
      ownRaftGhost γ id (toPState s) md.isDyn -∗ ghostRest γ md c id s -∗
      □ (∀ t : NState, ⌜t.gh.xt = s.gh.xt ∧ t.gh.ak = s.gh.ak⌝ -∗ ownStepGhost γ md c id t -∗
        ownStepGhost γ md c id { t with gh := { t.gh with xt := Y, ak := A } }) -∗
      msgIn ml DFrac.discard ⟨m, ents, sn, ctx, rs⟩ -∗
      isMessage γ (absMsg .appResp m ents) -∗
      R.G -∗ stepGates c r id { s with gh := { s.gh with xt := Y, ak := A } } m ents sn ctx rs (ghostIn γ md c id s R) nc -∗
      stepClose γ md c id m ents ctx s R Gout -∗
      ▷ stepPost γ md c r id { s with gh := { s.gh with xt := Y, ak := A } } m Gout Φ -∗
      WP (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"Step")) (Val #ml))
        {{ v, ncfupd ⊤ ⊤ (Φ v) }} := by
  obtain ⟨Hto, Hterm, Hfnz, Hrej⟩ := Hm
  iintro #Hinit Hphys Hghost Hrest #Hrec Hmsg #Hm HG Hgates Hclose HΦ
  -- (2026-10-13) the read-only facts a commit's release needs, from the ghost state
  have Hlrd_lem : ⊢ ownRaftGhost (GF := GF) γ id (toPState s) md.isDyn -∗
      ⌜s.role = .leader → RdOk c.voters s.rd ∧ s.term ≠ W64 0⌝ := by
    iintro Hg
    by_cases hl : s.role = .leader
    · ihave %H1 := ghost_rdOk γ id s hl c.voters $$ Hg
      ipureintro; intro _; exact H1
    · ipureintro; exact fun h => absurd h hl
  ihave %Hlrd := Hlrd_lem $$ Hghost
  -- (2026-10-16, stage R8a, D11) an accepted acknowledgement of the leader's term is within its
  -- log: the message's ghost witness (`ackIn`, `isMessage_appResp_ackIn`) at the leader
  -- (`ownRaftGhost_ackIn_le`), in `logLast` through `lastIndex() + 1` not wrapping
  icases ownRaftPhysC_prvals_ok c r id { s with gh := { s.gh with xt := Y, ak := A } } $$ Hphys with ⟨-, %Hnw, Hphys⟩
  replace Hnw : LogNoWrap s.logst := Hnw
  have Hack_lem : ⊢ ownRaftGhost (GF := GF) γ id (toPState s) md.isDyn -∗
      isMessage γ (absMsg .appResp m ents) -∗
      ⌜s.role = .leader → m.Term' = s.term →
        (m.Reject' = false → uint.Z m.Index' ≤ uint.Z (logLast s.logst)) ∧
        (m.Reject' = true → s.gh.ns = true →
          2 ≤ uint.Z m.Index' ∧ 1 ≤ uint.Z m.RejectHint' ∧ uint.Z m.RejectHint' ≤ uint.Z m.Index' ∧
          (∀ t0, plogTermAt s.logst.prev (s.logst.sents ++ s.logst.uents) (W64 1) = some t0 →
            uint.Z t0 ≤ 1))⌝ ∗
      ownRaftGhost γ id (toPState s) md.isDyn := by
    iintro Hg #Hmsg
    -- (2026-10-19, D21 M3) a rejection in the no-snapshot mode: the message's clause
    -- (`isMessage_appResp_rej_inv`), and the leader's term at `1` (`ownRaftGhost_term1`)
    icases ownRaftGhost_term1 γ id (toPState s) $$ Hg with ⟨%Ht1, Hg⟩
    ihave %Hrejp : ⌜m.Reject' = true → s.gh.ns = true →
        2 ≤ uint.Z m.Index' ∧ 1 ≤ uint.Z m.RejectHint' ∧ uint.Z m.RejectHint' ≤ uint.Z m.Index' ∧
        (∀ t0, plogTermAt s.logst.prev (s.logst.sents ++ s.logst.uents) (W64 1) = some t0 →
          uint.Z t0 ≤ 1)⌝ $$ []
    · by_cases hrj : m.Reject' = true
      · icases isMessage_appResp_rej_inv γ (absMsg .appResp m ents) rfl hrj $$ Hmsg with %Hc
        ipureintro
        intro _ hns
        have Hne := RaftNames.noSnap_boot (Hnsb hns)
        obtain ⟨h1, h2, h3⟩ := Hc (Hnsb hns)
        have Hbl := List.length_pos_iff.mpr Hne
        exact ⟨by simp only [absMsg, absMsgFrom] at h1; omega, h2, h3, Ht1 Hne⟩
      · ipureintro; intro h; exact absurd h hrj
    by_cases hl : s.role = .leader
    rotate_left
    · iframe Hg; ipureintro; exact fun h => absurd h hl
    by_cases ht : m.Term' = s.term
    rotate_left
    · iframe Hg; ipureintro; exact fun _ h => absurd h ht
    by_cases hr : m.Reject' = false
    rotate_left
    · iframe Hg; ipureintro; exact fun _ _ => ⟨fun h => absurd h hr, Hrejp⟩
    ihave #Hai := isMessage_appResp_ackIn γ (absMsg .appResp m ents) rfl hr $$ Hmsg
    ihave Hai' := ackIn_cast γ (show (absMsg .appResp m ents).term = (toPState s).term from ht)
      (show (absMsg .appResp m ents).index = m.Index' from rfl) $$ Hai
    icases ownRaftGhost_ackIn_le γ id (toPState s) m.Index'
        (by rw [toPState_role, proleRole_leader]; exact hl) $$ Hg Hai' with ⟨%H, Hg⟩
    iframe Hg
    ipureintro
    intro _ _
    refine ⟨fun _ => ?_, Hrejp⟩
    rw [Hnw.logLast_Z]
    simp only [toPState, plogLastIndexZ, List.length_append] at H
    push_cast at H
    omega
  icases Hack_lem $$ Hghost Hm with ⟨%Hack, Hghost⟩
  -- (2026-11-11, slice 28c) the tracker's peers within the configuration and the dynamic mode's facts at
  -- `s`, for a close past `maybeCommit`
  icases ownRaftPhysC_dom c r id { s with gh := { s.gh with xt := Y, ak := A } } $$ Hphys with ⟨%Hpc0, Hphys⟩
  icases ghostRest_dynFacts γ md c id s $$ Hrest with ⟨%Hdyn0, Hrest⟩
  ihave HG := gate_open γ md c id s R $$ Hghost Hrest HG
  wp_apply (wp_Step_MsgAppResp P Q c r id { s with gh := { s.gh with xt := Y, ak := A } } ml m sn ctx rs ents (ghostIn γ md c id s R) Hlrd Hack Hltr HYa HAa Hpe Hty Hto Hterm Hfnz Hrej Hwf)
    $$ [$Hphys $Hmsg $HG $Hgates] as %err %s' ⟨Hphys, %Hend, %Hwf', %Hst, %Herr, %Hresp, %Hfr, %Htm, HGo⟩
  obtain ⟨recv, Hrecv, Hstep⟩ := Hst
  -- (slice 28c) the ghost state back at `s`, or past `maybeCommit` (`CloseMid`'s third case); (slice
  -- 30c) the branch's result guarded (`stepOutG`: `G0`/`G1` only off `LeadRan`)
  unfold ncfupd
  iintro Hnc
  have hwo : stepOutG c m ({ s with gh := { s.gh with xt := Y, ak := A } } : NState) (ghostIn γ md c id s R) s'.outbox ⊢
      stepOutG c m s (ghostIn γ md c id s R) s'.outbox := .rfl
  ihave HGo := hwo $$ HGo
  imod gate_close_mid γ md c id m ents ctx s R Gout s' (plogLastIndexZ (toPState s).base (toPState s).log) recv
      (fun _ => Hstep)
      ⟨fun _ h => absurd Hxr h, fun h => absurd h (by rw [Hty]; w32_ne),
        fun _ h => absurd h (by rw [Hty]; w32_ne),
        fun _ => ⟨Y, A, Hend (.inl (by unfold StepEndTy; simp [Hty]))⟩,
        fun _ h => absurd h (by rw [Hty]; w32_ne)⟩ (by ack_ty) $$ Hclose HGo
    with ⟨Hgh, HGq, %Hot⟩
  icases Hgh with (⟨-, Hgs⟩ | ⟨%s1, %Hmid, Hgs⟩)
  · ihave Hgs := Hrec $$ %s %(And.intro rfl rfl) Hgs
    iunfold ownStepGhost at Hgs
    icases Hgs with ⟨Hghost, Hrest⟩
    iapply finish_branch γ md c r id { s with gh := { s.gh with xt := Y, ak := A } } s' m _ recv err Gout Φ (Hot := Hot)
      (HdhY s') Hwf' Hrecv Hstep
      (fun _ => Hfr) (fun _ => Htm) Hresp Hfr.nsst $$ Hnc Hm Hghost Hrest Hphys
      [] HGq HΦ
    ileft; ipureintro; exact Herr
  · -- (slice 28c) past `maybeCommit`, the ghost state there: the release and the appends from there, the
    -- mode unchanged, the whole step the model's witness; (option (b)) the record made there
    obtain ⟨-, hrole, hterm', hrej', hdom1, pvs1, b, N, Hpm1, rfl, hlog⟩ :=
      (Hmid.resolve_left (fun h => absurd (Hty.symm.trans h.1) (by w32_ne))).resolve_left
        (fun h => absurd (Hty.symm.trans h.1) (by w32_ne))
    ihave Hgs := Hrec $$ %(commitAt { s with prvals := pvs1 } b N)
      %(by rw [StepProof.commitAt_gh' s pvs1 b N]; exact ⟨rfl, rfl⟩) Hgs
    rw [show ({ commitAt { s with prvals := pvs1 } b N with
        gh := { (commitAt { s with prvals := pvs1 } b N).gh with xt := Y, ak := A } } : NState) =
        commitAt { ({ s with gh := { s.gh with xt := Y, ak := A } } : NState) with prvals := pvs1 } b N by
      cases b <;> rfl]
    iunfold ownStepGhost at Hgs
    icases Hgs with ⟨Hghost, Hrest⟩
    have Hng := Hfr.nsst
    iapply StepProof.finish_branch_mid γ md c r id { s with gh := { s.gh with xt := Y, ak := A } }
      (commitAt { ({ s with gh := { s.gh with xt := Y, ak := A } } : NState) with prvals := pvs1 } b N) _ m err Gout Φ
      (fun _ _ _ _ hmd _ HI => (StepProof.gmodePre_appResp (md := md) (ents := ents) Hty
          (by rw [StepProof.commitAt_role, hrole]; decide)
            (GMode.Tie.of_eq fun dec c0 h0 g hmd => BootFol.cfg_of
              (HdhY s dec c0 h0 g hmd _ (Hdyn0 dec c0 h0 g hmd)).1 (by rw [hrole]; decide))).dynHyp
        (fun h => absurd (Hty.symm.trans h) (by w32_ne))
        (fun h => absurd (Hty.symm.trans h) (by w32_ne)) hmd HI)
      Hwf' (StepProof.appResp_rest _ pvs1 b N Hty hrole hterm' hrej' hdom1 Hpm1 Hend
        (by rw [← hlog]; cases b <;> rfl) Hpc0)
      (fun _ => Hfr) (fun _ => Htm) Hresp
      ⟨Hng.1.trans (StepProof.commitAt_gh' { s with gh := { s.gh with xt := Y, ak := A } } pvs1 b N).symm,
        Hng.2.trans (StepProof.commitAt_storage { s with gh := { s.gh with xt := Y, ak := A } } pvs1 b N).symm⟩
      (StepProof.outTrStep_commitAt { s with gh := { s.gh with xt := Y, ak := A } } pvs1 b N _ Hot)
      (fun _ h => StepProof.stepOut_appResp_md Hty h)
      (StepProof.stepOut_of_stepCD_appResp Hstep Hty (fun dec c0 h0 g hmd =>
        HdhY _ dec c0 h0 g hmd _ (Hdyn0 dec c0 h0 g hmd)))
      (LogG.of_stepC Hstep.1 (fun x hx => by rw [Hrecv x hx]; simp [absMsg, absMsgFrom]))
      $$ Hnc Hghost Hrest Hphys [] HGq HΦ
    ileft; ipureintro; exact Herr

private theorem dispatch_HeartbeatResp {nc : Bool} (P : raft.Step.Postulates (GF := GF) (hG := hG))
    (Q : raft.Step.ReplPbPostulates (GF := GF) (hG := hG))
    (γ : RaftNames) (c : CfgM) (r : Loc) (id : w64) (s : NState)
    (ml : Loc) (m : MessageM) (ents : List EntryM) (sn : Option SnapshotM) (ctx : List w8)
    (rs : List Loc) (Φ : val → IProp GF) (R : StepG GF) (Gout : NState → IProp GF)
    (md : GMode) (Hdh : ∀ s', DynHypFor md c m s s') (Hwf : NStateWf s)
    (Hty : m.Type' = MsgHeartbeatResp)
    (Hm : m.To' = id ∧ m.Term' ≠ W64 0 ∧ m.From' ≠ W64 0 ∧ m.From' ≠ id)
    (Hpe : PeRec id m s) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 -∗
      ownRaftPhysCV c c.voters r id s -∗
      ownRaftGhost γ id (toPState s) md.isDyn -∗ ghostRest γ md c id s -∗
      msgIn ml DFrac.discard ⟨m, ents, sn, ctx, rs⟩ -∗
      isMessage γ (absMsg .heartbeatResp m ents ctx) -∗
      R.G -∗ stepGates c r id s m ents sn ctx rs (ghostIn γ md c id s R) nc -∗
      stepClose γ md c id m ents ctx s R Gout -∗
      ▷ stepPost γ md c r id s m Gout Φ -∗
      WP (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"Step")) (Val #ml))
        {{ v, ncfupd ⊤ ⊤ (Φ v) }} := by
  obtain ⟨Hto, Hterm, Hfnz, Hfid⟩ := Hm
  iintro #Hinit Hphys Hghost Hrest Hmsg #Hm HG Hgates Hclose HΦ
  -- (2026-10-25, T-M M2c) the configuration has a voter, from the ghost state
  icases ghostRest_voters_ne γ md c id s
    (fun dec c0 h0 g hmd d' HI => (Hdh s dec c0 h0 g hmd d' HI).1) $$ Hrest with ⟨%Hvne, Hrest⟩
  -- (2026-10-13) the read-only facts `stepLeader`'s read path needs, from the ghost state
  have Hlrd_lem : ⊢ ownRaftGhost (GF := GF) γ id (toPState s) md.isDyn -∗
      isMessage γ (absMsg .heartbeatResp m ents ctx) -∗
      ⌜s.role = .leader → m.Term' = s.term →
        (RdOk c.voters s.rd ∧ s.term ≠ W64 0) ∧ (ctx = [] ∨ 8 ≤ ctx.length) ∧
        (ctx ≠ [] → uint.Z (leToU64 (ctx.take 8))
                      ≤ uint.Z s.rd.ro.confirmed + (s.rd.ro.pending.length : Int)) ∧
        c.voters ≠ ∅⌝ := by
    iintro Hg #Hm
    by_cases hl : s.role = .leader
    · by_cases ht : m.Term' = s.term
      · ihave %H1 := ghost_rdOk γ id s hl c.voters $$ Hg
        ihave %H2 := ghost_hbResp_ctx γ id s m ents ctx hl Hto ht $$ Hg Hm
        ipureintro
        intro _ _
        exact ⟨H1, H2.1, H2.2, Hvne hl⟩
      · ipureintro; exact fun _ h => absurd h ht
    · ipureintro; exact fun h => absurd h hl
  ihave %Hlrd := Hlrd_lem $$ Hghost Hm
  ihave HG := gate_open γ md c id s R $$ Hghost Hrest HG
  wp_apply (wp_Step_MsgHeartbeatResp P Q c r id s ml m sn ctx rs ents (ghostIn γ md c id s R) Hlrd Hpe Hty Hto Hterm Hfnz Hfid Hwf)
    $$ [$Hphys $Hmsg $HG $Hgates] as %err %s' ⟨Hphys, %Hend, %Hwf', %Hst, %Herr, %Hfr, %Htm, HGo⟩
  obtain ⟨cx, recv, Hc, Hrecv, Hstep⟩ := Hst
  unfold ncfupd
  iintro Hnc
  imod gate_close γ md c id m ents ctx s R Gout s' (plogLastIndexZ (toPState s).base (toPState s).log) recv (fun _ => Hstep) (by end_mk) (by first | (rw [Hty]; w32_ne) | exact Hty | exact HnP) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne)) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne) | exact Hn.2.1 | exact HnA) (by ack_ty) $$ Hclose HGo with ⟨Hghost, Hrest, HGq, %Hot⟩
  ihave #Hmc : isMessage γ (absMsg .heartbeatResp m ents cx) $$ []
  · rcases Hc with rfl | rfl
    · unfold isMessage; simp only [absMsg, absMsgFrom]; ileft; ipureintro; trivial
    · iexact Hm
  iapply finish_branch γ md c r id s s' m _ recv err Gout Φ (Hot := Hot) (Hdh s') Hwf' Hrecv Hstep
    (fun _ => Hfr) (fun _ => Htm) (by resp_other) Hfr.nsst $$ Hnc Hmc Hghost Hrest Hphys
    [] HGq HΦ
  ileft; ipureintro; exact Herr

private theorem dispatch_Beat {nc : Bool} (P : raft.Step.Postulates (GF := GF) (hG := hG))
    (Q : raft.Step.ReplPbPostulates (GF := GF) (hG := hG))
    (γ : RaftNames) (c : CfgM) (r : Loc) (id : w64) (s : NState)
    (ml : Loc) (m : MessageM) (ents : List EntryM) (sn : Option SnapshotM) (ctx : List w8)
    (rs : List Loc) (Φ : val → IProp GF) (R : StepG GF) (Gout : NState → IProp GF)
    (md : GMode) (Hdh : ∀ s', DynHypFor md c m s s') (Hwf : NStateWf s)
    (Hty : m.Type' = MsgBeat) (Hterm : m.Term' = W64 0) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 -∗
      ownRaftPhysCV c c.voters r id s -∗
      ownRaftGhost γ id (toPState s) md.isDyn -∗ ghostRest γ md c id s -∗
      msgIn ml DFrac.discard ⟨m, ents, sn, ctx, rs⟩ -∗
      R.G -∗ stepGates c r id s m ents sn ctx rs (ghostIn γ md c id s R) nc -∗
      stepClose γ md c id m ents ctx s R Gout -∗
      ▷ stepPost γ md c r id s m Gout Φ -∗
      WP (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"Step")) (Val #ml))
        {{ v, ncfupd ⊤ ⊤ (Φ v) }} := by
  iintro #Hinit Hphys Hghost Hrest Hmsg HG Hgates Hclose HΦ
  -- (2026-10-29, stage U7) a leader's term past `0`, for `send`'s stamp (`stepLeader`'s premise)
  have HLT_lem : ⊢ ownRaftGhost (GF := GF) γ id (toPState s) md.isDyn -∗
      ⌜s.role = .leader → s.term ≠ W64 0⌝ := by
    iintro Hg
    by_cases hl : s.role = .leader
    · ihave %H := ownRaftGhost_term_nz γ id (toPState s)
        (by rw [toPState_role, hl]; decide) $$ Hg
      ipureintro; exact fun _ => H
    · ipureintro; exact fun h => absurd h hl
  ihave %HLT := HLT_lem $$ Hghost
  ihave HG := gate_open γ md c id s R $$ Hghost Hrest HG
  wp_apply (raft.Step.wp_proofMsgBeat P Q c r id s ml m sn ctx rs ents (ghostIn γ md c id s R) Hty Hterm Hwf HLT)
    $$ [$Hphys $Hmsg $HG $Hgates] as %err %s' ⟨Hphys, %Hend, %Hwf', %Hst, %Herr, %Hfr, %Htm, HGo⟩
  unfold ncfupd
  iintro Hnc
  imod gate_close γ md c id m ents ctx s R Gout s' (plogLastIndexZ (toPState s).base (toPState s).log) [] (fun _ => Hst) (by end_mk) (by first | (rw [Hty]; w32_ne) | exact Hty | exact HnP) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne)) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne) | exact Hn.2.1 | exact HnA) (by ack_ty) $$ Hclose HGo with ⟨Hghost, Hrest, HGq, %Hot⟩
  iapply finish_branch0 γ md c r id s s' m err Gout Φ (Hot := Hot) (Hdh s') Hwf' Hst (fun _ => Hfr) (fun _ => Htm)
      (by resp_other) Hfr.nsst $$ Hnc Hghost Hrest Hphys [] HGq HΦ
  ileft; ipureintro; exact Herr

/-- `MsgCheckQuorum` (2026-10-17, `CheckQuorum` on): as `MsgBeat`, a local message; the leader
may step down at its term. -/
private theorem dispatch_CheckQuorum {nc : Bool} (P : raft.Step.Postulates (GF := GF) (hG := hG))
    (Q : raft.Step.ReplPbPostulates (GF := GF) (hG := hG))
    (γ : RaftNames) (c : CfgM) (r : Loc) (id : w64) (s : NState)
    (ml : Loc) (m : MessageM) (ents : List EntryM) (sn : Option SnapshotM) (ctx : List w8)
    (rs : List Loc) (Φ : val → IProp GF) (R : StepG GF) (Gout : NState → IProp GF)
    (md : GMode) (Hdh : ∀ s', DynHypFor md c m s s') (Hwf : NStateWf s)
    (Hty : m.Type' = MsgCheckQuorum) (Hterm : m.Term' = W64 0) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 -∗
      ownRaftPhysCV c c.voters r id s -∗
      ownRaftGhost γ id (toPState s) md.isDyn -∗ ghostRest γ md c id s -∗
      msgIn ml DFrac.discard ⟨m, ents, sn, ctx, rs⟩ -∗
      R.G -∗ stepGates c r id s m ents sn ctx rs (ghostIn γ md c id s R) nc -∗
      stepClose γ md c id m ents ctx s R Gout -∗
      ▷ stepPost γ md c r id s m Gout Φ -∗
      WP (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"Step")) (Val #ml))
        {{ v, ncfupd ⊤ ⊤ (Φ v) }} := by
  iintro #Hinit Hphys Hghost Hrest Hmsg HG Hgates Hclose HΦ
  ihave HG := gate_open γ md c id s R $$ Hghost Hrest HG
  wp_apply (raft.Step.wp_proofMsgCheckQuorum P Q c r id s ml m sn ctx rs ents (ghostIn γ md c id s R) Hty Hterm Hwf)
    $$ [$Hphys $Hmsg $HG $Hgates] as %err %s' ⟨Hphys, %Hend, %Hwf', %Hst, %Herr, %Hfr, %Htm, HGo⟩
  unfold ncfupd
  iintro Hnc
  imod gate_close γ md c id m ents ctx s R Gout s' (plogLastIndexZ (toPState s).base (toPState s).log) [] (fun _ => Hst) (by end_mk) (by first | (rw [Hty]; w32_ne) | exact Hty | exact HnP) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne)) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne) | exact Hn.2.1 | exact HnA) (by ack_ty) $$ Hclose HGo with ⟨Hghost, Hrest, HGq, %Hot⟩
  iapply finish_branch0 γ md c r id s s' m err Gout Φ (Hot := Hot) (Hdh s') Hwf' Hst (fun _ => Hfr) (fun _ => Htm)
      (by resp_other) Hfr.nsst $$ Hnc Hghost Hrest Hphys [] HGq HΦ
  ileft; ipureintro; exact Herr

/-- `MsgSnap` (2026-10-02): the snapshot and its `ConfState` come from `"Hsnap"`. At the
current term the receiver is not a leader -- the sender leads that term (`isMessage`'s
`isLeader`, `isLeader_unique`) -- and a follower's tally is empty (`FollowerVotesOk`);
the three `step_snap_*` rules need no other protocol fact: a restore replaces the log
wholesale and the fast-forward's `commitTo` is in range by `matchTerm`. In either mode since
2026-10-14 (stage B8): the branch's `StepCDS` witness updates the mode's ghost state
(`ghost_stepCDS`), with what the mode asks of the snapshot (`GMode.SnapOk`). -/
private theorem dispatch_Snap {nc : Bool} (P : raft.Step.Postulates (GF := GF) (hG := hG))
    (Q : raft.Step.ReplPbPostulates (GF := GF) (hG := hG))
    (γ : RaftNames) (md : GMode) (c : CfgM) (r : Loc) (id : w64) (s : NState)
    (ml : Loc) (m : MessageM) (ents : List EntryM) (sn : Option SnapshotM) (ctx : List w8)
    (rs : List Loc) (sv : SnapshotM) (scfg : CSLists)
    (Φ : val → IProp GF) (R : StepG GF) (Gout : NState → IProp GF) (Hwf : NStateWf s)
    (Hty : m.Type' = MsgSnap)
    (Hm : m.To' = id ∧ m.Term' ≠ W64 0 ∧ m.From' ≠ W64 0 ∧ m.From' ≠ id)
    (Hidx : uint.Z sv.Metadata'.Index' < 2^61)
    (Hsn : sn = some sv) (Hcl : scfg = sv.Metadata'.ConfState'.lists)
    (Hnsf : s.gh.ns = false)
    (HtrS : s.gh.tr = none)
    -- (2026-12-04, route (A)) the configuration tie (`raft.Step`'s premise)
    (Ht : md.Tie c s) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 -∗
      ownRaftPhysCV c c.voters r id s -∗
      ownRaftGhost γ id (toPState s) md.isDyn -∗ ghostRest γ md c id s -∗
      msgIn ml DFrac.discard ⟨m, ents, sn, ctx, rs⟩ -∗
      isMessageC γ (absSnap m sv scfg) -∗
      -- (2026-12-01, T2 phase 4b) its F3 (`raft.Step`'s `"#Hf3"`)
      msgF3 γ (absSnap m sv scfg) -∗
      -- (D22 S-r, 2026-10-21) its data certificate, registered with its configuration's
      snapDataOk γ sv.Metadata'.Index' sv.Data' -∗
      R.G -∗ stepGates c r id s m ents sn ctx rs (ghostIn γ md c id s R) nc -∗
      stepClose γ md c id m ents ctx s R Gout -∗
      ▷ snapPost γ md c r id s m sn Gout Φ -∗
      WP (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"Step")) (Val #ml))
        {{ v, ncfupd ⊤ ⊤ (Φ v) }} := by
  obtain ⟨Hto, Hterm, Hfnz, Hfid⟩ := Hm
  iintro #Hinit Hphys Hghost Hrest Hmsg #HmC #Hf3 #Hdat HG Hgates Hclose HΦ
  ihave #Hm := isMessageC_isMessage γ _ $$ HmC
  -- (D22 S-b′3; U8 v2) the snapshot's certificate, pinned at the node's storage names (`certLink`,
  -- `ksnCert`); (D22 S-r) with its data certificate
  ihave #Hcr : raftSnapCert γ (snapTrip sv sv.Metadata'.ConfState'.lists) $$ []
  · rw [← Hcl, show raftSnapCert (GF := GF) γ (snapTrip sv scfg) =
      raftSnapCert γ (msgSnapTrip (absSnap m sv scfg)) from rfl]
    iapply isMessageC_snap_cert γ (absSnap m sv scfg) (by simp [absSnap, absSnapFrom]) $$ HmC
  ihave #HcrD : raftSnapCertD γ (snapTrip sv sv.Metadata'.ConfState'.lists) $$ []
  · unfold raftSnapCertD
    isplitr
    · iexact Hcr
    · simp only [snapTrip, snapId]; iexact Hdat
  icases ghostRest_nsLink γ md c id s $$ Hrest with ⟨%Hnlk, Hrest⟩
  icases ghostRest_certLink γ md c id s $$ Hrest with ⟨#Hlink, Hrest⟩
  iunfold certLink at Hlink
  icases Hlink with ⟨#Hlink, -⟩
  iunfold storCertOk at Hlink
  icases Hlink with ⟨-, -, #Hreg⟩
  imod Hreg $$ %_ %⊤ %CoPset.subseteq_top HcrD with #Hcert
  -- (D22 S-b′4) the lists' scope and the mode's need, from the certificate
  ihave %Hlo : ⌜∀ x, scfg.Has x → SnapScope sv scfg⌝ $$ []
  · unfold raftSnapCert
    icases Hcr with ⟨%Hl, -⟩
    ipureintro; intro x hx; subst Hcl; exact Hl x hx
  have Hscope : SnapScopeIf id sv scfg := ⟨Hlo id, Hidx⟩
  icases snapOkIf_of_cert γ md id (toPState s) sv scfg Hcl $$ Hghost [] with ⟨#Hso, Hghost⟩
  · rw [Hcl]; iexact Hcr
  -- at the current term the receiver is not a leader: the sender leads it
  ihave #Hl2 := isMessage_snap_isLeader γ m sv scfg $$ Hm
  ihave %Hnl := not_leader_of_msg γ id s m Hfid $$ Hghost Hl2
  ihave %Hfv0 := ownRaftGhost_follower_votes γ id (toPState s) $$ Hghost
  have Hfv : s.role = .follower → s.votes = ∅ := followerVotesOk_phys s Hfv0
  ihave HG := gate_open γ md c id s R $$ Hghost Hrest HG
  wp_apply (wp_Step_MsgSnap (B := plogLastIndexZ (toPState s).base (toPState s).log) P Q c r id s
      ml m sn ctx rs ents (ghostIn γ md c id s R) scfg sv Hnsf Hty Hto Hterm Hfnz Hfid
      Hwf Hscope Hsn Hcl Hnl Hfv HtrS) $$ [$Hphys $Hmsg $Hcert $HG $Hgates]
    as %err %s' %c1 ⟨Hphys, %Hc1, %Hwf', %Hst, %Herr, %Hng, %Hsf, HGo⟩
  obtain ⟨recv, Hrecv, Hstep⟩ := Hst
  unfold ncfupd
  iintro Hnc
  imod gate_close γ md c id m ents ctx s R Gout s' (plogLastIndexZ (toPState s).base (toPState s).log) [] (fun h => by rw [HtrS] at h; cases h) (by end_ty) (by first | (rw [Hty]; w32_ne) | exact Hty | exact HnP) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne)) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne) | exact Hn.2.1 | exact HnA) (by ack_ty) $$ Hclose HGo with ⟨Hghost, Hrest, HGq, %Hot⟩
  -- the received messages, each the snapshot message, none a read-index request
  have Hcnt : rdCount recv = 0 := by
    unfold rdCount; rw [List.countP_eq_zero]
    intro x hx; rw [Hrecv x hx]; simp [absSnap, absSnapFrom]
  imod rdCred_zero_upd (GF := GF) γ with Hz
  ihave #HmR : recvMsg (GF := GF) γ (absSnap m sv scfg) $$ []
  · unfold recvMsg; iframe Hm Hf3
  ihave Hall : ([∗list] x ∈ recv, recvMsg (GF := GF) γ x) $$ []
  · iapply (BigSepL.bigSepL_intro (P := iprop(□ recvMsg (GF := GF) γ (absSnap m sv scfg)))
      (fun k x hx => by
        rw [Hrecv x (List.mem_of_getElem? hx)]
        exact intuitionistically_elim))
    iexact HmR
  unfold snapPost
  icases HΦ with ⟨Hlc, HΦ⟩
  -- (2026-10-18, D19b stage 5) a step that creates no entry, at the node's last index
  ihave ⟨#Hlr, %HL⟩ := ownRaftGhost_lastRec γ id (toPState s) $$ Hghost
  imod lastRec_receipt γ _ $$ Hlr with #Hrc0
  imod ghost_stepCDS γ md c c1 id m Hty sv scfg s recv s' (absSnap m sv scfg) ⟨rfl, rfl⟩ _ HL
      Hstep (.inl Hc1) Ht ⟨Hng, Hsf.1.2.2.2.1⟩ $$ Hnc Hrc0 Hm Hall [Hz] [] Hlc Hso Hghost Hrest with ⟨Hnc, %md', %Hout, Hghost, Hrest⟩
  · rw [Hcnt]; iexact Hz
  · iapply msgsTks_noprop γ recv (fun x hx => by rw [Hrecv x hx]; simp [absSnap, absSnapFrom])
  imodintro
  iframe Hnc
  ihave Hghost : ownStepGhost γ md' c1 id s' $$ [Hghost Hrest]
  · unfold ownStepGhost; iframe
  iapply HΦ $$ %err %s' %c1 %md'
  iframe Hphys Hghost HGq
  ipureintro
  -- (2026-10-20, D22 S-c) the snapshot's frame and configuration (until then not claimed; since
  -- 2026-10-28, stage U0, the configuration kept)
  refine ⟨Hwf', Hout, by resp_other, ⟨Hsf.1, Hc1, fun sv' h => ?_⟩, Herr⟩
  rw [Hsn] at h; cases h; exact Hsf.2

/-- `MsgReadIndex` (2026-10-13): a local or forwarded request, `Term = 0`. -/
private theorem dispatch_ReadIndex {nc : Bool} (P : raft.Step.Postulates (GF := GF) (hG := hG))
    (Q : raft.Step.ReplPbPostulates (GF := GF) (hG := hG))
    (γ : RaftNames) (c : CfgM) (r : Loc) (id : w64) (s : NState)
    (ml : Loc) (m : MessageM) (ents : List EntryM) (sn : Option SnapshotM) (ctx : List w8)
    (rs : List Loc) (Φ : val → IProp GF) (R : StepG GF) (Gout : NState → IProp GF)
    (md : GMode) (Hdh : ∀ s', DynHypFor md c m s s') (Hwf : NStateWf s)
    (Hty : m.Type' = MsgReadIndex)
    (Hterm : m.Term' = W64 0) (Hnors : rs = []) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 -∗
      ownRaftPhysCV c c.voters r id s -∗
      ownRaftGhost γ id (toPState s) md.isDyn -∗ ghostRest γ md c id s -∗
      msgInC s.gh.sn.sz ml DFrac.discard ⟨m, ents, sn, ctx, rs⟩ -∗
      isMessage γ (absMsg .readIndex m ents ctx) -∗
      rdCred γ 1 -∗
      R.G -∗ stepGates c r id s m ents sn ctx rs (ghostIn γ md c id s R) nc -∗
      stepClose γ md c id m ents ctx s R Gout -∗
      ▷ stepPost γ md c r id s m Gout Φ -∗
      WP (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"Step")) (Val #ml))
        {{ v, ncfupd ⊤ ⊤ (Φ v) }} := by
  iintro #Hinit Hphys Hghost Hrest Hmsg #Hm Hcred HG Hgates Hclose HΦ
  -- a request has an entry (its context)
  have Hne_lem : ⊢ isMessage (GF := GF) γ (absMsg .readIndex m ents ctx) -∗ ⌜ents ≠ []⌝ := by
    unfold isMessage
    simp only [absMsg, absMsgFrom]
    iintro ⟨%e, %c, %Lc, %He, -⟩
    ipureintro
    try simp only [Msg.mkV] at He
    rw [He]; exact List.cons_ne_nil _ _
  ihave %Hne := Hne_lem $$ Hm
  -- a follower's leader is another node
  ihave %Hlok0 := ownRaftGhost_lead_ok γ id (toPState s) $$ Hghost
  have Hlok : s.role = .follower → s.lead ≠ id := by
    intro Hf
    rw [← toPState_lead_nonpre s (by rw [Hf]; decide)]
    apply Hlok0
    rw [toPState_role, Hf]; decide
  -- a leader's read-only state
  have Hlrd_lem : ⊢ ownRaftGhost (GF := GF) γ id (toPState s) md.isDyn -∗
      ⌜s.role = .leader → RdOk c.voters s.rd ∧ s.term ≠ W64 0⌝ := by
    iintro Hg
    by_cases hl : s.role = .leader
    · ihave %H1 := ghost_rdOk γ id s hl c.voters $$ Hg
      ipureintro; intro _; exact H1
    · ipureintro; exact fun h => absurd h hl
  ihave %Hlrd := Hlrd_lem $$ Hghost
  ihave HG := gate_open γ md c id s R $$ Hghost Hrest HG
  wp_apply (raft.Step.wp_proofMsgReadIndex P Q c r id s ml m sn ctx rs ents (ghostIn γ md c id s R) Hty Hterm Hne Hlok Hlrd Hwf Hnors)
    $$ [$Hphys $Hmsg $HG $Hgates] as %err %s' ⟨Hphys, %Hend, %Hwf', %Hst, %Herr, %Hfr, %Htm, HGo⟩
  obtain ⟨recv, Hrecv, Hlen, Hstep⟩ := Hst
  unfold ncfupd
  iintro Hnc
  imod gate_close γ md c id m ents ctx s R Gout s' (plogLastIndexZ (toPState s).base (toPState s).log) recv (fun _ => Hstep) (by end_mk) (by first | (rw [Hty]; w32_ne) | exact Hty | exact HnP) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne)) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne) | exact Hn.2.1 | exact HnA) (by ack_ty) $$ Hclose HGo with ⟨Hghost, Hrest, HGq, %Hot⟩
  -- the request's credit goes with it, if it was received
  have Hcnt : rdCount recv ≤ 1 := by
    have : rdCount recv ≤ recv.length := List.countP_le_length
    omega
  -- the step in the mode's model (2026-10-14)
  unfold stepPost
  icases HΦ with ⟨Hlc, HΦ⟩
  -- (2026-10-18, D19b stage 5) a step that creates no entry, at the node's last index
  ihave ⟨#Hlr, %HL⟩ := ownRaftGhost_lastRec γ id (toPState s) $$ Hghost
  imod lastRec_receipt γ _ $$ Hlr with #Hrc0
  imod ghost_step_mdN γ md c id m s s' _ recv 1 _ HL Hrecv Hstep (Hdh s') Hcnt Hfr.nsst Hot $$ Hnc Hrc0 Hm Hcred
      [] Hlc Hghost Hrest with ⟨Hnc, %md', %Hout, Hghost⟩
  · iapply msgsTks_noprop γ recv (fun x hx => by rw [Hrecv x hx]; simp [absMsg, absMsgFrom])
  imodintro
  iframe Hnc
  ihave Herr' : (⌜err = interface.nil⌝ ∨
      (⌜m.Type' = MsgProp⌝ ∗ globalAddr ErrProposalDropped ↦□ err) : IProp GF) $$ []
  · ileft; ipureintro; exact Herr
  iapply HΦ $$ %err %s' %c %md'
  iframe Hphys Hghost Herr' HGq
  ipureintro
  exact ⟨Hwf', Hout, fun _ => rfl, fun _ => Hfr, fun _ => Htm, by resp_other,
    LogG.of_stepC Hstep.1 (fun x hx => by rw [Hrecv x hx]; simp [absMsg, absMsgFrom])⟩

/-- `MsgReadIndexResp` (2026-10-13): a leader's answer to a forwarded request. -/
private theorem dispatch_ReadIndexResp {nc : Bool} (P : raft.Step.Postulates (GF := GF) (hG := hG))
    (Q : raft.Step.ReplPbPostulates (GF := GF) (hG := hG))
    (γ : RaftNames) (c : CfgM) (r : Loc) (id : w64) (s : NState)
    (ml : Loc) (m : MessageM) (ents : List EntryM) (sn : Option SnapshotM) (ctx : List w8)
    (rs : List Loc) (Φ : val → IProp GF) (R : StepG GF) (Gout : NState → IProp GF)
    (md : GMode) (Hdh : ∀ s', DynHypFor md c m s s') (Hwf : NStateWf s)
    (Hty : m.Type' = MsgReadIndexResp)
    (Hm : m.To' = id ∧ m.Term' ≠ W64 0 ∧ m.From' ≠ W64 0 ∧ m.From' ≠ id) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 -∗
      ownRaftPhysCV c c.voters r id s -∗
      ownRaftGhost γ id (toPState s) md.isDyn -∗ ghostRest γ md c id s -∗
      msgIn ml DFrac.discard ⟨m, ents, sn, ctx, rs⟩ -∗
      isMessage γ (absMsg .readIndexResp m ents ctx) -∗
      R.G -∗ stepGates c r id s m ents sn ctx rs (ghostIn γ md c id s R) nc -∗
      stepClose γ md c id m ents ctx s R Gout -∗
      ▷ stepPost γ md c r id s m Gout Φ -∗
      WP (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"Step")) (Val #ml))
        {{ v, ncfupd ⊤ ⊤ (Φ v) }} := by
  obtain ⟨Hto, Hterm, -, Hfid⟩ := Hm
  iintro #Hinit Hphys Hghost Hrest Hmsg #Hm HG Hgates Hclose HΦ
  -- a response carries its request's entry
  have He_lem : ⊢ isMessage (GF := GF) γ (absMsg .readIndexResp m ents ctx) -∗
      ⌜∃ e, ents = [e]⌝ := by
    unfold isMessage
    simp only [absMsg, absMsgFrom]
    iintro ⟨%e, %c, %He, -⟩
    ipureintro
    try simp only [Msg.mkV] at He
    exact ⟨e, He⟩
  ihave %He := He_lem $$ Hm
  obtain ⟨e, rfl⟩ := He
  ihave HG := gate_open γ md c id s R $$ Hghost Hrest HG
  wp_apply (raft.Step.wp_proofMsgReadIndexResp P Q c r id s ml m sn ctx rs e (ghostIn γ md c id s R) Hty Hto Hterm Hfid Hwf)
    $$ [$Hphys $Hmsg $HG $Hgates] as %err %s' ⟨Hphys, %Hend, %Hwf', %Hst, %Herr, %Hfr, %Htm, HGo⟩
  obtain ⟨recv, Hrecv, Hstep⟩ := Hst
  unfold ncfupd
  iintro Hnc
  imod gate_close γ md c id m [e] ctx s R Gout s' (plogLastIndexZ (toPState s).base (toPState s).log) recv (fun _ => Hstep) (by end_mk) (by first | (rw [Hty]; w32_ne) | exact Hty | exact HnP) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne)) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne) | exact Hn.2.1 | exact HnA) (by ack_ty) $$ Hclose HGo with ⟨Hghost, Hrest, HGq, %Hot⟩
  iapply finish_branch γ md c r id s s' m _ recv err Gout Φ (Hot := Hot) (Hdh s') Hwf' Hrecv Hstep
    (fun _ => Hfr) (fun _ => Htm) (by resp_other) Hfr.nsst $$ Hnc Hm Hghost Hrest Hphys [] HGq HΦ
  ileft; ipureintro; exact Herr

-- (#33 parity B1 (i)) the five more `StepEnd` types' closes: over the default in the part copies
set_option maxHeartbeats 400000 in
/-- The top-level dispatch: the one triple for `Step`, and **the one place in this
development where ghost state is updated**. Each branch lemma hands back a pure `Step`
witness together with the list of messages it consumed; here that becomes a single
`ownRaftGhost_step` (since 2026-10-14, reconfiguration stage B2, `ownRaftGhost_stepC`: the
witness is read as one of `StepC` at `CfgM.simple γ.reCfg ∅`, `CfgStatic.stepC_iff`).

`iapply wp_fupd` up front is what makes that possible: the ghost update has to happen
after the branch lemma returns, when the goal would otherwise be the bare postcondition
with no fancy update to absorb.

The type is decided one candidate at a time, in `stepMsgTypes`'s order; what is left is
none of them, which `StepMsg` excludes. -/
theorem raft.Step.wp_proof
    (wp_raft_hup : raft.hup.spec (GF := GF) (hG := hG))
    (wp_raft_becomeFollower : raft.becomeFollower.spec (GF := GF) (hG := hG))
    (wp_voteRespMsgType : voteRespMsgType.spec (GF := GF) (hG := hG))
    (wp_raft_send : raft.send.spec (GF := GF) (hG := hG))
    (wp_stepCandidate : stepCandidate.spec (GF := GF) (hG := hG))
    (wp_stepFollower : stepFollower.spec (GF := GF) (hG := hG))
    (wp_stepLeader : stepLeader.spec (GF := GF) (hG := hG))
    (wp_traceReceiveMessage : traceReceiveMessage.spec (GF := GF) (hG := hG))
    (wp_raftLog_lastEntryID : raftLog.lastEntryID.spec (GF := GF) (hG := hG))
    (wp_raftLog_isUpToDate : raftLog.isUpToDate.spec (GF := GF) (hG := hG))
    -- the storage acknowledgements (2026-10-05)
    (wp_raftLog_stableTo : raftLog.stableTo.spec (GF := GF) (hG := hG))
    (wp_raft_appliedTo : raft.appliedTo.spec (GF := GF) (hG := hG))
    -- (D22 S-d2) a snapshot's acknowledgement
    (wp_raft_appliedSnap : raft.appliedSnap.spec (GF := GF) (hG := hG))
    (wp_raft_reduceUncommittedSize : raft.reduceUncommittedSize.spec (GF := GF) (hG := hG))
    (wp_entsSize : entsSize.spec (GF := GF) (hG := hG))
    (wp_payloadsSize : payloadsSize.spec (GF := GF) (hG := hG))
    -- (stage R4) the message's getters and `MessageType.Enum` (protobuf-go v2)
    (wp_Message_GetType : raftpb.Message.GetType.spec (GF := GF) (hG := hG))
    (wp_Message_GetTerm : raftpb.Message.GetTerm.spec (GF := GF) (hG := hG))
    (wp_Message_GetFrom : raftpb.Message.GetFrom.spec (GF := GF) (hG := hG))
    (wp_Message_GetTo : raftpb.Message.GetTo.spec (GF := GF) (hG := hG))
    (wp_Message_GetLogTerm : raftpb.Message.GetLogTerm.spec (GF := GF) (hG := hG))
    (wp_Message_GetIndex : raftpb.Message.GetIndex.spec (GF := GF) (hG := hG))
    (wp_Message_GetCommit : raftpb.Message.GetCommit.spec (GF := GF) (hG := hG))
    (wp_Message_GetReject : raftpb.Message.GetReject.spec (GF := GF) (hG := hG))
    (wp_Message_GetEntries : raftpb.Message.GetEntries.spec (GF := GF) (hG := hG))
    (wp_Message_GetSnapshot : raftpb.Message.GetSnapshot.spec (GF := GF) (hG := hG))
    (wp_Message_GetContext : raftpb.Message.GetContext.spec (GF := GF) (hG := hG))
    (wp_Entry_GetIndex : raftpb.Entry.GetIndex.spec (GF := GF) (hG := hG))
    (wp_MessageType_Enum : raftpb.MessageType.Enum.spec (GF := GF) (hG := hG)) :
    raft.Step.spec (GF := GF) (hG := hG) := by
  -- (Q8 stage 1, slice 11; until then their untraced instances) the gated specs, the receive hook's
  -- gated form (`traceReceiveMessage.gated`)
  have P : raft.Step.Postulates (GF := GF) (hG := hG) :=
    ⟨wp_raft_hup, wp_raft_becomeFollower, wp_voteRespMsgType, wp_raft_send, wp_stepCandidate,
     wp_stepFollower, wp_stepLeader, traceReceiveMessage.gated wp_traceReceiveMessage, wp_raftLog_lastEntryID,
     wp_raftLog_isUpToDate, wp_raftLog_stableTo, wp_raft_appliedTo, wp_raft_appliedSnap,
     wp_raft_reduceUncommittedSize, wp_entsSize, wp_payloadsSize⟩
  have Q : raft.Step.ReplPbPostulates (GF := GF) (hG := hG) :=
    ⟨wp_Message_GetType, wp_Message_GetTerm, wp_Message_GetFrom, wp_Message_GetTo,
     wp_Message_GetIndex, wp_Message_GetLogTerm, wp_Message_GetCommit, wp_Message_GetReject,
     wp_Message_GetEntries, wp_Message_GetSnapshot, wp_Message_GetContext, wp_Entry_GetIndex,
     wp_MessageType_Enum⟩
  have PB : raft.Step.PbPostulates (GF := GF) (hG := hG) :=
    ⟨wp_Message_GetType, wp_Message_GetTerm, wp_Message_GetFrom, wp_Message_GetLogTerm,
     wp_Message_GetIndex, wp_Message_GetReject, wp_Message_GetContext, wp_MessageType_Enum⟩
  intro nc c md γ r id s ml m ents ctx sn rs R Gout Hsm Hhup Hvote Hvoteresp Hprevote Hprevoteresp
    Happ Hhb Happresp Hhbresp Hsnapt Hbeat Hprop Hsar Hsapr Hri Hrir Hrest Hwf Hpre Hnsx
    Hsnaptr Hsartr Hsaptr Hp3 Hxtr Hltr _Hpe
  iintro %Φ ⟨#Hinit, Hphys, Hghost, #Hxfer, #Hf3, Hm, Hcred, Hlc, #Hsnap, HG, Hgates, Hclose⟩ HΦ
  -- (2026-10-14, stage B7) the ghost state in its mode: `ownRaftGhost` (what the protocol facts
  -- below read) and the rest
  iunfold ownStepGhost at Hghost
  icases Hghost with ⟨Hghost, Hrest⟩
  icases Hm with ⟨Hmi, Hents, %Hpents, %Hnors, %Happly, #Hmsg0⟩
  iapply (wp_ncfupd_post (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"Step")) (Val #ml)) _ rfl)
  by_cases Hty : m.Type' = MsgProp
  · -- MsgProp: forward, append or drop (`proof_raft__Step_MsgProp.v`). The node's own
    -- `LeadOk` is what the follower's forwarding needs. Decided first (2026-10-06)
    -- because it is the one type whose postcondition carries more than `stepPost`: the
    -- proposals' updates, registered or handed back.
    simp only [ite_eq_left Hty]
    rw [flag_moves (by rw [Hty]; exact movesB_MsgProp)]
    have Hterm := Hprop Hty
    obtain ⟨Hne, Hlen⟩ := Hpents Hty
    icases Hents with ⟨⟨%cs, #Hcc⟩, Htks⟩
    ihave %Hlok0 := ownRaftGhost_lead_ok γ id (toPState s) $$ Hghost
    -- a follower's leader is its physical one
    have Hlok : s.role = .follower → s.lead ≠ id := by
      intro Hf
      rw [← toPState_lead_nonpre s (by rw [Hf]; decide)]
      apply Hlok0
      rw [toPState_role, Hf]; decide
    ihave #Hm' := Hmsg0 $$ %MsgType.propose %(by rw [Hty]; exact mtypeOf_MsgProp) %(by decide)
    -- a leader's term is nonzero (2026-10-10): `appendEntry` stamps its
    -- self-acknowledgement with it
    have Hlnz_lem : ⊢ ownRaftGhost (GF := GF) γ id (toPState s) md.isDyn -∗
        ⌜s.role = .leader → s.term ≠ W64 0⌝ := by
      iintro Hg
      by_cases hl : s.role = .leader
      · ihave %H := ownRaftGhost_term_nz γ id (toPState s)
          (by rw [toPState_role, hl]; decide) $$ Hg
        ipureintro; exact fun _ => H
      · ipureintro; exact fun h => absurd h hl
    ihave %Hlnz := Hlnz_lem $$ Hghost
    -- `Hents` is owned: the `by_cases` above reduced its `if m.Type' = MsgProp`
    -- (2026-10-18, D19b stage 5) the receipt of the log's last index (`lastRec`)
    ihave ⟨#Hlr, %HL⟩ := ownRaftGhost_lastRec γ id (toPState s) $$ Hghost
    imod lastRec_receipt γ _ $$ Hlr with #Hrc0
    -- (2026-11-11, slice 23a) the dynamic mode's facts at `s`, for the whole step's model witness
    icases ghostRest_dynFacts γ md c id s $$ Hrest with ⟨%Hdyn0, Hrest⟩
    -- (slice 23a) a traced leader lends the proposal's tickets (and its entries' data, and the receipt
    -- `appendEntry` raises) to the `Replicate` gate (`propLend`); otherwise `Step` keeps them
    have Hcon : s.gh.tr.isSome → ∀ e ∈ ents, ¬ IsConfEnt e := fun h =>
      Hp3 Hty (by intro h'; rw [h'] at h; cases h)
    ihave #Hed := isMessage_propose_data γ m ents ctx $$ Hm'
    ihave ⟨HTp, Htks⟩ : (⌜s.role = .leader⌝ -∗
        ⧖ ((plogLastIndexZ (toPState s).base (toPState s).log).toNat - γ.reBoot.length + ents.length) -∗
        propLend γ s ents) ∗
      (⌜¬ (s.gh.tr.isSome ∧ s.role = .leader)⌝ -∗ [∗list] e ∈ ents, entTk γ e) $$ [Htks]
    · by_cases hl : s.gh.tr.isSome ∧ s.role = .leader
      · isplitl [Htks]
        · iintro - #Hr
          unfold propLend
          rw [if_pos hl.1]
          iframe Hed Htks Hr
        · iintro %h; exact absurd hl h
      · isplitr
        · iintro %hr -
          unfold propLend
          rw [if_neg (fun h => hl ⟨h, hr⟩)]
          iempintro
        · iintro -; iexact Htks
    ihave HG := gate_open γ md c id s R $$ Hghost Hrest HG
    wp_apply (raft.Step.wp_proofMsgProp P.traceReceiveMessage P.stepFollower P.stepCandidate P.stepLeader
      Q c r id s ml m sn ctx rs ents cs _ (ghostIn γ md c id s R) Hty Hterm Hne Hlen Hlok
      Hlnz Hwf HL (Hnors (.inl Hty)) (Hp3 Hty))
      $$ [$Hphys $Hmi $Hcc $Hrc0 $HG $Hgates HTp] as %err %s' %B ⟨Hphys, HGo, %HBb, Hrcb, %Hend, %Hwf', %Hfr, -, %Hpk, %Hlead, %Hst, Herr⟩
    · dsimp only [ghostIn]; iexact HTp
    obtain ⟨recv, Hrecv, Hrl, Hstep⟩ := Hst
    ihave HGo := stepOutG_of_ne c m s _ (by rw [Hty]; w32_ne) (by rw [Hty]; w32_ne) $$ HGo
    unfold ncfupd
    iintro Hnc
    imod gate_close_mid γ md c id m ents ctx s R Gout s' B recv (fun _ => Hstep) (by end_mk) (by ack_ty) $$ Hclose HGo
      with ⟨Hgh, HGq, %Hot⟩
    have Hng : s'.gh = s.gh ∧ s'.logst.storage = s.logst.storage := Hfr.1.nsst
    ihave Hres : |={⊤}=> notCrashed ∗ ∃ md', ⌜md.StepOut c id m s s' md'⌝ ∗ ownStepGhost γ md' c id s'
      $$ [Hnc Hgh Htks Hlc Hrcb]
    · icases Hgh with (⟨%Hat, Hgs⟩ | ⟨%s1, %Hmid, Hgs⟩)
      · iunfold ownStepGhost at Hgs
        icases Hgs with ⟨Hghost, Hrest⟩
        by_cases hl : s.gh.tr.isSome ∧ s.role = .leader
        · -- (slice 23a) the tickets lent and the ghost state back at `s`: the proposal dropped
          have Hst0 := (Hlead hl.2 (Hcon hl.1)).2 (Hat hl.1 Hty hl.2 (Hcon hl.1))
          iapply ghost_step_md0 γ md c id m s s' Hst0
            (fun _ _ _ _ hmd _ HI => Hpre.dynHyp (fun h => absurd (Hty.symm.trans h) (by w32_ne))
              (fun h => absurd (Hty.symm.trans h) (by w32_ne)) hmd HI) Hng Hot $$ Hnc Hlc Hghost Hrest
        ihave Htks := Htks $$ %hl
        -- the receipt of the bound: the last index's, or the appended batch's
        ihave #HrcB : ⧖ (B.toNat - γ.reBoot.length) $$ [Hrcb]
        · by_cases hlt : plogLastIndexZ (toPState s).base (toPState s).log < B
          · ihave #H := Hrcb $$ %hlt
            have Hpl : plogLastIndexZ (toPState s).base (toPState s).log =
                plogLastIndexZ s.logst.prev (s.logst.sents ++ s.logst.uents) := rfl
            iapply (preceipt_mono (GF := GF) (show B.toNat - γ.reBoot.length ≤
              ((plogLastIndexZ s.logst.prev (s.logst.sents ++ s.logst.uents)).toNat
                - γ.reBoot.length) + ents.length by omega))
            iexact H
          · iapply (preceipt_mono (GF := GF) (show B.toNat - γ.reBoot.length ≤
              (plogLastIndexZ (toPState s).base (toPState s).log).toNat - γ.reBoot.length by omega))
            iexact Hrc0
        have Hcnt : rdCount recv = 0 := by
          unfold rdCount; rw [List.countP_eq_zero]
          intro x hx; rw [Hrecv x hx]; simp [absMsg, absMsgFrom]
        imod rdCred_zero (GF := GF) γ with Hz
        iapply ghost_step_mdN γ md c id m s s' _ recv 0 B HBb.2.2 Hrecv Hstep
          (fun _ _ _ _ hmd _ HI => Hpre.dynHyp (fun h => absurd (Hty.symm.trans h) (by w32_ne))
            (fun h => absurd (Hty.symm.trans h) (by w32_ne)) hmd HI)
          (by omega) Hng Hot $$ Hnc HrcB Hm' Hz [Htks] Hlc Hghost Hrest
        -- (2026-10-19, D21 M6) the proposal's tickets, for the step that appends or forwards it
        iapply msgsTks_recv γ _ recv Hrecv Hrl
        unfold msgTks
        simp only [absMsg, absMsgFrom, ↓reduceIte]
        iexact Htks
      · -- (slice 23a) the ghost state back at the proposed state: the broadcast from there, the mode
        -- unchanged (a proposal moves no ghost part), the whole step the model's witness
        obtain ⟨-, hrole, hnc, rfl, hlog⟩ :=
          Hmid.resolve_right (fun h => h.elim (fun h => absurd (Hty.symm.trans h.1) (by w32_ne)) (fun h => absurd (Hty.symm.trans h.1) (by w32_ne)))
        obtain ⟨Hst2, Hbnd⟩ := (Hlead hrole hnc).1 hlog
        iunfold ownStepGhost at Hgs
        icases Hgs with ⟨Hghost, Hrest⟩
        have Hb1 : plogLastIndexZ (toPState (proposed id s ents)).base (toPState (proposed id s ents)).log
            + 2 ^ 61 < 2 ^ 64 := by
          simp only [plogLastIndexZ, toPState] at Hbnd ⊢; rw [hlog]; exact Hbnd
        ihave H2 := ghost_step_md0 γ md c id m (proposed id s ents) s' Hst2
          (fun _ _ _ _ hmd _ HI => (gmodePre_prop_leader (md := md) (ents := ents) Hty (proposed_role id s ents hrole) Hb1
              (Hpre.tie.nonfol (by rw [hrole]; decide) _)).dynHyp
            (fun h => absurd (Hty.symm.trans h) (by w32_ne))
            (fun h => absurd (Hty.symm.trans h) (by w32_ne)) hmd HI)
          ⟨Hng.1.trans (proposed_gh id s ents).symm, Hng.2.trans (proposed_storage id s ents).symm⟩
          (outTrStep_proposed id s ents s' Hot) $$ Hnc Hlc Hghost Hrest
        iapply fupd_wand_right
        isplitl [H2]
        · iexact H2
        iintro ⟨Hnc, %md2, %Hout2, Hghost⟩
        have Hmd2 : md2 = md := stepOut_prop_md Hty Hout2
        subst Hmd2
        iframe Hnc
        iexists md2
        iframe Hghost
        ipureintro
        exact stepOut_of_stepCD_prop Hstep Hty (fun dec c0 h0 g hmd =>
          Hpre.dynHyp (fun h => absurd (Hty.symm.trans h) (by w32_ne))
            (fun h => absurd (Hty.symm.trans h) (by w32_ne)) hmd (Hdyn0 dec c0 h0 g hmd))
    imod Hres with ⟨Hnc, %md', %Hout, Hghost⟩
    imodintro
    iframe Hnc
    iapply HΦ $$ %err %s' %c %md'
    iframe Hphys Hghost HGq
    isplitr
    · ipureintro; exact Hwf'
    isplitr
    · ipureintro; exact Hout
    isplitr
    · ipureintro; exact fun _ => rfl
    isplitr
    · ipureintro
      exact ⟨fun _ _ => ⟨Hfr.1, fun _ => Hfr.2, fun h => absurd h (by first | (rw [HtyA]; w32_ne) | (rw [Hty]; w32_ne)),
          fun h => absurd h (by rw [Hty]; w32_ne)⟩,
        fun h => absurd h (by rw [Hty]; w32_ne)⟩
    isplitr
    · ipureintro; exact fun _ _ _ _ _ => NetFrame.toAk ⟨Hfr.2, Hfr.1.2.2.2.1, Hfr.1.2.2.1, Hfr.1.2.2.2.2.1, Hfr.1.2.2.2.2.2.1, Hfr.1.2.2.2.2.2.2.1, Hfr.1.2.2.2.2.2.2.2.1, Hfr.1.2.2.2.2.2.2.2.2.1, Hfr.1.2.2.2.2.2.2.2.2.2.2.1, Hfr.1.2.2.2.2.2.2.2.2.2.2.2⟩
    isplitr
    · ipureintro; exact fun h => absurd h (by rw [Hty]; w32_ne)
    isplitr
    · ipureintro; exact fun _ => TermStep.of_local Hfr.1 Hpk
    isplitr
    · ipureintro; resp_other
    isplitr
    · ipureintro; exact fun h => absurd h (by rw [Hty]; w32_ne)
    isplitr
    · ipureintro
      exact ⟨fun h => absurd h (by rw [Hty]; w32_ne),
        fun _ _ => LogG.of_stepC Hstep.1 (fun x hx => by rw [Hrecv x hx]; simp [absMsg, absMsgFrom])⟩
    icases Herr with (%Herr | #Hd)
    · ileft; ipureintro; exact Herr
    · iright; iframe Hd; ipureintro; exact Hty
  -- every other type: the postcondition is `stepPost`
  simp only [ite_eq_right Hty]
  have HnP : m.Type' ≠ MsgProp := Hty
  -- and the entries are read-only: the `by_cases` reduced `"Hents"`'s
  -- `if m.Type' = MsgProp`
  iclear Hents
  -- the two storage acknowledgements (2026-10-05), before the conversion to `stepPost`
  -- below: their postcondition also says what is kept of the physical state
  -- (`LocalStepOk`, 2026-10-09)
  by_cases HtyA : m.Type' = MsgStorageAppendResp
  · obtain ⟨Hsnp, Hle, Hstok, Hghoff⟩ := Hsar HtyA
    rcases Option.eq_none_or_eq_some sn with Hsn | ⟨sv, Hsv⟩
    · -- MsgStorageAppendResp without a snapshot: `stableTo`, invisible to the protocol.
      have Hstok' : m.Term' = W64 0 ∨ m.Term' = s.term → m.Index' ≠ W64 0 →
          StableOk s.logst (entryID.mk m.LogTerm' m.Index') := by
        intro a b; have := Hstok a b; rw [Hsn] at this; exact this
      ihave Hmi := msgInC_msgIn _ _ _ _ $$ Hmi
      ihave HG := gate_open γ md c id s R $$ Hghost Hrest HG
      wp_apply (raft.Step.wp_proofMsgStorageAppendRespNone (B := plogLastIndexZ (toPState s).base (toPState s).log) P Q c r id s ml m sn ctx rs ents
          (ghostIn γ md c id s R) HtyA Hsn Hle Hstok' Hghoff Hwf)
        $$ [$Hphys $Hmi $HG $Hgates]
        as %err %s' ⟨Hphys, %Hwf', %Hfr, %Happ0, %Hpk, %Hst, %Herr, %Hack, HGo⟩
      unfold ncfupd
      iintro Hnc
      imod gate_close γ md c id m ents ctx s R Gout s' (plogLastIndexZ (toPState s).base (toPState s).log) [] (fun _ => Hst) (by end_ty) (by first | (rw [Hty]; w32_ne) | exact Hty | exact HnP) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne)) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne) | exact Hn.2.1 | exact HnA) (fun _ _ => Hack) $$ Hclose HGo
        with ⟨Hghost, Hrest, HGq, %Hot⟩
      imod ghost_step_md0 γ md c id m s s' Hst
        (fun _ _ _ _ hmd _ HI => Hpre.dynHyp (fun h => absurd (HtyA.symm.trans h) (by w32_ne))
          (fun h => absurd (HtyA.symm.trans h) (by w32_ne)) hmd HI) Hfr.1.nsst Hot
        $$ Hnc Hlc Hghost Hrest with ⟨Hnc, %md', %Hout, Hghost⟩
      imodintro
      iframe Hnc
      iapply HΦ $$ %err %s' %c %md'
      iframe Hphys Hghost HGq
      isplitr
      · ipureintro; exact Hwf'
      isplitr
      · ipureintro; exact Hout
      isplitr
      · ipureintro; exact fun _ => rfl
      isplitr
      · ipureintro
        exact ⟨fun _ _ => ⟨Hfr.1, fun _ => Hfr.2, fun h => absurd h (by first | (rw [HtyA]; w32_ne) | (rw [Hty]; w32_ne)),
          fun _ => Happ0⟩,
          fun _ sv h => absurd (Hsn.symm.trans h) (by simp)⟩
      isplitr
      · ipureintro; exact fun _ _ _ _ _ => NetFrame.toAk ⟨Hfr.2, Hfr.1.2.2.2.1, Hfr.1.2.2.1, Hfr.1.2.2.2.2.1, Hfr.1.2.2.2.2.2.1, Hfr.1.2.2.2.2.2.2.1, Hfr.1.2.2.2.2.2.2.2.1, Hfr.1.2.2.2.2.2.2.2.2.1, Hfr.1.2.2.2.2.2.2.2.2.2.2.1, Hfr.1.2.2.2.2.2.2.2.2.2.2.2⟩
      isplitr
      · ipureintro; exact fun h => absurd h (by rw [HtyA]; w32_ne)
      isplitr
      · ipureintro; exact fun _ => TermStep.of_local Hfr.1 Hpk
      isplitr
      · ipureintro; exact RespStep.of_type (by rw [HtyA]; w32_ne) (by rw [HtyA]; w32_ne)
          (by rw [HtyA]; w32_ne)
      isplitr
      · ipureintro; exact fun h => absurd h (by rw [HtyA]; w32_ne)
      isplitr
      · ipureintro
        exact ⟨fun h => absurd h (by rw [HtyA]; w32_ne),
          fun _ _ => LogG.of_stepC Hst.1 (fun _ h => absurd h List.not_mem_nil)⟩
      ileft; ipureintro; exact Herr
    · -- (D22 S-d2) with a snapshot: `appliedSnap` (after `stableTo` in the current-term arm),
      -- invisible to the protocol, in the static mode
      subst Hsv
      obtain ⟨Hhit, Hle', Hrole, Hmode, Hsxp, Hkxp⟩ := Hsnp sv rfl
      have Hscope : SnapScope sv sv.Metadata'.ConfState'.lists := by
        rcases Hmode with ⟨-, h⟩ | h
        · exact h.1
        · cases md with
          | static => exact h.elim
          | dyn => exact h.1
      -- (2026-10-28, stage U0) `appliedSnap`'s rebuild: a follower's tally is empty
      ihave %Hfv0 := ownRaftGhost_follower_votes γ id (toPState s) $$ Hghost
      have Hvotes : s.votes = ∅ := followerVotesOk_phys s Hfv0 Hrole
      ihave Hmi := msgInC_msgIn _ _ _ _ $$ Hmi
      have Htr0 : s.gh.tr = none := Hsartr HtyA (by simp)
      ihave HG := gate_open γ md c id s R $$ Hghost Hrest HG
      wp_apply (raft.Step.wp_proofMsgStorageAppendRespSnap P Q c r id s ml m sv ctx rs ents
          (ghostIn γ md c id s R) HtyA Hhit Hle'
          Hrole Hvotes Hscope Hle Hstok Hghoff Hwf Hsxp Hkxp Htr0)
        $$ [$Hphys $Hmi $HG $Hgates] as %err ⟨Hphys, %Herr, HGo⟩
      icases Hphys with ⟨%prs, %pvs, %il, Hphys⟩
      -- (slice 12) closed at the state the branch returns
      obtain ⟨Hp1, Hp2, Hp3, Hp4, Hp5⟩ := ackSnapLog_proto s.logst m s.term sv
      have Hps : toPState { s with logst := ackSnapLog s.logst m s.term sv, progress := prs,
                                   prvals := pvs, isLearner := il } = toPState s := by
        simp only [toPState, Hp1, Hp2, Hp3, Hrole]; rfl
      unfold ncfupd
      iintro Hnc
      imod gate_close γ md c id m ents ctx s R Gout
          { s with logst := ackSnapLog s.logst m s.term sv, progress := prs, prvals := pvs,
                   isLearner := il } (plogLastIndexZ (toPState s).base (toPState s).log) []
          (fun h => by rw [Htr0] at h; cases h) (by end_ty) (by first | (rw [Hty]; w32_ne) | exact Hty | exact HnP)
          (by rw [HtyA]; w32_ne) (by rw [HtyA]; w32_ne)
        (fun _ _ => ⟨Hps, rfl, rfl, rfl, rfl, rfl⟩) $$ Hclose HGo with ⟨Hghost, Hrest, HGq, -⟩
      -- the node at the snapshot's configuration: statically `SnapAckOk`, (2026-10-28, stage U3)
      -- dynamically `SnapAckDyn` (`StepR.applySnap`)
      obtain ⟨Hsa1, Hsa2⟩ := ackSnapLog_snapAck s.logst m s.term sv
      have Hmode' : (md.isDyn = false ∧ CfgStatic γ (snapCfg sv sv.Metadata'.ConfState'.lists) ∧
            TrackedOk γ (snapCfg sv sv.Metadata'.ConfState'.lists) id) ∨
          (∃ dec c0 h0 g, md = .dyn dec c0 h0 g ∧
            s.role = .follower ∧
            (ackSnapLog s.logst m s.term sv).applied = sv.Metadata'.Index' ∧
            uint.Z s.logst.applied < uint.Z sv.Metadata'.Index' ∧
            uint.Z sv.Metadata'.Index' ≤ uint.Z s.logst.prev.index' ∧
            ((ackSnapLog s.logst m s.term sv).snap = none →
              sv.Metadata'.Index' = s.logst.prev.index') ∧
            ∃ cs', cfgFold (effDec dec g.decs) c0 (g.fp.take (uint.nat sv.Metadata'.Index')) = some cs' ∧
              cs'.cfg = snapCfg sv sv.Metadata'.ConfState'.lists) := by
        rcases Hmode with ⟨h1, h2⟩ | h
        · exact .inl ⟨h1, h2.2⟩
        · right
          cases md with
          | static => exact h.elim
          | dyn dec c0 h0 g =>
            obtain ⟨-, Hlt, Hsn, cs', Hf, Hc⟩ := h
            refine ⟨dec, c0, h0, g, rfl, Hrole, ?_, Hlt, Hle', fun h => Hsn (Hsa2 h), cs', Hf, Hc⟩
            rw [Hsa1]; unfold w64Max; split <;> word
      imod ghost_step_snapack γ md c (snapCfg sv sv.Metadata'.ConfState'.lists) id m s
        { s with logst := ackSnapLog s.logst m s.term sv, progress := prs, prvals := pvs,
                 isLearner := il } sv.Metadata'.Index' HtyA Hps rfl ⟨rfl, Hp4⟩ Hmode'
        $$ Hnc Hlc Hghost Hrest with ⟨Hnc, %md', ⟨%Hout, %Hmd'⟩, Hghost⟩
      imodintro
      iframe Hnc
      iapply HΦ $$ %err %_ %_ %md'
      iframe Hphys Hghost HGq
      isplitr
      · ipureintro; exact Hwf
      isplitr
      · ipureintro; exact Hout
      isplitr
      · ipureintro; exact fun h => absurd (h HtyA) (by simp)
      isplitr
      · ipureintro
        exact ⟨fun h => absurd (h HtyA) (by simp),
          fun _ sv' h => by cases h; exact ⟨rfl, ⟨prs, pvs, il, rfl⟩, Hmd'⟩⟩
      isplitr
      · ipureintro; exact fun _ _ _ h _ => absurd (h HtyA) (by simp)
      isplitr
      · ipureintro; xwf_ne
      isplitr
      · ipureintro
        obtain ⟨Hk1, Hk2⟩ := ackSnapLog_keep s.logst m s.term sv
        exact fun _ => TermStep.of_term rfl (fun _ => Hp5)
          ⟨fun h => ⟨rfl, .inl ⟨h, Hp1, Hp2, Hp3, Hk1, Hk2⟩⟩, fun h1 h2 => ⟨h1, fun hn => h2 (Hk1 hn)⟩,
            fun h1 h2 => absurd h2 h1⟩
      isplitr
      · ipureintro; exact RespStep.of_type (by rw [HtyA]; w32_ne) (by rw [HtyA]; w32_ne)
          (by rw [HtyA]; w32_ne)
      isplitr
      · ipureintro; exact fun h => absurd h (by rw [HtyA]; w32_ne)
      isplitr
      · ipureintro
        exact ⟨fun h => absurd h (by rw [HtyA]; w32_ne), fun _ _ => LogG.of_toPState Hps⟩
      ileft; ipureintro; exact Herr
  by_cases HtyB : m.Type' = MsgStorageApplyResp
  · -- MsgStorageApplyResp: `appliedTo`, and (2026-10-29, stage U5) a leader's automatic leave,
    -- whose proposal is received (`recv`) when appended: `isMessage_leave`, no ticket.
    -- `Hents` is already read-only: the `MsgProp` case split reduced its `if`
    ihave %HlnzB : ⌜s.role = .leader → s.term ≠ W64 0⌝ $$ [Hghost]
    · by_cases hl : s.role = .leader
      · ihave %H := ownRaftGhost_term_nz γ id (toPState s)
          (by rw [toPState_role, hl]; decide) $$ Hghost
        ipureintro; exact fun _ => H
      · ipureintro; exact fun h => absurd h hl
    ihave ⟨#Hlr, %HL⟩ := ownRaftGhost_lastRec γ id (toPState s) $$ Hghost
    imod lastRec_receipt γ _ $$ Hlr with #Hrc0
    ihave Hmi := msgInC_msgIn _ _ _ _ $$ Hmi
    ihave HG := gate_open γ md c id s R $$ Hghost Hrest HG
    wp_apply (raft.Step.wp_proofMsgStorageApplyResp P Q c r id s ml m sn ctx rs ents _ (ghostIn γ md c id s R)
        HtyB (Hsapr HtyB) (Happly HtyB) Hwf HlnzB HL (Hsaptr HtyB)) $$ [$Hphys $Hmi $Hrc0 $HG $Hgates]
      as %err %s' %B %recv ⟨Hphys, %Hwf', %Hfr, %Hpk, %Hrecv, %HBb, Hrcb, %Hst, %Happ', %Happ2,
        %Herr, %Hack, HGo⟩
    unfold ncfupd
    iintro Hnc
    imod gate_close γ md c id m ents ctx s R Gout s' B recv (fun _ => Hst) (by end_ty) (by first | (rw [Hty]; w32_ne) | exact Hty | exact HnP) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne)) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne) | exact Hn.2.1 | exact HnA) (fun h _ => Hack h) $$ Hclose HGo
      with ⟨Hghost, Hrest, HGq, %Hot⟩
    -- the receipt of the bound: the last index's, or the leave's entry's
    ihave #HrcB : ⧖ (B.toNat - γ.reBoot.length) $$ [Hrcb]
    · by_cases hlt : plogLastIndexZ (toPState s).base (toPState s).log < B
      · ihave #H := Hrcb $$ %hlt
        have Hpl : plogLastIndexZ (toPState s).base (toPState s).log =
            plogLastIndexZ s.logst.prev (s.logst.sents ++ s.logst.uents) := rfl
        iapply (preceipt_mono (GF := GF) (show B.toNat - γ.reBoot.length ≤
          ((plogLastIndexZ s.logst.prev (s.logst.sents ++ s.logst.uents)).toNat
            - γ.reBoot.length) + 1 by
            have := HBb.2.1
            omega))
        iexact H
      · iapply (preceipt_mono (GF := GF) (show B.toNat - γ.reBoot.length ≤
          (plogLastIndexZ (toPState s).base (toPState s).log).toNat - γ.reBoot.length by omega))
        iexact Hrc0
    have Hcnt : rdCount recv = 0 := by
      unfold rdCount; rw [List.countP_eq_zero]
      intro x hx; rw [Hrecv.1 x hx]; simp [leaveAbs, absMsg, absMsgFrom]
    imod rdCred_zero (GF := GF) γ with Hz
    -- (2026-11-12, G3 (a)) the leave, received only at an untraced node (`NsLink`), is legitimately
    -- sent there (`isMessage_leave`)
    icases ghostRest_nsLink γ md c id s $$ Hrest with ⟨%Hnl, Hrest⟩
    ihave #Hml : iprop([∗list] x ∈ recv, recvMsg (GF := GF) γ x) $$ []
    · by_cases hr : recv = []
      · subst hr
        iapply (BigSepL.bigSepL_nil (Φ := fun _ x => recvMsg (GF := GF) γ x)).2
        iempintro
      · ihave #Hl0 := isMessage_leave (GF := GF) γ (Hnl.trace_none (Hrecv.2.2 hr))
        ihave #Hl := recvMsg_of_ne γ leaveAbs (by simp [leaveAbs, absMsg, absMsgFrom]) $$ Hl0
        iapply (BigSepL.bigSepL_intro (P := iprop(□ recvMsg (GF := GF) γ leaveAbs))
          (fun k x hx => by
            rw [Hrecv.1 x (List.mem_of_getElem? hx)]
            exact intuitionistically_elim))
        iexact Hl
    imod ghost_step_mdL γ md c id m s s' recv 0 B HBb.2.2 Hst
      (fun _ _ _ _ hmd _ HI => Hpre.dynHyp (fun h => absurd (HtyB.symm.trans h) (by w32_ne))
        (fun _ => Happ') hmd HI)
      (by omega) Hfr.1.nsst Hot $$ Hnc HrcB Hml Hz [] Hlc Hghost Hrest with ⟨Hnc, %md', %Hout, Hghost⟩
    · iapply msgsTks_recv γ _ recv Hrecv.1 Hrecv.2.1
      iapply msgTks_leave
    imodintro
    iframe Hnc
    iapply HΦ $$ %err %s' %c %md'
    iframe Hphys Hghost HGq
    isplitr
    · ipureintro; exact Hwf'
    isplitr
    · ipureintro; exact Hout
    isplitr
    · ipureintro; exact fun _ => rfl
    isplitr
    · ipureintro
      exact ⟨fun _ _ => ⟨Hfr.1, fun H => Hfr.2 (H HtyB), fun _ => Happ2,
          fun h => absurd h (by rw [HtyB]; w32_ne)⟩,
        fun h => absurd h (by rw [HtyB]; w32_ne)⟩
    isplitr
    · ipureintro; exact fun _ h => absurd HtyB h
    isplitr
    · ipureintro; xwf_ne
    isplitr
    · ipureintro; exact fun _ => TermStep.of_local Hfr.1 Hpk
    isplitr
    · ipureintro; exact RespStep.of_type (by rw [HtyB]; w32_ne) (by rw [HtyB]; w32_ne)
        (by rw [HtyB]; w32_ne)
    isplitr
    · ipureintro; exact fun h => absurd h (by rw [HtyB]; w32_ne)
    isplitr
    · ipureintro
      exact ⟨fun h => absurd h (by rw [HtyB]; w32_ne),
        fun _ _ => LogG.of_stepC Hst.1 (fun x hx => by
          rw [Hrecv.1 x hx]; simp [leaveAbs, absMsg, absMsgFrom])⟩
    ileft; ipureintro; exact Herr
  by_cases Hns : m.Type' = MsgSnap
  · -- MsgSnap: `dispatch_Snap`, with the snapshot from `"Hsnap"` (either mode since 2026-10-14,
    -- stage B8); (2026-10-20, D22 S-c) its continuation `snapPost`, with the snapshot's frame
    ihave HΦs : ▷ snapPost γ md c r id s m sn Gout Φ $$ [HΦ Hlc]
    · inext
      unfold snapPost
      iframe Hlc
      iintro %err %s' %c' %md' ⟨Hphys, Hghost, %Hwf', %Href, %Hresp', %Hsf, %Herr, HG⟩
      iapply HΦ $$ %err %s' %c' %md'
      iframe Hphys Hghost HG
      ihave Herr' : (⌜err = interface.nil⌝ ∨
          (⌜m.Type' = MsgProp⌝ ∗ globalAddr ErrProposalDropped ↦□ err) : IProp GF) $$ []
      · ileft; ipureintro; exact Herr
      iframe Herr'
      ipureintro
      exact ⟨Hwf', Href, fun _ => Hsf.2.1,
        ⟨fun _ Hl => by rcases Hl with h | h | h <;> contradiction,
         fun h => absurd h (by rw [Hns]; w32_ne)⟩,
        fun h => absurd Hns h, by xwf_ne, fun h => absurd Hns h, Hresp',
        fun _ => ⟨Hsf.1, Hsf.2.2⟩,
        ⟨fun h => absurd h (by rw [Hns]; w32_ne), fun _ h => absurd Hns h⟩⟩
    icases Hsnap $$ %Hns with ⟨%sv, %scfg, %Hsc, #Hm', #Hdat⟩
    obtain ⟨Hsn, Hcl, Hidx⟩ := Hsc
    have Hnsf : s.gh.ns = false := Hnsx Hns
    ihave Hmi := msgInC_msgIn _ _ _ _ $$ Hmi
    -- (2026-12-01, T2 phase 4b) the snapshot's F3
    ihave #Hf3s : msgF3 (GF := GF) γ (absSnap m sv scfg) $$ []
    · rw [Hcl]
      iapply Hf3 $$ %(absSnap m sv sv.Metadata'.ConfState'.lists)
        %(Or.inr (Or.inr ⟨sv, by rw [Hns]; exact mtypeOf_MsgSnap, Hsn, rfl⟩))
    iapply dispatch_Snap P Q γ md c r id s ml m ents sn ctx rs sv scfg Φ R Gout Hwf Hns (Hsnapt Hns) Hidx Hsn Hcl Hnsf
      (Hsnaptr Hns) Hpre.tie $$ Hinit Hphys Hghost Hrest Hmi Hm' Hf3s Hdat HG Hgates Hclose HΦs
  -- (D22 S-d3b, 2026-10-21) MsgApp: `dispatch_App`, with the truncation's mark (`AppTrunc`), which
  -- `stepPost` does not carry
  by_cases HtyApp : m.Type' = MsgApp
  · have Hdh : ∀ s', DynHypFor md c m s s' := fun _ _ _ _ _ hmd _ HI =>
      Hpre.dynHyp Hns (fun h => absurd h HtyB) hmd HI
    ihave HΦa : ▷ stepPostT γ md c r id s m (AppTrunc m ents s) Gout Φ $$ [HΦ Hlc]
    · inext
      unfold stepPostT
      iframe Hlc
      iintro %err %s' %c' %md' ⟨Hphys, Hghost, %Hwf', %Href, %Hc', %Hfr', %Htm', %Hresp', %Htr,
        Herr, HG⟩
      iapply HΦ $$ %err %s' %c' %md'
      iframe Hphys Hghost Herr HG
      ipureintro
      exact ⟨Hwf', Href, fun _ => Hc' Hns, ⟨fun _ Hl => by rcases Hl with h | h | h <;> contradiction,
          fun h => absurd h HtyA⟩,
        fun h _ _ _ _ => (Hfr' h).toAk, by xwf_ne, Htm', Hresp',
        fun h => absurd h Hns, ⟨fun _ => Htr, fun h => absurd HtyApp h⟩⟩
    ihave #Hm' := Hmsg0 $$ %MsgType.app %(by rw [HtyApp]; exact mtypeOf_MsgApp) %(by decide)
    -- (2026-12-01, T2 phase 4b) the append's F3 (at no context: `msgF3` reads none)
    ihave #Hf3a : msgF3 (GF := GF) γ (absMsg .app m ents) $$ []
    · rw [← msgF3_absMsg_ctx γ .app m ents ctx]
      iapply Hf3 $$ %(absMsg .app m ents ctx)
        %(Or.inr (Or.inl ⟨.app, by rw [HtyApp]; exact mtypeOf_MsgApp, by decide, rfl⟩))
    rw [isMessage_absMsg_ctx γ .app m ents ctx (And.intro (by decide) (by decide))]
    ihave Hmi := msgInC_moves (by rw [HtyApp]; decide) _ _ _ $$ Hmi
    iapply dispatch_App P Q γ c r id s ml m ents sn ctx rs Φ R Gout md Hdh Hwf HtyApp (Happ HtyApp)
      $$ Hinit Hphys Hghost Hrest Hmi Hm' Hf3a HG Hgates Hclose HΦa
  -- (raft-final phase 2, 2026-10-29) leader transfer: a request. Before the conversion to
  -- `stepPost`: a follower with a leader records it and its term in `NGhost.xw` (the forward's
  -- witness, `ownStepGhost_xw_record`), which `NetFrame` does not allow (`"%Hxwframe"`).
  by_cases HtyX : m.Type' = MsgTransferLeader
  · obtain ⟨Hent, Hctx0, Hzf⟩ := Hrest.2.2 HtyX
    have Hdh1 : ∀ (X Y : GSet (w64 × w64)) (b : Bool) (Z : GSet w64) s',
        DynHypFor md c m { s with gh := { s.gh with xw := X, xt := Y, xs := b, xsrc := Z } } s' :=
      fun X Y b Z _ _ _ _ _ hmd _ HI =>
        GMode.Pre.dynHyp (s := { s with gh := { s.gh with xw := X, xt := Y, xs := b, xsrc := Z } }) Hpre Hns
          (fun h => absurd h HtyB) hmd HI
    ihave #Hsd := isMessage_stepdown (GF := GF) γ id m
    ihave %Hlok0 := ownRaftGhost_lead_ok γ id (toPState s) $$ Hghost
    have Hlok : s.role = .follower → s.lead ≠ id := by
      intro Hf
      rw [← toPState_lead_nonpre s (by rw [Hf]; decide)]
      apply Hlok0
      rw [toPState_role, Hf]; decide
    -- (2026-10-29, stage U7) a leader's term past `0`, for `send`'s stamp (`stepLeader`'s premise)
    have HLT_lem : ⊢ ownRaftGhost (GF := GF) γ id (toPState s) md.isDyn -∗
        ⌜s.role = .leader → s.term ≠ W64 0⌝ := by
      iintro Hg
      by_cases hl : s.role = .leader
      · ihave %H := ownRaftGhost_term_nz γ id (toPState s)
          (by rw [toPState_role, hl]; decide) $$ Hg
        ipureintro; exact fun _ => H
      · ipureintro; exact fun h => absurd h hl
    ihave %HLT := HLT_lem $$ Hghost
    -- (antithesis parity B1, option (b)) at a leader, a transferee whose `Match` is the last index:
    -- its acknowledgement at the leader's term (`matchedOk`), of an index past `0` (`campOwn`), the
    -- witness of the `MsgTimeoutNow` the step sends it (`NGhost.xt`)
    icases ownRaftPhysC_prvals_ok c r id s $$ Hphys with ⟨-, %Hnw, Hphys⟩
    ihave ⟨#Hxwit, Hghost⟩ : (□ (⌜s.role = .leader ∧ m.From' ≠ id ∧
          (prvalsMatch s.prvals !! m.From').getD (W64 0) = logLast s.logst⌝ -∗
          ∃ i : w64, ⌜uint.Z i ≠ 0⌝ ∗ isAcked (GF := GF) γ m.From' s.term i)) ∗
        ownRaftGhost γ id (toPState s) md.isDyn $$ [Hghost]
    · by_cases HcX : s.role = .leader ∧ m.From' ≠ id ∧
          (prvalsMatch s.prvals !! m.From').getD (W64 0) = logLast s.logst
      · obtain ⟨hl, hne, hmt⟩ := HcX
        icases ownRaftGhost_leader_last1 γ id (toPState s) $$ Hghost with ⟨%HL1, Hghost⟩
        have hz : uint.Z (logLast s.logst) ≠ 0 := by
          have H := HL1 (by rw [toPState_role, proleRole_leader]; exact hl)
          rw [Hnw.logLast_Z]
          simp only [toPState, plogLastIndexZ, List.length_append] at H
          push_cast at H
          omega
        have hlk : (toPState s).matched !! m.From' = some (logLast s.logst) := by
          have h0 : logLast s.logst ≠ W64 0 := fun h => hz (by rw [h]; rfl)
          simp only [toPState, hl, ↓reduceIte]
          exact xt_lookup_of_getD hmt h0
        icases ownRaftGhost_matched_ack γ id (toPState s) m.From' (logLast s.logst)
            (by rw [toPState_role, proleRole_leader]; exact hl) hne hlk $$ Hghost with ⟨#Hak, Hghost⟩
        rw [show (toPState s).term = s.term from rfl]
        isplitl []
        · imodintro
          iintro %_
          iexists logLast s.logst
          isplitl []
          · ipureintro; exact hz
          · iexact Hak
        · iexact Hghost
      · isplitl []
        · imodintro
          iintro %h
          exact absurd h HcX
        · iexact Hghost
    ihave Hg : ownStepGhost γ md c id s $$ [Hghost Hrest]
    · iunfold ownStepGhost; iframe
    -- the stamped request's refutation, from its witness
    ihave ⟨%Htr, Hg⟩ : ⌜m.Term' ≠ W64 0 → m.Term' = s.term → s.role = .follower →
        s.lead = W64 0⌝ ∗ ownStepGhost γ md c id s $$ [Hg]
    · by_cases Hz : m.Term' = W64 0
      · iframe Hg; ipureintro; intro h; exact absurd Hz h
      · ihave #Hxl := Hxfer $$ %(And.intro HtyX Hz)
        icases ownStepGhost_xferRefute γ md c id s m.Term' $$ [Hg Hxl] with ⟨%H, Hg⟩
        · iframe Hg Hxl
        iframe Hg; ipureintro; exact fun _ => H
    -- the record, at a follower with a leader: in the struct now; (2026-11-10, Q8 stage 1 slice 11)
    -- in the ghost state after the step (the ghost state is the caller's across the handler, at
    -- `s`), `Step`'s gates moved to the recorded state (`stepGates_xw`). (2026-11-24, #33 S4) And,
    -- at a follower or a leader (the roles whose step may forward the request or make a transferee),
    -- the request recorded as stepped (`NGhost.xs`, `ownRaftPhysC_set_xs`, `ownStepGhost_set_xs`).
    -- (antithesis parity B1, transfer source) and, at a follower or a leader, the request's sender
    -- (`NGhost.xsrc`, `ownRaftPhysC_xsrc_record`, `ownStepGhost_set_xsrc`): `send`'s transfer clause
    ihave ⟨%X, %Y, %b, %Z, %HX, %HXg, %Hxo, %HYx, %Hxsb, %HZg, %HZo, Hgrec, Hphys, Hgates⟩ :
        ∃ (X Y : GSet (w64 × w64)) (b : Bool) (Z : GSet w64),
        ⌜∀ p, p ∈ s.gh.xw → p ∈ X⌝ ∗
        ⌜∀ p, p ∈ X → p ∈ s.gh.xw ∨ (p = (s.lead, s.term) ∧ s.role = .follower ∧ s.lead ≠ W64 0)⌝ ∗
        ⌜s.role = .follower → s.lead ≠ W64 0 → (X !! (s.lead, s.term)).isSome⌝ ∗
        ⌜s.role = .leader → m.From' ≠ id → (prvalsMatch s.prvals !! m.From').getD (W64 0) = logLast s.logst →
          (Y !! (m.From', s.term)).isSome⌝ ∗
        ⌜s.role = .follower ∨ s.role = .leader → b = true⌝ ∗
        ⌜∀ f, f ∈ Z → f ∈ s.gh.xsrc ∨ f = m.From'⌝ ∗
        ⌜s.role = .follower → s.lead ≠ W64 0 → (Z !! m.From').isSome⌝ ∗
        (ownStepGhost γ md c id s -∗
          ownStepGhost γ md c id { s with gh := { s.gh with xw := X, xt := Y, xs := b, xsrc := Z } }) ∗
        ownRaftPhysCV c c.voters r id { s with gh := { s.gh with xw := X, xt := Y, xs := b, xsrc := Z } } ∗
        stepGates c r id { s with gh := { s.gh with xw := X, xt := Y, xs := b, xsrc := Z } } m ents sn ctx rs
          (ghostIn γ md c id s R) nc
        $$ [Hphys Hgates]
    · by_cases Hrec : s.role = .follower ∧ s.lead ≠ W64 0
      · iexists insert (s.lead, s.term) s.gh.xw
        iexists s.gh.xt
        iexists true
        iexists insert m.From' s.gh.xsrc
        isplitr
        · ipureintro; intro p hp; exact (GMap.elem_of_insert_set _ _ _).2 (.inr hp)
        isplitr
        · ipureintro; intro p hp
          rcases (GMap.elem_of_insert_set _ _ _).1 hp with h | h
          · exact .inr ⟨h, Hrec.1, Hrec.2⟩
          · exact .inl h
        isplitr
        · ipureintro; intro _ _; exact (GMap.elem_of_insert_set _ _ _).2 (.inl rfl)
        isplitr
        · ipureintro; intro hl; exact absurd (Hrec.1.symm.trans hl) (by decide)
        isplitr
        · ipureintro; intro _; rfl
        isplitr
        · ipureintro; exact fun f hf => ((GMap.elem_of_insert_set _ _ _).1 hf).elim .inr .inl
        isplitr
        · ipureintro; intro _ _; exact (GMap.elem_of_insert_set _ _ _).2 (.inl rfl)
        isplitr
        · iintro Hg
          ihave Hg := ownStepGhost_xw_record γ md c id s Hrec.2 (by rw [Hrec.1]; decide) $$ Hg
          ihave Hg := ownStepGhost_set_xsrc γ md c id
            { s with gh := { s.gh with xw := insert (s.lead, s.term) s.gh.xw } } (insert m.From' s.gh.xsrc) $$ Hg
          iapply ownStepGhost_set_xs γ md c id
            { s with gh := { s.gh with xw := insert (s.lead, s.term) s.gh.xw, xsrc := insert m.From' s.gh.xsrc } } true $$ Hg
        isplitl [Hphys]
        · ihave Hphys := ownRaftPhysC_xw_record (c := c) (V := c.voters) r id s (s.lead, s.term) $$ Hphys
          ihave Hphys := ownRaftPhysC_xsrc_record (c := c) (V := c.voters) r id
            { s with gh := { s.gh with xw := insert (s.lead, s.term) s.gh.xw } } m.From' $$ Hphys
          iapply ownRaftPhysC_set_xs (c := c) (V := c.voters) r id
            { s with gh := { s.gh with xw := insert (s.lead, s.term) s.gh.xw, xsrc := insert m.From' s.gh.xsrc } } $$ Hphys
        iapply stepGates_xw c r id s m ents sn ctx rs _ _ s.gh.xt true _ HtyX (.inl Hrec.1) $$ Hgates
      · by_cases Hfl : s.role = .follower ∨ s.role = .leader
        · by_cases HcX : s.role = .leader ∧ m.From' ≠ id ∧
              (prvalsMatch s.prvals !! m.From').getD (W64 0) = logLast s.logst
          · -- (option (b)) a caught-up transferee at a leader: its acknowledgement recorded
            ihave #Hw := Hxwit $$ %HcX
            iexists s.gh.xw
            iexists insert (m.From', s.term) s.gh.xt
            iexists true
            iexists insert m.From' s.gh.xsrc
            isplitr
            · ipureintro; exact fun _ h => h
            isplitr
            · ipureintro; exact fun _ h => .inl h
            isplitr
            · ipureintro; exact fun h1 h2 => absurd ⟨h1, h2⟩ Hrec
            isplitr
            · ipureintro; intro _ _ _; exact (GMap.elem_of_insert_set _ _ _).2 (.inl rfl)
            isplitr
            · ipureintro; intro _; rfl
            isplitr
            · ipureintro; exact fun f hf => ((GMap.elem_of_insert_set _ _ _).1 hf).elim .inr .inl
            isplitr
            · ipureintro; intro _ _; exact (GMap.elem_of_insert_set _ _ _).2 (.inl rfl)
            isplitr
            · iintro Hg
              ihave Hg := ownStepGhost_xt_record γ md c id s (m.From', s.term) $$ Hw Hg
              ihave Hg := ownStepGhost_set_xsrc γ md c id
                { s with gh := { s.gh with xt := insert (m.From', s.term) s.gh.xt } } (insert m.From' s.gh.xsrc) $$ Hg
              iapply ownStepGhost_set_xs γ md c id
                { s with gh := { s.gh with xt := insert (m.From', s.term) s.gh.xt, xsrc := insert m.From' s.gh.xsrc } } true $$ Hg
            isplitl [Hphys]
            · ihave Hphys := ownRaftPhysC_xt_record (c := c) (V := c.voters) r id s (m.From', s.term) $$ Hphys
              ihave Hphys := ownRaftPhysC_xsrc_record (c := c) (V := c.voters) r id
                { s with gh := { s.gh with xt := insert (m.From', s.term) s.gh.xt } } m.From' $$ Hphys
              iapply ownRaftPhysC_set_xs (c := c) (V := c.voters) r id
                { s with gh := { s.gh with xt := insert (m.From', s.term) s.gh.xt, xsrc := insert m.From' s.gh.xsrc } } $$ Hphys
            iapply stepGates_xw c r id s m ents sn ctx rs _ s.gh.xw (insert (m.From', s.term) s.gh.xt) true _
              HtyX Hfl $$ Hgates
          · iexists s.gh.xw
            iexists s.gh.xt
            iexists true
            iexists insert m.From' s.gh.xsrc
            isplitr
            · ipureintro; exact fun _ h => h
            isplitr
            · ipureintro; exact fun _ h => .inl h
            isplitr
            · ipureintro; exact fun h1 h2 => absurd ⟨h1, h2⟩ Hrec
            isplitr
            · ipureintro; exact fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ HcX
            isplitr
            · ipureintro; intro _; rfl
            isplitr
            · ipureintro; exact fun f hf => ((GMap.elem_of_insert_set _ _ _).1 hf).elim .inr .inl
            isplitr
            · ipureintro; intro _ _; exact (GMap.elem_of_insert_set _ _ _).2 (.inl rfl)
            isplitr
            · iintro Hg
              ihave Hg := ownStepGhost_set_xsrc γ md c id s (insert m.From' s.gh.xsrc) $$ Hg
              iapply ownStepGhost_set_xs γ md c id
                { s with gh := { s.gh with xsrc := insert m.From' s.gh.xsrc } } true $$ Hg
            isplitl [Hphys]
            · ihave Hphys := ownRaftPhysC_xsrc_record (c := c) (V := c.voters) r id s m.From' $$ Hphys
              iapply ownRaftPhysC_set_xs (c := c) (V := c.voters) r id
                { s with gh := { s.gh with xsrc := insert m.From' s.gh.xsrc } } $$ Hphys
            iapply stepGates_xw c r id s m ents sn ctx rs _ s.gh.xw s.gh.xt true _ HtyX Hfl $$ Hgates
        · iexists s.gh.xw
          iexists s.gh.xt
          iexists s.gh.xs
          iexists s.gh.xsrc
          rw [show ({ s with gh := { s.gh with xw := s.gh.xw, xt := s.gh.xt, xs := s.gh.xs, xsrc := s.gh.xsrc } } : NState) = s from rfl]
          iframe Hphys Hgates
          isplitr
          · ipureintro; exact fun _ h => h
          isplitr
          · ipureintro; exact fun _ h => .inl h
          isplitr
          · ipureintro; exact fun h1 h2 => absurd ⟨h1, h2⟩ Hrec
          isplitr
          · ipureintro; exact fun hl => absurd (.inr hl) Hfl
          isplitr
          · ipureintro; exact fun h => absurd h Hfl
          isplitr
          · ipureintro; exact fun _ h => .inl h
          isplitr
          · ipureintro; exact fun hf => absurd (.inl hf) Hfl
          iintro Hg; iexact Hg
    iunfold ownStepGhost at Hg
    icases Hg with ⟨Hghost, Hrest⟩
    ihave HG := gate_open γ md c id s R $$ Hghost Hrest HG
    ihave HΦ : ▷ stepPost γ md c r id { s with gh := { s.gh with xw := X, xt := Y, xs := b, xsrc := Z } } m Gout Φ $$ [HΦ Hlc]
    · inext
      unfold stepPost
      iframe Hlc
      iintro %err %s' %c' %md' ⟨Hphys, Hghost, %Hwf', %Href, %Hc', %Hfr', %Htm', %Hresp', %Hlg, Herr, HG⟩
      iapply HΦ $$ %err %s' %c' %md'
      iframe Hphys Hghost Herr HG
      ipureintro
      have hg : s'.gh = ({ s with gh := { s.gh with xw := X, xt := Y, xs := b, xsrc := Z } } : NState).gh := (Hfr' Hns).2.2.2.2.2.2.2.1
      exact ⟨Hwf', Href, fun _ => Hc' Hns, ⟨fun _ Hl => by rcases Hl with h | h | h <;> contradiction,
          fun h => absurd h HtyA⟩,
        fun _ _ h _ => absurd HtyX h,
        fun _ => ⟨by
            obtain ⟨a1, a2, a3, a4, a5, a6, a7, -, a9, a10⟩ := Hfr' Hns
            exact ⟨a1, a2, a3, a4, a5, a6, a7, rfl, a9, a10⟩,
          by rw [hg], fun p hp => by rw [hg]; exact HX p hp, fun p hp => by rw [hg] at hp; exact HXg p hp,
          fun f hf => by rw [hg] at hf; exact (HZg f hf).imp (fun h => h) (fun h => ⟨HtyX, h⟩),
          .inl (by rw [hg])⟩,
        Htm', Hresp', fun h => absurd h Hns, ⟨fun h => absurd h HtyApp, fun _ _ => Hlg⟩⟩
    ihave Hmi := msgInC_moves (by rw [HtyX]; decide) _ _ _ $$ Hmi
    wp_apply (raft.Step.wp_proofMsgTransferLeader (B := plogLastIndexZ (toPState s).base (toPState s).log) P PB c r id
      { s with gh := { s.gh with xw := X, xt := Y, xs := b, xsrc := Z } } ml m ents sn ctx rs (ghostIn γ md c id s R) Hxtr Hxsb
      (fun hl _ hne hmt => HYx hl hne hmt) HtyX Hent Hctx0 Hzf Hxo HZo Htr
      Hlok Hwf (Hnors (.inr (.inr HtyX))) HLT) $$ [$Hphys $Hmi $HG $Hgates]
      as %err %s' ⟨Hphys, %Hend, %Hwf', %Hst, %Herr, %Hfr, %Htm, HGo⟩
    obtain ⟨recv, Hrecv, Hstep⟩ := Hst
    unfold ncfupd
    iintro Hnc
    imod gate_close γ md c id m ents ctx s R Gout s' (plogLastIndexZ (toPState s).base (toPState s).log) recv (fun _ => Hstep)
      ⟨fun h _ => absurd h (by not_end_ty), fun h => absurd h (by rw [HtyX]; w32_ne),
        fun hns hT => ⟨X, Y, b, Z, (Hend (.inr hT)).2.2.2 hns (by rw [HtyX]; w32_ne) (by rw [HtyX]; w32_ne)⟩,
        fun h => absurd h.1 (by rw [HtyX]; w32_ne),
        fun hst hT => ((Hend (.inr hT)).1 hst).elim (fun h => ⟨X, Y, b, Z, h⟩) (fun h => by
          obtain ⟨_, _, hl, _⟩ := h
          rcases hl with ⟨-, -, h | h, -⟩ | ⟨-, h, -⟩ <;> rw [HtyX] at h <;> exact absurd h (by w32_ne))⟩ (by first | (rw [Hty]; w32_ne) | exact Hty | exact HnP) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne)) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne) | exact Hn.2.1 | exact HnA) (by ack_ty) $$ Hclose HGo
      with ⟨Hghost, Hrest, HGq, %Hot⟩
    ihave Hg := Hgrec $$ [Hghost Hrest]
    · unfold ownStepGhost; iframe
    iunfold ownStepGhost at Hg
    icases Hg with ⟨Hghost, Hrest⟩
    iapply finish_branch γ md c r id { s with gh := { s.gh with xw := X, xt := Y, xs := b, xsrc := Z } } s' m _ recv err Gout Φ (Hot := Hot)
      (Hdh1 X Y b Z s') Hwf' Hrecv Hstep
      (fun _ => Hfr) (fun _ => Htm)
      (RespStep.of_type (by rw [HtyX]; w32_ne) (by rw [HtyX]; w32_ne) (by rw [HtyX]; w32_ne)) Hfr.nsst
      (by simp [stepdownMsg, Msg.plain]) (by simp [stepdownMsg, Msg.plain])
      (by simp [stepdownMsg, Msg.plain]) $$ Hnc Hsd Hghost Hrest Hphys [] HGq HΦ
    ileft; ipureintro; exact Herr
  -- (antithesis parity B1, option (b)) an append response from another node while the node has a
  -- transferee (`"%Hxwframe"`'s case): at a leader of the response's term, the transferee's
  -- acknowledgement of the last index is recorded in `NGhost.xt` first (the witness of the
  -- `MsgTimeoutNow` the step then sends it, `isMessage`), then `dispatch_AppRespX`
  -- (2026-11-30, #66 tier 2, T2 stage 2) and every append response at a leader: a rejection, or an
  -- acceptance of a non-zero index, of its term recorded in `NGhost.ak` (with the sender's entered
  -- acknowledgement, from the response's `isMessage`)
  by_cases HxR : XtRec id m s
  · have Hty := HxR.1
    have Hxr : XtRec id m s := HxR
    ihave #Hm' := Hmsg0 $$ %MsgType.appResp %(by rw [Hty]; exact mtypeOf_MsgAppResp) %(by decide)
    rw [isMessage_absMsg_ctx γ .appResp m ents ctx (And.intro (by decide) (by decide))]
    icases ghostRest_nsLink γ md c id s $$ Hrest with ⟨%Hnl, Hrest⟩
    ihave Hmi := msgInC_msgIn _ _ _ _ $$ Hmi
    icases ownRaftPhysC_prvals_ok c r id s $$ Hphys with ⟨-, %Hnw, Hphys⟩
    icases ownRaftPhysC_lt_ne c r id s $$ Hphys with ⟨%Hltid, Hphys⟩
    ihave ⟨%Y, %HYa, %HYe, #Hrec, Hghost, Hphys, Hgates⟩ : ∃ Y : GSet (w64 × w64),
        ⌜s.role = .leader → m.Term' = s.term → m.Reject' = false → m.From' = s.lt →
          m.Index' = logLast s.logst → (Y !! (m.From', s.term)).isSome⌝ ∗
        ⌜Y = s.gh.xt ∨ (m.From' ≠ id ∧ s.lt ≠ W64 0)⌝ ∗
        (□ ∀ t : NState, ⌜t.gh.xt = s.gh.xt⌝ -∗ ownStepGhost γ md c id t -∗
          ownStepGhost γ md c id { t with gh := { t.gh with xt := Y } }) ∗
        ownRaftGhost γ id (toPState s) md.isDyn ∗
        ownRaftPhysCV c c.voters r id { s with gh := { s.gh with xt := Y } } ∗
        stepGates c r id { s with gh := { s.gh with xt := Y } } m ents sn ctx rs (ghostIn γ md c id s R) nc
        $$ [Hghost Hphys Hgates]
    · by_cases HcA : s.role = .leader ∧ m.Term' = s.term ∧ m.Reject' = false ∧ m.From' = s.lt ∧
          m.Index' = logLast s.logst
      · obtain ⟨hl, ht, hrj, hft, hix⟩ := HcA
        icases ownRaftGhost_leader_last1 γ id (toPState s) $$ Hghost with ⟨%HL1, Hghost⟩
        have hz : uint.Z m.Index' ≠ 0 := by
          have H := HL1 (by rw [toPState_role, proleRole_leader]; exact hl)
          rw [hix, Hnw.logLast_Z]
          simp only [toPState, plogLastIndexZ, List.length_append] at H
          push_cast at H
          omega
        ihave #Hak := isMessage_appResp_acked γ (absMsg .appResp m ents) rfl hrj $$ Hm'
        ihave #Hw : ∃ i : w64, ⌜uint.Z i ≠ 0⌝ ∗ isAcked (GF := GF) γ m.From' s.term i $$ []
        · iexists m.Index'
          isplitl []
          · ipureintro; exact hz
          · rw [← ht]
            rw [show (absMsg .appResp m ents).src = m.From' from rfl,
              show (absMsg .appResp m ents).term = m.Term' from rfl,
              show (absMsg .appResp m ents).index = m.Index' from rfl]
            iexact Hak
        iexists insert (m.From', s.term) s.gh.xt
        isplitr
        · ipureintro; intro _ _ _ _ _; exact (GMap.elem_of_insert_set _ _ _).2 (.inl rfl)
        isplitr
        · ipureintro; exact .inr ⟨fun h => Hltid (hft.symm.trans h), fun h0 => (Happresp Hty).2.2.1 (hft.trans h0)⟩
        isplitr
        · imodintro
          iintro %t %htx Hg
          rw [← htx]
          iapply ownStepGhost_xt_record γ md c id t (m.From', s.term) $$ Hw Hg
        isplitl [Hghost]
        · iexact Hghost
        isplitl [Hphys]
        · iapply ownRaftPhysC_xt_record (c := c) (V := c.voters) r id s (m.From', s.term) $$ Hphys
        iapply stepGates_xt c r id s m ents sn ctx rs _ (insert (m.From', s.term) s.gh.xt) Hty hl ht $$ Hgates
      · iexists s.gh.xt
        isplitr
        · ipureintro; intro hl ht hrj hft hix; exact absurd ⟨hl, ht, hrj, hft, hix⟩ HcA
        isplitr
        · ipureintro; exact .inl rfl
        isplitr
        · imodintro
          iintro %t %htx Hg
          rw [show ({ t with gh := { t.gh with xt := s.gh.xt } } : NState) = t by rw [← htx]]
          iexact Hg
        isplitl [Hghost]
        · iexact Hghost
        rw [show ({ s with gh := { s.gh with xt := s.gh.xt } } : NState) = s from rfl]
        isplitl [Hphys]
        · iexact Hphys
        · iexact Hgates
    -- (2026-11-30, #66 tier 2, T2 stage 2) the append-response record (`NGhost.ak`): at a leader of
    -- the response's term, a rejection or a non-zero acceptance, with its sender's entered
    -- acknowledgement (`isMessage`: the rejection's `ackFrag` (F1), the acceptance's `isAcked`)
    ihave ⟨%A, %HAa, %HAe, #Hrek, Hphys, Hgates⟩ : ∃ A : GSet (w64 × w64),
        ⌜s.role = .leader → m.Term' = s.term → m.From' ≠ id → (m.Reject' = true ∨ m.Index' ≠ W64 0) →
          (A !! (m.From', s.term)).isSome⌝ ∗
        ⌜A = s.gh.ak ∨ (m.From' ≠ id ∧ s.role = .leader ∧ A = insert (m.From', s.term) s.gh.ak)⌝ ∗
        (□ ∀ t : NState, ⌜t.gh.ak = s.gh.ak⌝ -∗ ownStepGhost γ md c id t -∗
          ownStepGhost γ md c id { t with gh := { t.gh with ak := A } }) ∗
        ownRaftPhysCV c c.voters r id { s with gh := { s.gh with xt := Y, ak := A } } ∗
        stepGates c r id { s with gh := { s.gh with xt := Y, ak := A } } m ents sn ctx rs (ghostIn γ md c id s R) nc
        $$ [Hphys Hgates]
    · by_cases HcK : s.role = .leader ∧ m.Term' = s.term ∧ m.From' ≠ id ∧
          (m.Reject' = true ∨ m.Index' ≠ W64 0)
      · obtain ⟨hl, ht, hfi, hk⟩ := HcK
        ihave #Hw : ∃ i : w64, ackFrag (GF := GF) γ m.From' s.term i $$ []
        · by_cases hrj : m.Reject' = true
          · ihave #Ha := isMessage_appResp_rej_ack γ (absMsg .appResp m ents) rfl hrj $$ Hm'
            iexists W64 0
            rw [← ht]
            rw [show (absMsg .appResp m ents).src = m.From' from rfl,
              show (absMsg .appResp m ents).term = m.Term' from rfl]
            iexact Ha
          · have hrj' : m.Reject' = false := by simpa using hrj
            have hix : m.Index' ≠ W64 0 := hk.resolve_left hrj
            ihave #Ha := isMessage_appResp_acked γ (absMsg .appResp m ents) rfl hrj' $$ Hm'
            iexists m.Index'
            rw [← ht]
            rw [show (absMsg .appResp m ents).src = m.From' from rfl,
              show (absMsg .appResp m ents).term = m.Term' from rfl,
              show (absMsg .appResp m ents).index = m.Index' from rfl]
            iapply isAcked_ackFrag γ _ _ _ (fun h => hix (by word))
            iexact Ha
        iexists insert (m.From', s.term) s.gh.ak
        isplitr
        · ipureintro; intro _ _ _ _; exact (GMap.elem_of_insert_set _ _ _).2 (.inl rfl)
        isplitr
        · ipureintro; exact .inr ⟨hfi, hl, rfl⟩
        isplitr
        · imodintro
          iintro %t %hta Hg
          rw [← hta]
          iapply ownStepGhost_ak_record γ md c id t (m.From', s.term) $$ Hw Hg
        isplitl [Hphys]
        · iapply ownRaftPhysC_ak_record (c := c) (V := c.voters) r id
            ({ s with gh := { s.gh with xt := Y } } : NState) (m.From', s.term) $$ Hphys
        iapply stepGates_ak c r id ({ s with gh := { s.gh with xt := Y } } : NState) m ents sn ctx rs _
          (insert (m.From', s.term) s.gh.ak) Hty hl ht $$ Hgates
      · iexists s.gh.ak
        isplitr
        · ipureintro; intro hl ht hfi hk; exact absurd ⟨hl, ht, hfi, hk⟩ HcK
        isplitr
        · ipureintro; exact .inl rfl
        isplitr
        · imodintro
          iintro %t %hta Hg
          rw [show ({ t with gh := { t.gh with ak := s.gh.ak } } : NState) = t by rw [← hta]]
          iexact Hg
        rw [show ({ s with gh := { s.gh with xt := Y, ak := s.gh.ak } } : NState) =
          { s with gh := { s.gh with xt := Y } } from rfl]
        isplitl [Hphys]
        · iexact Hphys
        · iexact Hgates
    ihave #Hrec2 : □ ∀ t : NState, ⌜t.gh.xt = s.gh.xt ∧ t.gh.ak = s.gh.ak⌝ -∗ ownStepGhost γ md c id t -∗
        ownStepGhost γ md c id { t with gh := { t.gh with xt := Y, ak := A } } $$ []
    · imodintro
      iintro %t %htxa Hg
      ihave Hg := Hrec $$ %t %htxa.1 Hg
      ihave Hg := Hrek $$ %({ t with gh := { t.gh with xt := Y } } : NState) %htxa.2 Hg
      iexact Hg
    have Hdh0 : ∀ s', DynHypFor md c m s s' := fun _ _ _ _ _ hmd _ HI =>
      Hpre.dynHyp Hns (fun h => absurd h HtyB) hmd HI
    have HdhY : ∀ s', DynHypFor md c m { s with gh := { s.gh with xt := Y, ak := A } } s' :=
      fun _ _ _ _ _ hmd _ HI =>
        GMode.Pre.dynHyp (s := { s with gh := { s.gh with xt := Y, ak := A } }) Hpre Hns
          (fun h => absurd h HtyB) hmd HI
    ihave HΦ : ▷ stepPost γ md c r id { s with gh := { s.gh with xt := Y, ak := A } } m Gout Φ $$ [HΦ Hlc]
    · inext
      unfold stepPost
      iframe Hlc
      iintro %err %s' %c' %md' ⟨Hphys, Hghost, %Hwf', %Href, %Hc', %Hfr', %Htm', %Hresp', %Hlg, Herr, HG⟩
      iapply HΦ $$ %err %s' %c' %md'
      iframe Hphys Hghost Herr HG
      ipureintro
      have hg : s'.gh = ({ s with gh := { s.gh with xt := Y, ak := A } } : NState).gh :=
        (Hfr' Hns).2.2.2.2.2.2.2.1
      have hNF : NetFrame s { s' with gh := s.gh } := by
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, -, a9, a10⟩ := Hfr' Hns
        exact ⟨a1, a2, a3, a4, a5, a6, a7, rfl, a9, a10⟩
      have hAk : AkStep id m s s' := by
        unfold AkStep; rw [hg]
        rcases HAe with h | ⟨hfi, hl, h⟩
        · exact .inl h
        · exact .inr ⟨Hty, hfi, hl, h⟩
      exact ⟨Hwf', Href, fun _ => Hc' Hns, ⟨fun _ Hl => by rcases Hl with h | h | h <;> contradiction,
          fun h => absurd h HtyA⟩,
        fun _ _ _ _ h => ⟨hNF, by
            rcases HYe with hy | ⟨hf, hlt⟩
            · subst hy; rw [hg]
            · exact absurd (h Hty hf) hlt, hAk⟩,
        fun _ => ⟨hNF, by rw [hg], fun p hp => by rw [hg]; exact hp, fun p hp => by rw [hg] at hp; exact .inl hp,
          fun f hf => by rw [hg] at hf; exact .inl hf, hAk⟩,
        Htm', Hresp', fun h => absurd h Hns, ⟨fun h => absurd h HtyApp, fun _ _ => Hlg⟩⟩
    iapply dispatch_AppRespX P Q γ c r id s ml m ents sn ctx rs Φ R Gout md Hdh0 Hwf Hty (Happresp Hty)
      (fun h => Hnl.1 ▸ h) Hltr Hxr Y A HdhY HYa HAa _Hpe $$ Hinit Hphys Hghost Hrest Hrec2 Hmi Hm' HG Hgates Hclose HΦ
  have Hnx : ¬ XtRec id m s := HxR
  ihave HΦ : ▷ stepPost γ md c r id s m Gout Φ $$ [HΦ Hlc]
  · inext
    unfold stepPost
    iframe Hlc
    iintro %err %s' %c' %md' ⟨Hphys, Hghost, %Hwf', %Href, %Hc', %Hfr', %Htm', %Hresp', %Hlg, Herr, HG⟩
    iapply HΦ $$ %err %s' %c' %md'
    iframe Hphys Hghost Herr HG
    ipureintro
    -- `LocalStepOk` is about the three types handled above, `SnapStep` about the snapshot
    exact ⟨Hwf', Href, fun _ => Hc' Hns, ⟨fun _ Hl => by rcases Hl with h | h | h <;> contradiction,
        fun h => absurd h HtyA⟩,
      fun h _ _ _ _ => (Hfr' h).toAk, fun h => h.elim (fun h => absurd h HtyX) (fun h => absurd
        ⟨h.1, h.2.1, .inl ⟨h.2.2, by
          cases ht : s.gh.tr with
          | none => rfl
          | some _ => exact absurd (Hltr h.1 (by rw [ht]; simp)) h.2.2⟩⟩ HxR), Htm', Hresp',
      fun h => absurd h Hns,
      ⟨fun h => absurd h HtyApp, fun _ _ => Hlg⟩⟩
  -- the remaining types are no storage acknowledgement and no snapshot: the dynamic premises
  -- from `Hpre`
  have Hdh : ∀ s', DynHypFor md c m s s' := fun _ _ _ _ _ hmd _ HI =>
    Hpre.dynHyp Hns (fun h => absurd h HtyB) hmd HI
  -- from here on `m` is not a `MsgSnap`, so `Hm`'s `ty ≠ .snap` guard always holds
  ihave #Hmsgc : (□ ∀ ty, ⌜mtypeOf m.Type' = some ty⌝ -∗ isMessage γ (absMsg ty m ents ctx)) $$ []
  · imodintro
    iintro %ty %Hty'
    iapply Hmsg0 $$ %ty %Hty' %(fun h => Hns (mtypeOf_Snap _ (h ▸ Hty')))
  ihave #Hmsg : (□ ∀ ty, ⌜mtypeOf m.Type' = some ty⌝ -∗ ⌜ty ≠ .heartbeat ∧ ty ≠ .heartbeatResp⌝ -∗
      isMessage γ (absMsg ty m ents)) $$ []
  · imodintro
    iintro %ty %Hty' %Hhb'
    rw [← isMessage_absMsg_ctx γ ty m ents ctx Hhb']
    iapply Hmsgc $$ %ty %Hty'
  iclear Hsnap Hmsg0
  by_cases Hty : m.Type' = MsgHup
  · -- MsgHup: a local message, handled by `hup`.
    obtain ⟨Hmterm, Hnowrap, Htc, Hfla⟩ := Hhup Hty
    ihave Hmi := msgInC_msgIn _ _ _ _ $$ Hmi
    ihave HG := gate_open γ md c id s R $$ Hghost Hrest HG
    wp_apply (raft.Step.wp_proofMsgHup P PB c r id s ml m ents (ghostIn γ md c id s R) sn ctx rs Hty Hmterm Hnowrap Htc Hwf Hfla) $$ [$Hphys $Hmi $HG $Hgates]
      as %err %s' ⟨Hphys, %Hend, %Hwf', %Hst, %Herr, %Hfr, %Htm, HGo⟩
    unfold ncfupd
    iintro Hnc
    imod gate_close γ md c id m ents ctx s R Gout s' (plogLastIndexZ (toPState s).base (toPState s).log) [] (fun _ => Hst) (by end_mk) (by first | (rw [Hty]; w32_ne) | exact Hty | exact HnP) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne)) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne) | exact Hn.2.1 | exact HnA) (by ack_ty) $$ Hclose HGo
      with ⟨Hghost, Hrest, HGq, %Hot⟩
    iapply finish_branch0 γ md c r id s s' m err Gout Φ (Hot := Hot) (Hdh s') Hwf' Hst (fun _ => Hfr) (fun _ => Htm)
      (by resp_other) Hfr.nsst $$ Hnc Hghost Hrest Hphys [] HGq HΦ
    ileft; ipureintro; exact Herr
  by_cases Hty : m.Type' = MsgVote
  · -- MsgVote: answer the vote request, stepping down first if needed.
    obtain ⟨Hto, Hterm, Hfnz⟩ := Hvote Hty
    ihave #Hm' := Hmsg $$ %MsgType.vote %(by rw [Hty]; exact mtypeOf_MsgVote) %(And.intro (by decide) (by decide))
    ihave Hmi := msgInC_msgIn _ _ _ _ $$ Hmi
    ihave HG := gate_open γ md c id s R $$ Hghost Hrest HG
    wp_apply (wp_Step_MsgVote P PB c r id s ml m ents (ghostIn γ md c id s R) sn ctx rs Hty Hto Hterm Hfnz Hwf) $$ [$Hphys $Hmi $HG $Hgates]
      as %err %s' ⟨Hphys, %Hend, %Hwf', %Hst, %Herr, %Hfr, %Htm, HGo⟩
    obtain ⟨recv, Hrecv, Hstep⟩ := Hst
    unfold ncfupd
    iintro Hnc
    imod gate_close γ md c id m ents ctx s R Gout s' (plogLastIndexZ (toPState s).base (toPState s).log) recv (fun _ => Hstep) (by end_mk) (by first | (rw [Hty]; w32_ne) | exact Hty | exact HnP) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne)) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne) | exact Hn.2.1 | exact HnA) (by ack_ty) $$ Hclose HGo
      with ⟨Hghost, Hrest, HGq, %Hot⟩
    iapply finish_branch γ md c r id s s' m _ recv err Gout Φ (Hot := Hot) (Hdh s') Hwf' Hrecv Hstep
      (fun _ => Hfr) (fun _ => Htm) (by resp_other) Hfr.nsst $$ Hnc Hm' Hghost Hrest Hphys [] HGq HΦ
    ileft; ipureintro; exact Herr
  by_cases Hty : m.Type' = MsgVoteResp
  · -- MsgVoteResp: tally the vote, possibly winning or losing.
    obtain ⟨Hto, Hterm⟩ := Hvoteresp Hty
    ihave #Hm' := Hmsg $$ %MsgType.voteResp %(by rw [Hty]; exact mtypeOf_MsgVoteResp) %(And.intro (by decide) (by decide))
    -- (2026-10-18, D19b stage 5) the receipt of the log's last index (`lastRec`), raised by one
    -- in the step for a win's entry
    ihave ⟨#Hlr, %HL⟩ := ownRaftGhost_lastRec γ id (toPState s) $$ Hghost
    imod lastRec_receipt γ _ $$ Hlr with #Hrc0
    ihave Hmi := msgInC_msgIn _ _ _ _ $$ Hmi
    -- (2026-11-11, slice 25b) the dynamic mode's facts at `s`, for a won election's whole step
    icases ghostRest_dynFacts γ md c id s $$ Hrest with ⟨%Hdyn0, Hrest⟩
    ihave HG := gate_open γ md c id s R $$ Hghost Hrest HG
    wp_apply (raft.Step.wp_proofMsgVoteResp P PB c r id s ml m ents (ghostIn γ md c id s R) sn ctx rs _ Hty Hto Hterm Hwf HL)
      $$ [$Hphys $Hmi $Hrc0 $HG $Hgates]
      as %err %s' %B ⟨Hphys, %HBb, #Hrcb, %Hend, %Hwf', %Hst, %Herr, %Hresp, %Hfr, %Htm, HGo⟩
    · -- (2026-11-11, slice 25b) the loan to a win's `Replicate` gate: the raised receipt
      dsimp only [ghostIn]
      iintro %Hid #Hr
      unfold winLend
      split
      · iframe Hr; ipureintro; exact Hid
      · iempintro
    obtain ⟨recv, Hrecv, Hstep⟩ := Hst
    -- (2026-11-11, slice 24b) the branch's result is guarded (`stepOutG`); (slice 25b) the ghost state
    -- back at `s`, or at the won state (`CloseMid`)
    unfold ncfupd
    iintro Hnc
    imod gate_close_mid γ md c id m ents ctx s R Gout s' B recv (fun _ => Hstep) (by end_mk) (by ack_ty) $$ Hclose HGo
      with ⟨Hgh, HGq, %Hot⟩
    icases Hgh with (⟨-, Hgs⟩ | ⟨%s1, %Hmid, Hgs⟩)
    · iunfold ownStepGhost at Hgs
      icases Hgs with ⟨Hghost, Hrest⟩
      iapply finish_branchB γ md c r id s s' m _ recv err Gout Φ B HBb.2.2 (Hot := Hot) (Hdh s') Hwf' Hrecv Hstep
        (fun _ => Hfr) (fun _ => Htm) Hresp Hfr.nsst $$ Hnc [] Hm' Hghost Hrest Hphys [] HGq HΦ
      · have Hpl : plogLastIndexZ (toPState s).base (toPState s).log =
            plogLastIndexZ s.logst.prev (s.logst.sents ++ s.logst.uents) := rfl
        iapply (preceipt_mono (GF := GF) (show B.toNat - γ.reBoot.length ≤
          ((plogLastIndexZ s.logst.prev (s.logst.sents ++ s.logst.uents)).toNat
            - γ.reBoot.length) + 1 by omega))
        iexact Hrcb
      ileft; ipureintro; exact Herr
    · -- (slice 25b) a won election, the ghost state at the won state: the broadcast from there, the
      -- mode unchanged (a win moves no ghost part), the whole step the model's witness
      iunfold ownStepGhost at Hgs
      icases Hgs with ⟨Hghost, Hrest⟩
      obtain ⟨-, hrole, hterm', pvs1, Hpm1, rfl, hlog⟩ :=
        (Hmid.resolve_left (fun h => absurd (Hty.symm.trans h.1) (by w32_ne))).resolve_right (fun h => absurd (Hty.symm.trans h.1) (by w32_ne))
      obtain ⟨lost, ms, pvs, rfl, -, Hms, Hpm⟩ := StepProof.voteWin_end pvs1 Hty hrole hterm' Hend hlog
      icases ownRaftPhysC_dom c r id _ $$ Hphys with ⟨%Hpc, Hphys⟩
      have Hng := Hfr.nsst
      iapply StepProof.finish_branch_mid γ md c r id s (StepProof.wonState id s m pvs1) _ m err Gout Φ
        (fun _ _ _ _ hmd _ HI => (StepProof.gmodePre_vote (md := md) (ents := ents) Hty
            (by rw [StepProof.wonState_role]; decide)
            (GMode.Tie.of_eq fun dec c0 h0 g hmd => BootFol.cfg_of
              (Hdh s dec c0 h0 g hmd _ (Hdyn0 dec c0 h0 g hmd)).1 (by rw [hrole]; decide))).dynHyp
          (fun h => absurd (Hty.symm.trans h) (by w32_ne))
          (fun h => absurd (Hty.symm.trans h) (by w32_ne)) hmd HI)
        Hwf' (StepProof.stepCD_won_sendApps c id _ m s pvs1 pvs lost ms Hms (Hpm.trans Hpm1.symm) Hpc)
        (fun _ => Hfr) (fun _ => Htm) Hresp
        ⟨Hng.1.trans (StepProof.wonState_gh id s m pvs1).symm,
          Hng.2.trans (StepProof.wonState_storage id s m pvs1).symm⟩
        (StepProof.outTrStep_won id s m pvs1 _ Hot) (fun _ h => StepProof.stepOut_vote_md Hty h)
        (StepProof.stepOut_of_stepCD_vote Hstep Hty (fun dec c0 h0 g hmd =>
          Hdh _ dec c0 h0 g hmd _ (Hdyn0 dec c0 h0 g hmd)))
        (LogG.of_stepC Hstep.1 (fun x hx => by rw [Hrecv x hx]; simp [absMsg, absMsgFrom]))
        $$ Hnc Hghost Hrest Hphys [] HGq HΦ
      ileft; ipureintro; exact Herr
  by_cases Hty : m.Type' = MsgPreVote
  · -- MsgPreVote (2026-10-04): answered with a free `MsgPreVoteResp`; nothing
    -- received, nothing recorded.
    obtain ⟨Hto, Hterm, Hfnz, Hfid, Hutd0, Hptc⟩ := Hprevote Hty
    ihave Hmi := msgInC_msgIn _ _ _ _ $$ Hmi
    ihave HG := gate_open γ md c id s R $$ Hghost Hrest HG
    wp_apply (wp_Step_MsgPreVote P PB c r id s ml m ents (ghostIn γ md c id s R) sn ctx rs Hty Hto Hterm Hfnz Hfid Hwf Hutd0 Hptc)
      $$ [$Hphys $Hmi $HG $Hgates] as %err %s' ⟨Hphys, %Hpv, %Hwf', %Hst, %Herr, %Hfr, %Htm, HGo⟩
    unfold ncfupd
    iintro Hnc
    imod gate_close γ md c id m ents ctx s R Gout s' (plogLastIndexZ (toPState s).base (toPState s).log) [] (fun _ => Hst)
      ⟨fun h _ => absurd h (by not_end_ty), fun _ => Hpv, fun _ h => absurd h (by close_ty_ne),
        fun h => absurd h (XtRec.of_ne (by close_ty_ne)), fun _ h => absurd h (by close_ty_ne)⟩ (by first | (rw [Hty]; w32_ne) | exact Hty | exact HnP) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne)) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne) | exact Hn.2.1 | exact HnA) (by ack_ty) $$ Hclose HGo
      with ⟨Hghost, Hrest, HGq, %Hot⟩
    iapply finish_branch0 γ md c r id s s' m err Gout Φ (Hot := Hot) (Hdh s') Hwf' Hst (fun _ => Hfr) (fun _ => Htm)
      (by resp_other) Hfr.nsst $$ Hnc Hghost Hrest Hphys [] HGq HΦ
    ileft; ipureintro; exact Herr
  by_cases Hty : m.Type' = MsgPreVoteResp
  · -- MsgPreVoteResp (2026-10-04): a pre-candidate's tally, or a step-down on a
    -- rejection of a higher term.
    obtain ⟨Hto, Hterm, -, Hnw⟩ := Hprevoteresp Hty
    ihave #Hm' := Hmsg $$ %MsgType.preVoteResp %(by rw [Hty]; exact mtypeOf_MsgPreVoteResp) %(And.intro (by decide) (by decide))
    ihave Hmi := msgInC_msgIn _ _ _ _ $$ Hmi
    ihave HG := gate_open γ md c id s R $$ Hghost Hrest HG
    wp_apply (wp_Step_MsgPreVoteResp P PB c r id s ml m ents (ghostIn γ md c id s R) sn ctx rs Hty Hto Hterm Hnw Hwf)
      $$ [$Hphys $Hmi $HG $Hgates] as %err %s' ⟨Hphys, %Hend, %Hwf', %Hst, %Herr, %Hresp, %Hfr, %Htm, HGo⟩
    obtain ⟨recv, Hrecv, Hstep⟩ := Hst
    unfold ncfupd
    iintro Hnc
    imod gate_close γ md c id m ents ctx s R Gout s' (plogLastIndexZ (toPState s).base (toPState s).log) recv (fun _ => Hstep) (by end_mk) (by first | (rw [Hty]; w32_ne) | exact Hty | exact HnP) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne)) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne) | exact Hn.2.1 | exact HnA) (by ack_ty) $$ Hclose HGo
      with ⟨Hghost, Hrest, HGq, %Hot⟩
    iapply finish_branch γ md c r id s s' m _ recv err Gout Φ (Hot := Hot) (Hdh s') Hwf' Hrecv Hstep
      (fun _ => Hfr) (fun _ => Htm) Hresp Hfr.nsst $$ Hnc Hm' Hghost Hrest Hphys [] HGq HΦ
    ileft; ipureintro; exact Herr
  by_cases Hty : m.Type' = MsgAppResp
  · -- MsgAppResp: `dispatch_AppResp`.
    ihave #Hm' := Hmsg $$ %MsgType.appResp %(by rw [Hty]; exact mtypeOf_MsgAppResp) %(And.intro (by decide) (by decide))
    icases ghostRest_nsLink γ md c id s $$ Hrest with ⟨%Hnl, Hrest⟩
    ihave Hmi := msgInC_msgIn _ _ _ _ $$ Hmi
    iapply dispatch_AppResp P Q γ c r id s ml m ents sn ctx rs Φ R Gout md Hdh Hwf Hty (Happresp Hty)
      (fun h => Hnl.1 ▸ h) Hltr Hnx _Hpe
      $$ Hinit Hphys Hghost Hrest Hmi Hm' HG Hgates Hclose HΦ
  by_cases Hty : m.Type' = MsgHeartbeat
  · -- MsgHeartbeat: `dispatch_Heartbeat`.
    ihave #Hm' := Hmsgc $$ %MsgType.heartbeat %(by rw [Hty]; exact mtypeOf_MsgHeartbeat)
    ihave Hmi := msgInC_moves (by rw [Hty]; decide) _ _ _ $$ Hmi
    iapply dispatch_Heartbeat P Q γ c r id s ml m ents sn ctx rs Φ R Gout md Hdh Hwf Hty (Hhb Hty)
      $$ Hinit Hphys Hghost Hrest Hmi Hm' HG Hgates Hclose HΦ
  by_cases Hty : m.Type' = MsgHeartbeatResp
  · -- MsgHeartbeatResp: `dispatch_HeartbeatResp`, with its context (2026-10-13).
    ihave #Hm' := Hmsgc $$ %MsgType.heartbeatResp
      %(by rw [Hty]; exact mtypeOf_MsgHeartbeatResp)
    ihave Hmi := msgInC_msgIn _ _ _ _ $$ Hmi
    iapply dispatch_HeartbeatResp P Q γ c r id s ml m ents sn ctx rs Φ R Gout md Hdh Hwf Hty (Hhbresp Hty) _Hpe
      $$ Hinit Hphys Hghost Hrest Hmi Hm' HG Hgates Hclose HΦ
  by_cases Hty : m.Type' = MsgBeat
  · -- MsgBeat: `dispatch_Beat`.
    ihave Hmi := msgInC_msgIn _ _ _ _ $$ Hmi
    iapply dispatch_Beat P Q γ c r id s ml m ents sn ctx rs Φ R Gout md Hdh Hwf Hty (Hbeat (.inl Hty))
      $$ Hinit Hphys Hghost Hrest Hmi HG Hgates Hclose HΦ
  by_cases Hty : m.Type' = MsgCheckQuorum
  · -- MsgCheckQuorum (2026-10-17): `dispatch_CheckQuorum`.
    ihave Hmi := msgInC_msgIn _ _ _ _ $$ Hmi
    iapply dispatch_CheckQuorum P Q γ c r id s ml m ents sn ctx rs Φ R Gout md Hdh Hwf Hty (Hbeat (.inr Hty))
      $$ Hinit Hphys Hghost Hrest Hmi HG Hgates Hclose HΦ
  by_cases Hty : m.Type' = MsgReadIndex
  · -- MsgReadIndex (2026-10-13): `dispatch_ReadIndex`, with the request's credit.
    ihave #Hm' := Hmsgc $$ %MsgType.readIndex %(by rw [Hty]; rfl)
    rw [ite_eq_left Hty]
    ihave Hmi := msgInC_moves (by rw [Hty]; decide) _ _ _ $$ Hmi
    iapply dispatch_ReadIndex P Q γ c r id s ml m ents sn ctx rs Φ R Gout md Hdh Hwf Hty (Hri Hty)
      (Hnors (.inr (.inl Hty)))
      $$ Hinit Hphys Hghost Hrest Hmi Hm' Hcred HG Hgates Hclose HΦ
  by_cases Hty : m.Type' = MsgReadIndexResp
  · -- MsgReadIndexResp (2026-10-13): `dispatch_ReadIndexResp`.
    ihave #Hm' := Hmsgc $$ %MsgType.readIndexResp %(by rw [Hty]; rfl)
    ihave Hmi := msgInC_msgIn _ _ _ _ $$ Hmi
    iapply dispatch_ReadIndexResp P Q γ c r id s ml m ents sn ctx rs Φ R Gout md Hdh Hwf Hty (Hrir Hty)
      $$ Hinit Hphys Hghost Hrest Hmi Hm' HG Hgates Hclose HΦ
  -- (2026-10-13) the types outside the model: a free message justifies a step-down
  ihave #Hsd := isMessage_stepdown (GF := GF) γ id m
  obtain ⟨Hloc, Htn, Htl⟩ := Hrest
  by_cases HtyL : m.Type' = MsgForgetLeader ∨ m.Type' = MsgUnreachable ∨ m.Type' = MsgSnapStatus
  · -- the local reports and `ForgetLeader`
    ihave %Hfv0 := ownRaftGhost_follower_votes γ id (toPState s) $$ Hghost
    have Hfv : s.role = .follower → s.votes = ∅ := followerVotesOk_phys s Hfv0
    ihave Hmi := msgInC_msgIn _ _ _ _ $$ Hmi
    ihave HG := gate_open γ md c id s R $$ Hghost Hrest HG
    wp_apply (raft.Step.wp_proofMsgLocal P PB c r id s ml m ents sn ctx rs (ghostIn γ md c id s R) HtyL (Hloc HtyL) Hwf Hfv) $$ [$Hphys $Hmi $HG $Hgates]
      as %err %s' ⟨Hphys, %Hwf', %Hst, %Herr, %Hfr, %Htm, %Hend, HGo⟩
    obtain ⟨recv, Hrecv, Hstep⟩ := Hst
    -- (slice 27n, Q27 (a)) the end state from the branch (`MsgUnreachable`'s)
    unfold ncfupd
    iintro Hnc
    imod gate_close γ md c id m ents ctx s R Gout s' (plogLastIndexZ (toPState s).base (toPState s).log) recv (fun _ => Hstep) (by end_mk) (by first | (rw [Hty]; w32_ne) | exact Hty | exact HnP) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne)) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne) | exact Hn.2.1 | exact HnA) (by ack_ty) $$ Hclose HGo
      with ⟨Hghost, Hrest, HGq, %Hot⟩
    have Hn : m.Type' ≠ MsgVoteResp ∧ m.Type' ≠ MsgAppResp ∧ m.Type' ≠ MsgPreVoteResp := by
      rcases HtyL with h | h | h <;> rw [h] <;> exact ⟨by w32_ne, by w32_ne, by w32_ne⟩
    iapply finish_branch γ md c r id s s' m _ recv err Gout Φ (Hot := Hot) (Hdh s') Hwf' Hrecv Hstep
      (fun _ => Hfr) (fun _ => Htm) (RespStep.of_type Hn.1 Hn.2.1 Hn.2.2) Hfr.nsst
      (by simp [stepdownMsg, Msg.plain]) (by simp [stepdownMsg, Msg.plain])
      (by simp [stepdownMsg, Msg.plain]) $$ Hnc Hsd Hghost Hrest Hphys [] HGq HΦ
    ileft; ipureintro; exact Herr
  by_cases Hty : m.Type' = MsgTimeoutNow
  · -- leader transfer: the transferee campaigns
    obtain ⟨Hnw, Hnwm, Hfla⟩ := Htn Hty
    ihave Hmi := msgInC_msgIn _ _ _ _ $$ Hmi
    ihave HG := gate_open γ md c id s R $$ Hghost Hrest HG
    wp_apply (raft.Step.wp_proofMsgTimeoutNow P PB c r id s ml m ents sn ctx rs (ghostIn γ md c id s R) Hty Hnw Hnwm Hwf Hfla) $$ [$Hphys $Hmi $HG $Hgates]
      as %err %s' ⟨Hphys, %Hend, %Hwf', %Hst, %Herr, %Hfr, %Htm, HGo⟩
    obtain ⟨recv, Hrecv, Hstep⟩ := Hst
    unfold ncfupd
    iintro Hnc
    imod gate_close γ md c id m ents ctx s R Gout s' (plogLastIndexZ (toPState s).base (toPState s).log) recv (fun _ => Hstep) (by end_mk) (by first | (rw [Hty]; w32_ne) | exact Hty | exact HnP) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne)) (by first | (rw [Hty]; w32_ne) | (rw [HtyA]; w32_ne) | (rw [HtyB]; w32_ne) | (rw [HtyX]; w32_ne) | (rcases HtyL with h | h | h <;> rw [h] <;> w32_ne) | exact Hn.2.1 | exact HnA) (by ack_ty) $$ Hclose HGo
      with ⟨Hghost, Hrest, HGq, %Hot⟩
    iapply finish_branch γ md c r id s s' m _ recv err Gout Φ (Hot := Hot) (Hdh s') Hwf' Hrecv Hstep
      (fun _ => Hfr) (fun _ => Htm) (by resp_other) Hfr.nsst
      (by simp [stepdownMsg, Msg.plain]) (by simp [stepdownMsg, Msg.plain])
      (by simp [stepdownMsg, Msg.plain]) $$ Hnc Hsd Hghost Hrest Hphys [] HGq HΦ
    ileft; ipureintro; exact Herr
  -- none of the twenty-two (the two storage acknowledgements were handled above)
  exfalso
  simp only [StepMsg, stepMsgTypes, List.mem_cons, List.not_mem_nil, _root_.or_false] at Hsm
  rcases Hsm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h <;> first | contradiction | exact HtyL (by simp [h])

end dispatch

end EtcdGrove
end Perennial
