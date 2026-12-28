-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/StepGhostMode.lean` (etc/copy-part.py; rerun it, do not edit).
/-
The ghost state `raft.Step` keeps, in either mode (2026-10-14, reconfiguration stage B7).

* `GMode`: the static mode (the ghost state of B4, at a configuration with the ghost state's
  voters, `CfgStatic`) or the dynamic one (B5's `ownRaftGhostR` over `rOf s g`: a decoder `dec`,
  an initial configuration `c0` with `CfgOk`, and the node's ghost part `g` over the struct's
  configuration).
* `ownStepGhost γ md c id s`: `ownRaftGhost` of `toPState s` in the mode's flag, and what else
  the mode keeps (`ghostRest`). In the dynamic mode it is `ownRaftGhostR` (`ownStepGhost_dyn`).
* `GMode.Pre md c m ents s`: the dynamic mode's premises of a step the code cannot check
  (`DynHyp`, `StepLemmasR.lean`): (2026-12-04, route (A)) the configuration tie (`GMode.Tie`: the
  ghost part over the struct's configuration `c`, or a boot-pending follower), a pre-candidate with its campaign guard (`PreGuard`; until 2026-10-25 none), A1 at a `MsgStorageApplyResp` (no conf
  entry between the configuration index and the acknowledged index), the log short enough for
  a dropped proposal. (Until 2026-10-14, stage B8, also no `MsgSnap`.)
* `GMode.SnapOkIf γ id md sv scfg` (2026-10-14, stage B8; D22 S-b′4): what a `MsgSnap`'s snapshot
  must be in the mode, beyond `SnapScope`, once its `ConfState` names the node: statically, a
  non-joint `ConfState` with the ghost state's voters; dynamically (2026-10-28, stage U3c: the
  message's certificate, `raftSnapCert`; until then `GMode.SnapOk`, a premise of `raft.Step`) A3
  (`SnapConfOk`, `SnapConf.lean`) of the snapshot's prefix -- any prefix with records ending at the
  snapshot's entry id, which the message itself shows to exist (`isMessage_snap_prefix`).
* `GMode.StepOut md c id s s' md'`: the step in the mode's model (`StepC c` statically, `StepR`
  at the fold's configurations dynamically, the ghost part possibly moved: the configuration
  index by `advance`, all of it by a snapshot's restore).
* `ghost_stepCD`: a branch's `StepCD` witness updates the mode's ghost state; `ghost_stepCDS`
  (B8): a `MsgSnap` branch's `StepCDS` witness does.
-/
module

public import RaftNoAx.Proof.go_etcd_io.raft.v3.StepLemmasR
public import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.RefinementDyn
public import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.Enter
public import RaftNoAx.Proof.go_etcd_io.raft.v3.SnapConf
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvStorage
public import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.LeadWit

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode GMap go_etcd_io.raft.v3

section mode
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- The mode of the ghost state `raft.Step` keeps (see the file header). -/
inductive GMode where
  | static
  | dyn (dec : CCDec) (c0 : CCState) (h0 : CfgOk c0) (g : RGh)

/-- The flag `ownRaftGhost` carries. -/
def GMode.isDyn : GMode → Bool
  | .static => false
  | .dyn .. => true

/-- (2026-12-04, raft boot-pending route (A), `notes/raft-bootpend.md`) **The configuration tie**:
dynamically the ghost part's configuration is the struct's `c`, or the node is a boot-pending
follower (`BootFol`); nothing statically. Until then a conjunct of `ghostRestM` (without the
boot-pending case), now a premise of `raft.Step` (`GMode.Pre`) that the `RawNode` keeps. -/
def GMode.Tie (md : GMode) (c : CfgM) (s : NState) : Prop :=
  match md with
  | .static => True
  | .dyn _ _ _ g => g.cfg.cfg = c ∨ BootFol s

/-- The tie at the struct's configuration. -/
theorem GMode.Tie.of_eq {md : GMode} {c : CfgM} {s : NState}
    (h : ∀ dec c0 h0 g, md = .dyn dec c0 h0 g → g.cfg.cfg = c) : md.Tie c s := by
  cases md with
  | static => trivial
  | dyn dec c0 h0 g => exact .inl (h dec c0 h0 g rfl)

/-- The tie carried to another state, a boot-pending follower staying one. -/
theorem GMode.Tie.mono {md : GMode} {c : CfgM} {s s' : NState} (h : md.Tie c s)
    (hb : BootFol s → BootFol s') : md.Tie c s' := by
  cases md with
  | static => trivial
  | dyn dec c0 h0 g => exact h.imp id hb

omit [GoGlobalContext] [GoSemanticsFunctions] in
/-- The tie at a node that is no follower: at the struct's configuration, at any state. -/
theorem GMode.Tie.nonfol {md : GMode} {c : CfgM} {s : NState} (h : md.Tie c s)
    (hr : s.role ≠ .follower) (s' : NState) : md.Tie c s' := by
  cases md with
  | static => trivial
  | dyn dec c0 h0 g => exact .inl (BootFol.cfg_of h hr)

/-- The dynamic mode's premises of a step of `raft.Step` the code cannot check (see the file
header); none in the static mode. `c` is the struct's configuration: (2026-12-04, route (A)) the
configuration tie (`GMode.Tie`). -/
def GMode.Pre (md : GMode) (c : CfgM) (m : MessageM) (ents : List EntryM) (s : NState) : Prop :=
  match md with
  | .static => True
  | .dyn dec _ _ g =>
    (g.cfg.cfg = c ∨ BootFol s) ∧
    PreGuardF g.fp s ∧
    -- (2026-10-28, the decision switch) A1 over the node's decisions (until then no conf entry)
    (m.Type' = MsgStorageApplyResp →
      ∀ e, ents.getLast? = some e →
        CfgKeep (effDec dec g.decs) (rOf s g).full g.cidx (uint.nat e.Index') (rOf s g).cfg) ∧
    (m.Type' = MsgProp → plogLastIndexZ (toPState s).base (toPState s).log + 2 ^ 61 < 2 ^ 64)

/-- How a step moves the dynamic mode's ghost part (2026-10-14, stage B7 part 2): only a
snapshot (`StepR.snapRestore`) moves it freely; a `MsgStorageApplyResp` moves the configuration
index to the new `applied` when below (`CidxMove`); (2026-10-28, stage U3) a snapshot's
acknowledgement (`StepR.applySnap`), which moves `applied`, moves the configuration index (to the new
`applied`, U3c) and the configuration, keeping the full prefix; any other step keeps it. -/
def GMove (m : MessageM) (s s' : NState) (g g' : RGh) : Prop :=
  -- (2026-10-28, stage U3c) a snapshot keeps the configuration index and the configuration (a
  -- restore's `StepR.snapRestore` does), and all of the ghost part at a pre-candidate (a restore
  -- makes a follower)
  -- (2026-10-28, the decision switch) a restore takes the snapshot certificate's decisions too
  (m.Type' = MsgSnap ∧ g'.cidx = g.cidx ∧ g'.cfg = g.cfg ∧ g.decs ⊆ g'.decs ∧
      (s'.role = .preCandidate → g'.fp = g.fp)) ∨
    g' = g ∨
    (m.Type' = MsgStorageApplyResp ∧ g' = { g with cidx := max g.cidx (uint.nat s'.logst.applied) }) ∨
    (m.Type' = MsgStorageAppendResp ∧ s'.logst.applied ≠ s.logst.applied ∧ g'.fp = g.fp ∧
      g'.decs = g.decs ∧ g'.cidx = uint.nat s'.logst.applied)

/-- The step in the mode's model: `StepC c` statically, `StepR` at the dynamic configurations
(`AdmFold`: since 2026-10-14, stage B8, a snapshot's restore included; until then no snapshot
prefix, `AdmS dec c0 (fun _ => False)`) dynamically, the ghost part possibly moved (the
configuration index by `StepR.advance`; all of it by `StepR.snapRestore`), and (2026-10-14, stage
B7 part 2) by nothing else (`GMove`). -/
def GMode.StepOut (md : GMode) (c : CfgM) (id : w64) (m : MessageM) (s s' : NState)
    (md' : GMode) : Prop :=
  match md with
  | .static => md' = .static ∧ ∃ B recv, StepC c id B (toPState s) recv (toPState s')
  | .dyn dec c0 h0 g => ∃ g', GMove m s s' g g' ∧ md' = .dyn dec c0 h0 g' ∧
      -- (2026-10-28, the decision switch) the base decoder over the decisions witnessed
      ∃ (B : Int) (recv : List Msg),
        StepR (AdmFold (effDec dec g'.decs) c0) (effDec dec g'.decs) id B (rOf s g) recv
          (rOf s' g')

/-! ### The commit index never moves back, in either model (2026-10-14, stage B7 part 2)

As `Step.commit_mono` (`Protocol/Facts.lean`): what the `RawNode` predicate needs to carry a
queued `MsgStorageApplyResp`'s "its entries are committed" across steps. -/

theorem StepC.commit_mono {c : CfgM} {id : w64} {B : Int} {ps : PState} {recv : List Msg}
    {ps' : PState} (H : StepC c id B ps recv ps') : uint.Z ps.commit ≤ uint.Z ps'.commit := by
  induction H with
  | refl => exact Int.le_refl _
  | trans _ _ _ _ _ _ _ ih1 ih2 => omega
  | appAccept => exact plogCommitTo_ge _ _
  | heartbeat => exact plogCommitTo_ge _ _
  | commit _ _ _ h => exact Int.le_of_lt h
  | snapRestore _ _ _ _ _ _ _ h => simp only [psendMsgs]; omega
  | snapFastfwd _ _ _ _ _ _ _ h => simp only [psendMsgs]; omega
  | readAck m s N =>
    obtain ⟨o, r, h⟩ := preadRespondAll_eq id
      ({ s with rd := { s.rd with
           ro := (readonlyAdvance (readonlyRecvAck s.rd.ro m.src m.ctx) N).1 } })
      (readonlyAdvance (readonlyRecvAck s.rd.ro m.src m.ctx) N).2
    rw [h]; exact Int.le_refl _
  | readSingle m s =>
    obtain ⟨o, r, h⟩ := preadRespondAll_eq id s [⟨s.commit, m.src, m.entries⟩]
    rw [h]; exact Int.le_refl _
  | readReleaseSingle s =>
    obtain ⟨o, r, h⟩ := preadRespondAll_eq id ({ s with rd := { s.rd with pend := [] } })
      (s.rd.pend.map (fun p => ⟨s.commit, p.1.From', p.2⟩))
    rw [h]; exact Int.le_refl _
  | _ => simp [psendMsgs, pbecomeFollower, pbecomeCandidate, pwinState, pappend, pbecomeLeader,
      padoptLeader]

theorem StepR.commit_mono {Adm : List EntryM → CCState → Prop} {dec : CCDec} {id : w64}
    {B : Int} {r : RState} {recv : List Msg} {r' : RState} (H : StepR Adm dec id B r recv r') :
    uint.Z r.p.commit ≤ uint.Z r'.p.commit := by
  induction H with
  | refl => exact Int.le_refl _
  | trans _ _ _ _ _ _ _ ih1 ih2 => omega
  | appAccept => exact plogCommitTo_ge _ _
  | heartbeat => exact plogCommitTo_ge _ _
  | commit _ _ _ h => exact Int.le_of_lt h
  | snapRestore _ _ _ _ _ _ _ _ _ h => simp only [psendMsgs]; omega
  | snapFastfwd _ _ _ _ _ _ _ h => simp only [psendMsgs]; omega
  | readAck m r N =>
    obtain ⟨o, rd, h⟩ := preadRespondAll_eq id
      ({ r.p with rd := { r.p.rd with
           ro := (readonlyAdvance (readonlyRecvAck r.p.rd.ro m.src m.ctx) N).1 } })
      (readonlyAdvance (readonlyRecvAck r.p.rd.ro m.src m.ctx) N).2
    simp only [h]; exact Int.le_refl _
  | readSingle m r =>
    obtain ⟨o, rd, h⟩ := preadRespondAll_eq id r.p [⟨r.p.commit, m.src, m.entries⟩]
    simp only [h]; exact Int.le_refl _
  | readReleaseSingle r =>
    obtain ⟨o, rd, h⟩ := preadRespondAll_eq id ({ r.p with rd := { r.p.rd with pend := [] } })
      (r.p.rd.pend.map (fun q => ⟨r.p.commit, q.1.From', q.2⟩))
    simp only [h]; exact Int.le_refl _
  | _ => simp [psendMsgs, pbecomeFollower, pbecomeCandidate, pwinState, pappend, pbecomeLeader,
      padoptLeader]

/-- The step in the mode's model does not move the code's commit index back. -/
theorem GMode.StepOut.commit_mono {md : GMode} {c : CfgM} {id : w64} {m : MessageM}
    {s s' : NState} {md' : GMode} (H : md.StepOut c id m s s' md') :
    uint.Z s.logst.committed ≤ uint.Z s'.logst.committed := by
  cases md with
  | static =>
    obtain ⟨-, B, recv, H⟩ := H
    exact StepC.commit_mono H
  | dyn dec c0 h0 g =>
    obtain ⟨g', -, -, B, recv, H⟩ := H
    exact StepR.commit_mono H

/-! ### The term never moves back, and the vote not within a term (2026-11-01, durability stage II (m))

What the `RawNode` predicate needs to keep `prevHardSt`'s record (`RNState.phs`, `PhsOk`) below the
node's hard state across steps: a granted vote is never taken back at the same term (`PCanVote`), only
a new term resets it. -/

/-- `ps'`'s term is at least `ps`'s, and at the same term a vote cast in `ps` is kept. -/
def PVoteLe (ps ps' : PState) : Prop :=
  uint.Z ps.term ≤ uint.Z ps'.term ∧ (ps'.term = ps.term → ps.vote = W64 0 ∨ ps'.vote = ps.vote)

theorem PVoteLe.refl (ps : PState) : PVoteLe ps ps := ⟨Int.le_refl _, fun _ => .inr rfl⟩

theorem PVoteLe.trans {a b c : PState} (h1 : PVoteLe a b) (h2 : PVoteLe b c) : PVoteLe a c := by
  refine ⟨Int.le_trans h1.1 h2.1, fun hc => ?_⟩
  have hab : b.term = a.term := by
    have := h1.1; have := h2.1
    have : uint.Z c.term = uint.Z a.term := by rw [hc]
    apply word.unsigned_inj; omega
  have hbc : c.term = b.term := hc.trans hab.symm
  rcases h1.2 hab with h | h
  · exact .inl h
  · rcases h2.2 hbc with h' | h'
    · exact .inl (h.symm.trans h')
    · exact .inr (h'.trans h)

/-- A step that keeps the term and the vote. -/
theorem PVoteLe.of_eq {a b : PState} (ht : b.term = a.term) (hv : b.vote = a.vote) : PVoteLe a b :=
  ⟨by rw [ht]; exact Int.le_refl _, fun _ => .inr hv⟩

/-- A step to a later term. -/
theorem PVoteLe.of_lt {a b : PState} (h : uint.Z a.term < uint.Z b.term) : PVoteLe a b :=
  ⟨Int.le_of_lt h, fun he => absurd (congrArg (fun x : w64 => uint.Z x) he) (by omega)⟩

theorem pbecomeFollower_voteLe (s : PState) (t l : w64) (h : uint.Z s.term ≤ uint.Z t) :
    PVoteLe s (pbecomeFollower s t l) := by
  refine ⟨h, fun he => .inr ?_⟩
  simp only [pbecomeFollower] at he ⊢
  simp [he]

theorem preadRespondAll_voteLe (id : w64) (s : PState) (qs : List ReadReq) :
    PVoteLe s (preadRespondAll id s qs) := by
  obtain ⟨o, rd, h⟩ := preadRespondAll_eq id s qs
  rw [h]; exact PVoteLe.refl _

theorem StepC.voteLe {c : CfgM} {id : w64} {B : Int} {ps : PState} {recv : List Msg}
    {ps' : PState} (H : StepC c id B ps recv ps') : PVoteLe ps ps' := by
  induction H with
  | refl => exact PVoteLe.refl _
  | trans _ _ _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  | higherTerm m s h => exact pbecomeFollower_voteLe s _ _ (Int.le_of_lt h)
  | campaign s _ _ _ _ hnw =>
    apply PVoteLe.of_lt
    simp only [psendMsgs, pbecomeCandidate]
    have : uint.Z (s.term + W64 1) = uint.Z s.term + 1 := by word
    omega
  | grantVote m s _ _ _ _ hcv =>
    refine ⟨Int.le_refl _, fun _ => ?_⟩
    simp only [psendMsgs]
    rcases hcv with h | ⟨h, -⟩
    · exact .inr h.symm
    · exact .inl h
  | lose s => exact pbecomeFollower_voteLe s _ _ (Int.le_refl _)
  | abandon s => exact pbecomeFollower_voteLe s _ _ (Int.le_refl _)
  | stepDown s => exact pbecomeFollower_voteLe s _ _ (Int.le_refl _)
  | readAck m s N => exact preadRespondAll_voteLe id _ _
  | readSingle m s => exact preadRespondAll_voteLe id _ _
  | readReleaseSingle s => exact preadRespondAll_voteLe id _ _
  | _ => exact PVoteLe.of_eq rfl rfl

theorem StepR.voteLe {Adm : List EntryM → CCState → Prop} {dec : CCDec} {id : w64}
    {B : Int} {r : RState} {recv : List Msg} {r' : RState} (H : StepR Adm dec id B r recv r') :
    PVoteLe r.p r'.p := by
  induction H with
  | refl => exact PVoteLe.refl _
  | trans _ _ _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  | higherTerm m r h => exact pbecomeFollower_voteLe r.p _ _ (Int.le_of_lt h)
  | campaign r _ _ _ _ hnw =>
    apply PVoteLe.of_lt
    simp only [psendMsgs, pbecomeCandidate]
    have : uint.Z (r.p.term + W64 1) = uint.Z r.p.term + 1 := by word
    omega
  | grantVote m r _ _ _ _ hcv =>
    refine ⟨Int.le_refl _, fun _ => ?_⟩
    simp only [psendMsgs]
    rcases hcv with h | ⟨h, -⟩
    · exact .inr h.symm
    · exact .inl h
  | lose r => exact pbecomeFollower_voteLe r.p _ _ (Int.le_refl _)
  | abandon r => exact pbecomeFollower_voteLe r.p _ _ (Int.le_refl _)
  | stepDown r => exact pbecomeFollower_voteLe r.p _ _ (Int.le_refl _)
  | readAck m r N => exact preadRespondAll_voteLe id _ _
  | readSingle m r => exact preadRespondAll_voteLe id _ _
  | readReleaseSingle r => exact preadRespondAll_voteLe id _ _
  | _ => exact PVoteLe.of_eq rfl rfl

/-! ### A step's log grows only by entries of the node's term (2026-12-01, #66 T3, helper s)

`PLogG ps ps'`: every entry above the boundary after a step was there before (above the boundary
then), or is of a term at least the node's before the step. Every rule of the model but `appAccept`
(a received append request) does so: a leader's appends are of its term, a restore leaves nothing
above the new boundary (`StepC.logG`). The `RawNode`'s drop witness (`rawDrop`, `InvRawnode.lean`)
needs it of every step but a `MsgApp`'s (`raft.Step`'s `LogG`, in `StepLog`). -/

end mode

section plogAbove
variable [GooseExts]

/-- (2026-12-01, #66 T3, helper s) Above the base, `plogTermAt` reads the entry stored there. -/
theorem plogTermAt_above (b : entryID) (es : List EntryM) (j t : w64)
    (hj : uint.Z b.index' < uint.Z j) :
    plogTermAt b es j = some t ↔
      ∃ e, es[(uint.Z j - uint.Z b.index' - 1).toNat]? = some e ∧ e.Term' = t := by
  unfold plogTermAt
  rw [if_neg (by omega), if_neg (by omega)]
  cases es[(uint.Z j - uint.Z b.index' - 1).toNat]? with
  | none => simp
  | some e => simp

/-- (2026-12-01, #66 T3, helper s) An entry of `l ++ es` above the base is `l`'s, or one of `es`. -/
theorem plogTermAt_append_cases (b : entryID) (l es : List EntryM) (j t : w64)
    (hj : uint.Z b.index' < uint.Z j) (h : plogTermAt b (l ++ es) j = some t) :
    plogTermAt b l j = some t ∨ ∃ e ∈ es, e.Term' = t := by
  rw [plogTermAt_above b _ j t hj] at h
  obtain ⟨e, he, het⟩ := h
  by_cases hk : (uint.Z j - uint.Z b.index' - 1).toNat < l.length
  · left
    rw [plogTermAt_above b _ j t hj]
    exact ⟨e, by rw [List.getElem?_append_left hk] at he; exact he, het⟩
  · right
    rw [List.getElem?_append_right (by omega)] at he
    exact ⟨e, List.mem_iff_getElem?.mpr ⟨_, he⟩, het⟩

/-- (2026-12-01, #66 T3, helper s) **`PLogG` of the code's states**: every entry above the log's
boundary after the step was there before, or is of a term at least the node's before the step. -/
def LogG (s s' : NState) : Prop :=
  ∀ j t, uint.Z s'.logst.prev.index' < uint.Z j →
    plogTermAt s'.logst.prev (s'.logst.sents ++ s'.logst.uents) j = some t →
    (uint.Z s.logst.prev.index' < uint.Z j ∧
      plogTermAt s.logst.prev (s.logst.sents ++ s.logst.uents) j = some t) ∨
    uint.Z s.term ≤ uint.Z t

theorem LogG.of_logst {s s' : NState} (h : s'.logst = s.logst) : LogG s s' := by
  intro j t hj ht
  rw [h] at hj ht
  exact .inl ⟨hj, ht⟩

theorem LogG.refl (s : NState) : LogG s s := LogG.of_logst rfl

/-- A step that keeps the log's boundary and entries. -/
theorem LogG.of_eq {s s' : NState} (hp : s'.logst.prev = s.logst.prev)
    (hl : s'.logst.sents ++ s'.logst.uents = s.logst.sents ++ s.logst.uents) : LogG s s' := by
  intro j t hj ht
  rw [hp] at hj; rw [hp, hl] at ht
  exact .inl ⟨hj, ht⟩

/-- Two states the model does not tell apart. -/
theorem LogG.of_toPState {s s' : NState} (h : toPState s' = toPState s) : LogG s s' := by
  have hb : s'.logst.prev = s.logst.prev := congrArg PState.base h
  have hl : s'.logst.sents ++ s'.logst.uents = s.logst.sents ++ s.logst.uents :=
    congrArg PState.log h
  intro j t hj ht
  rw [hb] at hj; rw [hb, hl] at ht
  exact .inl ⟨hj, ht⟩

/-- `LogG` of two steps (the term not moved back). -/
theorem LogG.trans {s1 s2 s3 : NState} (h1 : LogG s1 s2) (h2 : LogG s2 s3)
    (ht : uint.Z s1.term ≤ uint.Z s2.term) : LogG s1 s3 := by
  intro j t hj h
  rcases h2 j t hj h with ⟨hj2, h2'⟩ | hle
  · exact h1 j t hj2 h2'
  · exact .inr (Int.le_trans ht hle)


end plogAbove

section mode
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- See the section's header. -/
def PLogG (ps ps' : PState) : Prop :=
  ∀ j t, uint.Z ps'.base.index' < uint.Z j → plogTermAt ps'.base ps'.log j = some t →
    (uint.Z ps.base.index' < uint.Z j ∧ plogTermAt ps.base ps.log j = some t) ∨
    uint.Z ps.term ≤ uint.Z t

theorem PLogG.of_eq {ps ps' : PState} (hb : ps'.base = ps.base) (hl : ps'.log = ps.log) :
    PLogG ps ps' := by
  intro j t hj h
  rw [hb, hl] at *
  exact .inl ⟨hj, h⟩

/-- A step appending entries of the node's term. -/
theorem PLogG.of_append {ps ps' : PState} (es : List EntryM) (hb : ps'.base = ps.base)
    (hl : ps'.log = ps.log ++ es) (he : ∀ e ∈ es, e.Term' = ps.term) : PLogG ps ps' := by
  intro j t hj h
  rw [hb, hl] at *
  rcases plogTermAt_append_cases _ _ _ j t hj h with h1 | ⟨e, he1, het⟩
  · exact .inl ⟨hj, h1⟩
  · right; rw [← het, he e he1]; exact Int.le_refl _

theorem stamp_mapIdx_term (tm li : w64) (es : List EntryM) :
    ∀ e ∈ es.mapIdx (stamp tm li), e.Term' = tm := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  simp [stamp]

/-- See the section's header. -/
theorem StepC.logG {c : CfgM} {id : w64} {B : Int} {ps : PState} {recv : List Msg}
    {ps' : PState} (H : StepC c id B ps recv ps') :
    (∀ a ∈ recv, a.ty ≠ .app) → PLogG ps ps' := by
  induction H with
  | refl => intro _; exact PLogG.of_eq rfl rfl
  | trans _ _ _ _ _ h1 _ ih1 ih2 =>
    intro Hr j t hj h
    rcases ih2 (fun a ha => Hr a (List.mem_append_right _ ha)) j t hj h with ⟨hj1, h1'⟩ | hle
    · exact ih1 (fun a ha => Hr a (List.mem_append_left _ ha)) j t hj1 h1'
    · exact .inr (Int.le_trans h1.voteLe.1 hle)
  | win s mt ms =>
    intro _
    exact PLogG.of_append [pleaderEntry s] rfl rfl (by
      intro e he; simp only [List.mem_singleton] at he; subst he; rfl)
  | propose m s ents =>
    intro _
    exact PLogG.of_append _ rfl rfl (stamp_mapIdx_term _ _ _)
  | appAccept m s _ _ hty =>
    intro Hr; exact absurd hty (Hr m (List.mem_singleton_self _))
  | snapRestore m s =>
    intro _ j t hj h
    exfalso
    rw [plogTermAt_above _ _ j t hj] at h
    obtain ⟨e, he, -⟩ := h
    simp [psendMsgs] at he
  | readAck m s N =>
    intro _
    obtain ⟨o, r, h⟩ := preadRespondAll_eq id
      ({ s with rd := { s.rd with
           ro := (readonlyAdvance (readonlyRecvAck s.rd.ro m.src m.ctx) N).1 } })
      (readonlyAdvance (readonlyRecvAck s.rd.ro m.src m.ctx) N).2
    rw [h]; exact PLogG.of_eq rfl rfl
  | readSingle m s =>
    intro _
    obtain ⟨o, r, h⟩ := preadRespondAll_eq id s [⟨s.commit, m.src, m.entries⟩]
    rw [h]; exact PLogG.of_eq rfl rfl
  | readReleaseSingle s =>
    intro _
    obtain ⟨o, r, h⟩ := preadRespondAll_eq id ({ s with rd := { s.rd with pend := [] } })
      (s.rd.pend.map (fun p => ⟨s.commit, p.1.From', p.2⟩))
    rw [h]; exact PLogG.of_eq rfl rfl
  | _ => intro _; exact PLogG.of_eq rfl rfl

theorem LogG.of_stepC {c : CfgM} {id : w64} {B : Int} {s s' : NState} {recv : List Msg}
    (H : StepC c id B (toPState s) recv (toPState s')) (Hr : ∀ a ∈ recv, a.ty ≠ .app) :
    LogG s s' :=
  StepC.logG H Hr

/-- The step in the mode's model does not move the code's term back, nor its vote within a term. -/
theorem GMode.StepOut.voteLe {md : GMode} {c : CfgM} {id : w64} {m : MessageM}
    {s s' : NState} {md' : GMode} (H : md.StepOut c id m s s' md') :
    PVoteLe (toPState s) (toPState s') := by
  cases md with
  | static =>
    obtain ⟨-, B, recv, H⟩ := H
    exact StepC.voteLe H
  | dyn dec c0 h0 g =>
    obtain ⟨g', -, -, B, recv, H⟩ := H
    exact StepR.voteLe H

/-- A queued snapshot either survived the step or was stamped after the initial
term, at an index committed by the end of the step. -/
def SnapQueueStep (s s' : PState) : Prop :=
  ∀ m ∈ s'.outbox, m.ty = .snap → m ∈ s.outbox ∨
    (uint.Z s.term ≤ uint.Z m.term ∧ uint.Z m.index ≤ uint.Z s'.commit)

theorem SnapQueueStep.trans {a b c : PState} (hab : SnapQueueStep a b)
    (hbc : SnapQueueStep b c) (ht : uint.Z a.term ≤ uint.Z b.term)
    (hc : uint.Z b.commit ≤ uint.Z c.commit) : SnapQueueStep a c := by
  intro m hm hs
  rcases hbc m hm hs with hm | ⟨ht', hi⟩
  · rcases hab m hm hs with hm | ⟨ht', hi⟩
    · exact .inl hm
    · exact .inr ⟨ht', Int.le_trans hi hc⟩
  · exact .inr ⟨Int.le_trans ht ht', hi⟩

theorem SnapQueueStep.congr {a b a' b' : PState} (h : SnapQueueStep a b)
    (ha : a'.outbox = a.outbox) (ht : a'.term = a.term)
    (hb : b'.outbox = b.outbox) (hc : b'.commit = b.commit) : SnapQueueStep a' b' := by
  unfold SnapQueueStep at *
  rw [ha, ht, hb, hc]; exact h

private theorem preadRespondAll_snap_mem (id : w64) (s : PState) (qs : List ReadReq)
    (m : Msg) (ht : m.ty = .snap) (hm : m ∈ (preadRespondAll id s qs).outbox) :
    m ∈ s.outbox := by
  induction qs generalizing s with
  | nil => exact hm
  | cons q qs ih =>
    have h := ih (preadRespond id s q) hm
    unfold preadRespond at h
    split at h
    · split at h <;> exact h
    · simp only [psendMsgs_outbox, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · exact h
      · contradiction

private theorem ReplOk.snap_bounds {id : w64} {s : PState} {m : Msg}
    (hr : ReplOk id s m) (ht : m.ty = .snap) :
    uint.Z s.term ≤ uint.Z m.term ∧ uint.Z m.index ≤ uint.Z s.commit := by
  rcases hr with ha | hs
  · have h := ha.1; rw [ht] at h; contradiction
  · exact ⟨Int.le_of_eq (congrArg (fun t : w64 => uint.Z t) hs.2.2.1.symm), hs.2.2.2.2.2.1⟩

theorem StepC.snapQueue {c : CfgM} {id : w64} {B : Int} {s s' : PState}
    {recv : List Msg} (h : StepC c id B s recv s') : SnapQueueStep s s' := by
  induction h with
  | trans _ _ _ _ _ h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂ h₁.voteLe.1 h₂.commit_mono
  | drain _ _ h => exact fun _ hm _ => .inl (h.subset hm)
  | win s mt ms _ _ _ _ hr =>
    intro m hm ht
    rcases List.mem_append.1 hm with h | h
    · exact .inl h
    rcases List.mem_append.1 h with h | h
    · cases List.mem_singleton.1 h; contradiction
    · exact .inr ((hr m h).snap_bounds ht)
  | sendApps s ms _ hr =>
    intro m hm ht
    rcases List.mem_append.1 hm with h | h
    · exact .inl h
    · exact .inr ((hr m h).snap_bounds ht)
  | beat s ms _ hh =>
    intro m hm ht
    rcases List.mem_append.1 hm with hm | hm
    · exact .inl hm
    · have he := (hh m hm).1; rw [ht] at he; contradiction
  | readAck | readSingle | readReleaseSingle =>
    intro m hm ht
    have h := preadRespondAll_snap_mem id _ _ m ht hm
    exact .inl h
  | campaign =>
    intro m hm ht
    rcases List.mem_append.1 hm with h | h
    · exact .inl h
    rcases List.mem_cons.1 h with he | h
    · have hy : m.ty = .voteResp := congrArg Msg.ty he
      rw [ht] at hy; cases hy
    · obtain ⟨v, _, he⟩ := List.mem_map.1 h
      have hy : m.ty = .vote := congrArg Msg.ty he.symm
      rw [ht] at hy; cases hy
  | _ =>
    intro m hm ht
    apply Or.inl
    first
    | exact hm
    | rcases List.mem_append.1 hm with h | h
      · exact h
      · cases List.mem_singleton.1 h
        first | contradiction | simp_all [Msg.plain, Msg.mk, Msg.mkV, pselfAck]

theorem StepR.snapQueue {Adm : List EntryM → CCState → Prop} {dec : CCDec} {id : w64}
    {B : Int} {s s' : RState} {recv : List Msg} (h : StepR Adm dec id B s recv s') :
    SnapQueueStep s.p s'.p := by
  induction h with
  | trans _ _ _ _ _ h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂ h₁.voteLe.1 h₂.commit_mono
  | drain _ _ h => exact fun _ hm _ => .inl (h.subset hm)
  | win s mt ms _ _ _ _ hr =>
    intro m hm ht
    rcases List.mem_append.1 hm with h | h
    · exact .inl h
    rcases List.mem_append.1 h with h | h
    · cases List.mem_singleton.1 h; contradiction
    · exact .inr ((hr m h).snap_bounds ht)
  | sendApps s ms _ hr =>
    intro m hm ht
    rcases List.mem_append.1 hm with h | h
    · exact .inl h
    · exact .inr ((hr m h).snap_bounds ht)
  | beat s ms _ hh =>
    intro m hm ht
    rcases List.mem_append.1 hm with hm | hm
    · exact .inl hm
    · have he := (hh m hm).1; rw [ht] at he; contradiction
  | readAck | readSingle | readReleaseSingle =>
    intro m hm ht
    have h := preadRespondAll_snap_mem id _ _ m ht hm
    exact .inl h
  | campaign =>
    intro m hm ht
    rcases List.mem_append.1 hm with h | h
    · exact .inl h
    rcases List.mem_cons.1 h with he | h
    · have hy : m.ty = .voteResp := congrArg Msg.ty he
      rw [ht] at hy; cases hy
    · obtain ⟨v, _, he⟩ := List.mem_map.1 h
      have hy : m.ty = .vote := congrArg Msg.ty he.symm
      rw [ht] at hy; cases hy
  | _ =>
    intro m hm ht
    apply Or.inl
    first
    | exact hm
    | rcases List.mem_append.1 hm with h | h
      · exact h
      · cases List.mem_singleton.1 h
        first | contradiction | simp_all [Msg.plain, Msg.mk, Msg.mkV, pselfAck]

theorem GMode.StepOut.snapQueue {md : GMode} {c : CfgM} {id : w64} {m : MessageM}
    {s s' : NState} {md' : GMode} (h : md.StepOut c id m s s' md') :
    SnapQueueStep (toPState s) (toPState s') := by
  cases md with
  | static => obtain ⟨-, B, recv, h⟩ := h; exact h.snapQueue
  | dyn dec c0 h0 g => obtain ⟨g', -, -, B, recv, h⟩ := h; exact h.snapQueue

/-- The protocol facts a tick must carry across the two possible local steps. -/
structure TickProgress (s s' : NState) : Prop where
  commit : uint.Z s.logst.committed ≤ uint.Z s'.logst.committed
  vote : PVoteLe (toPState s) (toPState s')
  queue : SnapQueueStep (toPState s) (toPState s')

theorem TickProgress.refl (s : NState) : TickProgress s s :=
  ⟨Int.le_refl _, PVoteLe.refl _, fun _ h _ => .inl h⟩

theorem TickProgress.trans {a b c : NState} (h : TickProgress a b) (h' : TickProgress b c) :
    TickProgress a c :=
  ⟨Int.le_trans h.commit h'.commit, h.vote.trans h'.vote,
    h.queue.trans h'.queue h.vote.1 h'.commit⟩

/-- A step of any message but a `MsgStorageApplyResp`, a `MsgSnap` and (2026-10-28, stage U3) a
snapshot's acknowledgement (a `MsgStorageAppendResp` that moves `applied`) keeps the mode (the
configuration index does not move, `CidxMove`). -/
theorem GMode.StepOut.keep {md : GMode} {c : CfgM} {id : w64} {m : MessageM}
    {s s' : NState} {md' : GMode} (H : md.StepOut c id m s s' md')
    (hm : m.Type' ≠ MsgStorageApplyResp) (hs : m.Type' ≠ MsgSnap := by first | assumption | (intro h; simp_all) | decide)
    (ha : m.Type' = MsgStorageAppendResp → s'.logst.applied = s.logst.applied) :
    md' = md := by
  cases md with
  | static => exact H.1
  | dyn dec c0 h0 g =>
    obtain ⟨g', Hcm, rfl, -⟩ := H
    rcases Hcm with h | rfl | ⟨h, -⟩ | ⟨h, h2, -⟩
    · exact absurd h.1 hs
    · rfl
    · exact absurd h hm
    · exact absurd (ha h) h2

/-- (2026-10-25, T-M M2b) The dynamic mode's campaign guard of a pre-candidate (`PreGuard`, at the
ghost part's full prefix); nothing in the static mode. -/
def GMode.Guard (md : GMode) (s : NState) : Prop :=
  match md with
  | .static => True
  | .dyn _ _ _ g => PreGuardF g.fp s

/-- At a node that is no pre-candidate in the dynamic mode, the guard holds vacuously. -/
theorem GMode.Guard.of_nonpre {md : GMode} {s : NState}
    (h : md.isDyn = true → s.role ≠ .preCandidate) : md.Guard s := by
  cases md with
  | static => trivial
  | dyn dec c0 h0 g => exact fun _ hp => absurd hp (h rfl)

/-- The dynamic mode's premises of a step, for a message that is no snapshot, no storage-apply
acknowledgement and no proposal: only a pre-candidate's campaign guard (`GMode.Guard`; until
2026-10-25 that the node is no pre-candidate). -/
theorem GMode.Pre.of_other {md : GMode} {c : CfgM} {m : MessageM} {ents : List EntryM}
    {s : NState} (_h1 : m.Type' ≠ MsgSnap) (h2 : md.Guard s)
    (h3 : m.Type' ≠ MsgStorageApplyResp) (h4 : m.Type' ≠ MsgProp) (ht : md.Tie c s) :
    md.Pre c m ents s := by
  cases md with
  | static => trivial
  | dyn dec c0 h0 g =>
    exact ⟨ht, h2, fun h => absurd h h3, fun h => absurd h h4⟩

/-- The configuration tie, from the premises. -/
theorem GMode.Pre.tie {md : GMode} {c : CfgM} {m : MessageM} {ents : List EntryM} {s : NState}
    (h : md.Pre c m ents s) : md.Tie c s := by
  cases md with
  | static => trivial
  | dyn dec c0 h0 g => exact h.1

/-- `GMode.Pre` gives `DynHyp` at any end state whose `applied` moved at most to the
acknowledged index, given the invariant (`applied ≤` the configuration index). -/
theorem GMode.Pre.dynHyp {md : GMode} {c : CfgM} {m : MessageM} {ents : List EntryM}
    {s s' : NState} (h : md.Pre c m ents s) (Hns : m.Type' ≠ MsgSnap)
    (Hap : m.Type' = MsgStorageApplyResp →
      s'.logst.applied = s.logst.applied ∨
      ∃ e, ents.getLast? = some e ∧ s'.logst.applied = w64Max e.Index' s.logst.applied)
    {dec : CCDec} {c0 : CCState} {h0 : CfgOk c0} {g : RGh} (hmd : md = .dyn dec c0 h0 g)
    {d' : CCDec} (HI : RInv d' c0 (rOf s g)) :
    (g.cfg.cfg = c ∨ BootFol s) ∧ DynHyp (effDec dec g.decs) m s s' g := by
  subst hmd
  obtain ⟨ht, h2, h3, h4⟩ := h
  refine ⟨ht, Hns, h2 HI.full.1, HI.full, fun hty => ?_, h4⟩
  have Hac : uint.nat s.logst.applied ≤ g.cidx := HI.applied_cidx
  have Hempty : ∀ n, n ≤ g.cidx →
      CfgKeep (effDec dec g.decs) (rOf s g).full g.cidx n (rOf s g).cfg :=
    fun n hn => CfgKeep.of_le hn
  rcases Hap hty with ha | ⟨e, he, ha⟩
  · rw [ha]; exact Hempty _ Hac
  · rw [ha]
    unfold w64Max
    split
    · exact h3 hty e he
    · exact Hempty _ Hac

end mode

/-! ### The snapshots' certificates as raft carries them, and the cluster's (U8 v2, 2026-10-29)

Raft's log and struct are γ-free: they carry a snapshot's certificate as the γ-free pins of its
storage names `sn` -- a stored snapshot's validity (`svCert sn`, the contract's `snapshotValid`)
and a received snapshot's certificate (`ksnCert sn`). `storCertOk γ sn` ties them to the cluster's
certificates (`raftSnapCertD γ`): a stored snapshot's validity gives its certificate (what a
`Ready` hands out with a `MsgSnap` from the storage), a received one's pin is the certificate
(both ways: `raft.Step` pins the one a `MsgSnap` carries). The node level proves it (step 4 of
U8 v2) from the pins. Until U8 v2 the storage kept a registry of certified snapshots (`storCert`),
tied to raft's both ways (D22 S-b′2/S-r). -/

section certLink
variable [GooseExts] {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF] [StorageModel GF]

/-- The namespace of the certificates' invariant (2026-10-27: the cluster's, `RaftNames.reCertNs`). -/
def raftCertN (γ : RaftNames) : Namespace := γ.reCertNs

/-- See above. -/
def storCertOk (γ : RaftNames) (sn : StorNames) : IProp GF :=
  iprop(□ (∀ (sv : SnapshotM) (E : CoPset), ⌜↑(raftCertN γ) ⊆ E⌝ -∗ svCert sn sv ={E}=∗
      raftSnapCertD γ (snapTrip sv sv.Metadata'.ConfState'.lists)) ∗
    □ (∀ (k : SnapTrip) (E : CoPset), ⌜↑(raftCertN γ) ⊆ E⌝ -∗ ksnCert sn k ={E}=∗
      raftSnapCertD γ k) ∗
    □ (∀ (k : SnapTrip) (E : CoPset), ⌜↑(raftCertN γ) ⊆ E⌝ -∗ raftSnapCertD γ k ={E}=∗
      ksnCert sn k))

instance storCertOk_persistent (γ : RaftNames) (sn : StorNames) :
    Persistent (storCertOk (GF := GF) γ sn) := by
  unfold storCertOk; infer_instance

/-- (2026-11-02, durability stage II (p)) **The attach record's terms are the committed log's**:
every term the storage names record (`sn.ct`, up to `sn.c0`) is the one at its index of a committed
log. What a restarted node needs to hand the recorded terms out again as the committed log's
(`SdtTie`, `ownRaftLog_certify_gap`); vacuous without a record (`StartNode`, `ct = []`). -/
def ctCommitted (γ : RaftNames) (sn : StorNames) : IProp GF :=
  iprop(∃ Lc : List EntryM, isCommitted γ Lc ∗
    ⌜∀ (i : Nat) (t : w64), (i, t) ∈ sn.ct → i ≤ sn.c0 →
      1 ≤ i ∧ (Lc[i - 1]?).map EntryM.Term' = some t⌝)

variable [CrashGS GF] in
instance ctCommitted_persistent (γ : RaftNames) (sn : StorNames) :
    Persistent (ctCommitted (GF := GF) γ sn) := by
  unfold ctCommitted; infer_instance

end certLink

section ghost
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF] [StorageModel GF]

/-- What the mode keeps beyond `ownRaftGhost`: statically, the configuration's voters are the
ghost state's, and (D19p, 2026-10-18) its voters and learners -- the ids the tracker holds -- and
the node are within the ghost state's tracked bound (`TrackedOk`); dynamically, `ownRaftGhostR`'s invariant, full prefix records and campaign
record (until 2026-12-04, route (A), with the ghost part over the configuration: now `GMode.Tie`). -/
def ghostRestM (γ : RaftNames) : GMode → CfgM → w64 → NState → IProp GF
  | .static, c, id, _ => iprop(⌜CfgStatic γ c ∧ TrackedOk γ c id⌝)
  | .dyn dec c0 h0 g, c, id, s =>
    -- (2026-10-28, the decision switch) over the decisions the node witnessed (`g.decs`)
    -- (2026-12-04, raft boot-pending route (A)) no configuration tie (`g.cfg.cfg = c` until then):
    -- it is `raft.Step`'s premise (`GMode.Tie`, in `GMode.Pre`), which the `RawNode` keeps
    iprop(⌜γ.dyn = some (DynCfg.ofFold dec c0 h0) ∧
        RInv (effDec dec g.decs) c0 (rOf s g)⌝ ∗ decLb γ g.decs ∗
      -- (2026-11-01, durability R5) no candidate campaign record: it may be pending
      logRecs γ base0 g.fp)

/-- (2026-11-10, trace-check Q8 stage 1 slice 10) **In a traced cluster, the node's outbox carries its
messages' numbers** (`MsgTrOk`, `Protocol/GhostState.lean`): what a `Ready` hands out with them
(`isMessageC`). A clause of `NsLink`. -/
def OutTr (γ : RaftNames) (s : NState) : Prop :=
  ∀ m ∈ s.outbox, MsgTrOk γ m

/-- (Q8 stage 1 slice 10) **A step's outbox, traced**: every message of the new state's outbox was in
the old one or carries its numbers (`Msg.TrOk`), when the node is traced (`NGhost.tr`). What a
traced `raft.Step` proves from its send lines (each proves `Msg.NumsBelow` of its message for the
line's `TraceEv.Ok`); vacuous untraced (`OutTrStep.of_none`). -/
def OutTrStep (s s' : NState) : Prop :=
  s.gh.tr.isSome → ∀ m ∈ s'.outbox, m ∈ s.outbox ∨ m.TrOk

theorem OutTrStep.of_none {s s' : NState} (h : s.gh.tr = none) : OutTrStep s s' := by
  intro h'; rw [h] at h'; cases h'

/-- A step that keeps the outbox's messages (or drops some). -/
theorem OutTrStep.of_sub {s s' : NState}
    (h : ∀ m ∈ s'.outbox, m ∈ s.outbox) : OutTrStep s s' :=
  fun _ m hm => .inl (h m hm)

/-- (Q8 stage 1 slice 10) `OutTrStep` at an untraced node's step, from the context's `s.gh.tr = none`
(`raft.Step`'s untraced branches), or of a step that keeps or drops messages: the default of the
helpers' `OutTrStep` argument, so that their untraced callers are unchanged. -/
macro "outtr_tac" : tactic => `(tactic| first
  | exact OutTrStep.of_none (by assumption)
  | exact OutTrStep.of_none (by simp_all)
  | (apply OutTrStep.of_sub; intro _ hm; first | exact hm | simp_all))

/-- (2026-11-12, trace-check design §3.6, implementation step 2) **No read-index request pending**: the
read-only queue and the pending `MsgReadIndex` messages empty. A leader answers a read only from these
(`readRespondAll` of `readonlyAdvance`'s confirmed requests, `releasePendingReadIndexMessages`), so a
node in this state queues no `MsgReadIndexResp`; only a stepped `MsgReadIndex` fills them (`reset`
empties the queue, nothing else adds to either). -/
def ReadIdle (s : NState) : Prop := s.rd.ro.pending = [] ∧ s.rd.pend = []

/-- **A traced node's scope** (design §3.6): no leader transfer in progress (`lt = 0`: no
`MsgTimeoutNow`) and no read pending (`ReadIdle`: no `MsgReadIndexResp`). -/
def TrScope (s : NState) : Prop := s.lt = W64 0 ∧ ReadIdle s

/-- **A message a traced node may hand out** (design §3.6): of a traced type, or a forwarded proposal
of normal entries (type `0`, `EntryNormal`, `InvRaftlog.lean`, which this module does not import). -/
def TrOutMsg (m : Msg) : Prop :=
  m.ty.traced = true ∨ (m.ty = .propose ∧ ∀ e ∈ m.entries, e.Type' = W32 0)

/-- **A traced step in scope stays in scope and queues only `TrOutMsg`s** (design §3.6, A2): what
`stepBundle_traced.statement`'s end resource records of the step; vacuous untraced or out of scope. -/
def OutTyStep (s s' : NState) : Prop :=
  s.gh.tr.isSome → TrScope s → TrScope s' ∧ ∀ m ∈ s'.outbox, m ∈ s.outbox ∨ TrOutMsg m

theorem OutTyStep.of_none {s s' : NState} (h : s.gh.tr = none) : OutTyStep s s' := by
  intro h'; rw [h] at h'; cases h'

/-- A message of a traced type is a `TrOutMsg`. -/
theorem TrOutMsg.of_traced {m : Msg} (h : m.ty.traced = true) : TrOutMsg m := .inl h

/-- `TrScope` reads `lt` and the read state only. -/
theorem TrScope.congr {s s' : NState} (hl : s'.lt = s.lt) (hr : s'.rd.ro.pending = s.rd.ro.pending)
    (hp : s'.rd.pend = s.rd.pend) (h : TrScope s) : TrScope s' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨hl.trans h1, hr.trans h2, hp.trans h3⟩

/-- A step that keeps the scope's fields and the outbox's prefix, its new messages `TrOutMsg`s. -/
theorem OutTyStep.of_app {s s' : NState} (ms : List Msg) (ho : s'.outbox = s.outbox ++ ms)
    (hl : s'.lt = s.lt) (hr : s'.rd.ro.pending = s.rd.ro.pending) (hp : s'.rd.pend = s.rd.pend)
    (hm : TrScope s → ∀ m ∈ ms, TrOutMsg m) : OutTyStep s s' := by
  intro _ hs
  refine ⟨TrScope.congr hl hr hp hs, fun m h => ?_⟩
  rw [ho, List.mem_append] at h
  rcases h with h | h
  · exact .inl h
  · exact .inr (hm hs m h)

/-- `OutTyStep.of_app` with the scope's preservation given whole. -/
theorem OutTyStep.of_app' {s s' : NState} (ms : List Msg) (ho : s'.outbox = s.outbox ++ ms)
    (hs : TrScope s → TrScope s') (hm : TrScope s → ∀ m ∈ ms, TrOutMsg m) : OutTyStep s s' := by
  intro _ h
  refine ⟨hs h, fun m hm' => ?_⟩
  rw [ho, List.mem_append] at hm'
  rcases hm' with hm' | hm'
  · exact .inl hm'
  · exact .inr (hm h m hm')

/-- (Implementation step 2) `OutTyStep s s'` at an end state `s'` that is `s`'s record updated, its outbox
`s`'s with messages of traced types appended (a receive path's answer), `reset` or not. -/
macro "outty_tac" : tactic => `(tactic| (
  first
  | refine OutTyStep.of_app' _ rfl ?_ ?_
  | refine OutTyStep.of_app' [] (List.append_nil _).symm ?_ ?_
  · first
    | exact TrScope.congr rfl rfl rfl
    | exact fun h => ⟨rfl, rfl, h.2.2⟩
    | exact fun h => ⟨h.1, rfl, h.2.2⟩
  · intro _ x hx
    simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false, List.mem_append] at hx
    all_goals first
    | (subst hx; exact .inl rfl)
    | (rcases hx with rfl | rfl <;> exact .inl rfl)))

/-- A step-down (`becomeFollower`, its `Progress` values `pvs`) queues nothing and resets the scope. -/
theorem OutTyStep.becomeFollower (s : NState) (t l : w64) (pvs : GMap w64 Progress) :
    OutTyStep s { becomeFollower s t l with prvals := pvs } :=
  OutTyStep.of_app' [] (List.append_nil _).symm (fun h => ⟨rfl, rfl, h.2.2⟩)
    (fun _ _ h => absurd h List.not_mem_nil)

theorem OutTyStep.refl (s : NState) : OutTyStep s s := fun _ h => ⟨h, fun _ hm => .inl hm⟩

/-- An aborted leader transfer (`abortLeaderTransfer`, the ticks'). -/
theorem OutTyStep.ltZero (s : NState) : OutTyStep s { s with lt := W64 0 } :=
  fun _ h => ⟨⟨rfl, h.2⟩, fun _ hm => .inl hm⟩

/-- A step that only queues messages. -/
theorem OutTyStep.sendMsgs {s : NState} {ms : List Msg} (h : TrScope s → ∀ m ∈ ms, TrOutMsg m) :
    OutTyStep s (sendMsgs s ms) := OutTyStep.of_app ms rfl rfl rfl rfl h

/-- Composition: a step in scope, then another from its end state. -/
theorem OutTyStep.trans {s s1 s' : NState} (hg : s1.gh.tr = s.gh.tr) (h1 : OutTyStep s s1)
    (h2 : OutTyStep s1 s') : OutTyStep s s' := by
  intro ht hs
  obtain ⟨hs1, ho1⟩ := h1 ht hs
  obtain ⟨hs', ho'⟩ := h2 (hg ▸ ht) hs1
  refine ⟨hs', fun m hm => ?_⟩
  rcases ho' m hm with h | h
  · exact ho1 m h
  · exact .inr h

/-- (2026-10-19, D21 M3) The node's no-snapshot mode (`NGhost.ns`) is the cluster's
(`RaftNames.reNoSnap`): of a cluster with a non-empty bootstrap log (`RaftNames.noSnap_boot`), what
the leader's rejection handling reads of the messages (`isMessage`'s clause of a rejecting
`appResp`), and what the messages a `Ready` hands out say (`isRaftMsg`). Set with the node
(`Bootstrap`), kept by every step. (2026-10-19, D21 M2r) And leader transfer is off
(`NGhost.xf`) exactly in the cluster's no-transfer mode (2026-10-19, D22 S-a:
`RaftNames.reNoXfer`, its own flag; until then the no-snapshot mode's). (2026-10-20, D22 S-c) And
the node is past term `0` for good (`NGhost.bt`) exactly in that mode too, its bootstrap log's.
(raft-final phase 1, 2026-10-29, U9: the no-transfer mode's two flags deleted with the mode; what is
left goes with `NGhost.ns` in phase 2's raft-level track, the no-snapshot mode being off at raft's
level, `NsCap`.) (2026-11-10, trace-check Q8 stage 1 slice 10) And the node's trace mode (`NGhost.tr`)
is the cluster's (`RaftNames.reTrace`), and in a traced cluster every message of its outbox carries
its numbers (`OutTr`): what a `Ready` hands out with them (`isMessageC`'s `MsgTrOk`). Kept by every
step of an untraced node; a traced `raft.Step` keeps it from its send lines. -/
def NsLink (γ : RaftNames) (s : NState) : Prop :=
  s.gh.ns = γ.reNoSnap ∧ s.gh.tr = γ.reTrace ∧ OutTr γ s

theorem NsLink.boot {γ : RaftNames} {s : NState} (H : NsLink γ s) (h : s.gh.ns = true) :
    γ.reBoot ≠ [] :=
  RaftNames.noSnap_boot (by rw [← H.1]; exact h)

/-- (Q8 stage 1 slice 10) An untraced node's cluster is untraced. -/
theorem NsLink.trace_none {γ : RaftNames} {s : NState} (H : NsLink γ s) (h : s.gh.tr = none) :
    γ.reTrace = none := H.2.1 ▸ h

/-- (Q8 stage 1 slice 10) **`NsLink` at a new state of the same ghost flags**: its outbox's messages
were the old outbox's, or (traced) carry their numbers. What every step gives (an untraced node's
vacuously, `OutTrStep.of_none`). -/
theorem NsLink.step {γ : RaftNames} {s s' : NState} (H : NsLink γ s) (hg : s'.gh = s.gh)
    (ho : OutTrStep s s') : NsLink γ s' := by
  refine ⟨by rw [hg]; exact H.1, by rw [hg]; exact H.2.1, fun m hm htr => ?_⟩
  rcases ho (by rw [H.2.1]; exact htr) m hm with h | h
  · exact H.2.2 m h htr
  · exact h

/-- (D22 S-b′3, 2026-10-20; U8 v2, 2026-10-29: over the storage names, in every mode) The node's
snapshot certificates are tied to the cluster's (`storCertOk`): a `Ready` certifies the `MsgSnap`s
it hands out from them, a `MsgSnap`'s `raft.Step` pins its snapshot's. Until U8 v2 the no-snapshot
mode needed no link (`⌜γ.reNoSnap = true⌝ ∨ …`); the mode is dropped at raft's level (a node's
`NGhost.ns` is off, `ownRaftPhys`'s `Hnsoff`). (out_size C2) And the storage is sized exactly
when the cluster bounds proposed data (`sn.sz`, the node API's `isStorage`): what raft's log
invariant on entry objects reads the storage's sizes from. (out_size C3) With the cluster's bound on
proposed data at most `2^31` and met by the bootstrap log's entries (`clusterInv`): what sizes the
entries a node builds from proposals and from the bootstrap log. -/
def certLink (γ : RaftNames) (sn : StorNames) : IProp GF :=
  iprop(storCertOk γ sn ∗ ctCommitted γ sn ∗ ⌜sn.sz = γ.maxData.isSome⌝ ∗
    ⌜∀ b, γ.maxData = some b → b ≤ 2 ^ 31 ∧ ∀ e ∈ γ.reBoot, e.Data'.length ≤ b⌝)

instance certLink_persistent (γ : RaftNames) (sn : StorNames) :
    Persistent (certLink (GF := GF) γ sn) := by
  unfold certLink; infer_instance

/-- (raft-final, 2026-10-29, U7: the design's §2.2) **The stamped transfer requests' witnesses**
(persistent): every `(To, Term)` the node recorded in `NGhost.xw` (the stamped `MsgTransferLeader`s
it queued, `XfOk`) has its destination leading at that term. What a `Ready` gives each such
message (`isRaftMsg`'s transfer clause). (antithesis parity B1, option (b)) And the timeout requests'
witnesses (`xtW`). -/
def xtW (γ : RaftNames) (s : NState) : IProp GF :=
  iprop([∗map] p ↦ _u ∈ s.gh.xt, ∃ i : w64, ⌜uint.Z i ≠ 0⌝ ∗ isAcked γ p.1 p.2 i)

/-- (2026-11-30, #66 tier 2, T2 stage 2) **The recorded append responses' witnesses** (persistent):
every `(From, Term)` the node recorded in `NGhost.ak` has its sender's entered acknowledgement at that
term (`ackFrag`, at some index). -/
def akW (γ : RaftNames) (s : NState) : IProp GF :=
  iprop([∗map] p ↦ _u ∈ s.gh.ak, ∃ i : w64, ackFrag γ p.1 p.2 i)

/-- I-R. (W02 `hBF`, 2026-12-13) **The recorded peers' evidence** (persistent): every peer in
`NGhost.pe` has `peerEvidence` in a bootstrapped cluster. What a leader's tracker reads off a peer whose
`active` flag is set (`PrvalsOk`'s clause), for the snapshot it sends there (`queuedPeer`). -/
def peW (γ : RaftNames) (s : NState) : IProp GF :=
  iprop([∗map] k ↦ _u ∈ s.gh.pe, □ (⌜γ.reBoot ≠ []⌝ -∗ peerEvidence γ k))

/-- (antithesis parity B1, option (b)) **The timeout requests' witnesses** (persistent): every
`(To, Term)` the node recorded in `NGhost.xt` (the `MsgTimeoutNow`s it queued, `XQOk`) has its
destination's acknowledgement of an index past `0` at that term (durable, `isAcked`). What a `Ready`
gives each such message (`isRaftMsg`'s timeout clause). -/
def xfW (γ : RaftNames) (s : NState) : IProp GF :=
  iprop(([∗map] p ↦ _u ∈ s.gh.xw, isLeader γ p.1 p.2) ∗ xtW γ s ∗ akW γ s ∗ peW γ s)

variable [CrashGS GF] in
instance xtW_persistent (γ : RaftNames) (s : NState) : Persistent (xtW (GF := GF) γ s) := by
  unfold xtW; infer_instance

variable [CrashGS GF] in
instance akW_persistent (γ : RaftNames) (s : NState) : Persistent (akW (GF := GF) γ s) := by
  unfold akW; infer_instance

variable [CrashGS GF] in
instance peW_persistent (γ : RaftNames) (s : NState) : Persistent (peW (GF := GF) γ s) := by
  unfold peW; infer_instance

variable [CrashGS GF] in
instance xfW_persistent (γ : RaftNames) (s : NState) : Persistent (xfW (GF := GF) γ s) := by
  unfold xfW; infer_instance

/-- What the mode keeps beyond `ownRaftGhost` (`ghostRestM`), (D21 M3) `NsLink`, (D22 S-b′3) the
storage's certificate link (`certLink`), and (raft-final, 2026-10-29, U7: the design's §2.1, §2.4)
the leader witness (`leadW`) and the stamped transfer requests' witnesses (`xfW`), each a framed
conjunct of its own: the proofs that move neither `lead`, `term` nor `NGhost.xw` keep them. -/
def ghostRest (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState) : IProp GF :=
  iprop(⌜NsLink γ s⌝ ∗ ghostRestM γ md c id s ∗ certLink γ s.gh.sn ∗ leadW γ id (toPState s) ∗
    xfW γ s)

theorem ghostRest_nsLink (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState) :
    ghostRest (GF := GF) γ md c id s ⊢ ⌜NsLink γ s⌝ ∗ ghostRest γ md c id s := by
  unfold ghostRest
  iintro ⟨%Hn, H⟩
  iframe H
  isplitr <;> ipureintro <;> exact Hn

/-- (2026-10-25, T-M M2c) The node's configuration has a voter, in either mode: statically the
ghost state's voters (`RaftNames.reCfg_ne`), dynamically a fold of the changes from a good
configuration (`cfgFold_ok`). What a leader that need not be a voter itself (removed without
`StepDownOnRemoval`) needs for its quorums. (2026-12-04, route (A)) Dynamically given the
configuration tie (`Ht`, at the invariant: what `DynHypFor` gives), vacuous at a boot-pending
follower. -/
theorem ghostRest_voters_ne (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState)
    (Ht : ∀ dec c0 h0 g, md = .dyn dec c0 h0 g → ∀ d' : CCDec, RInv d' c0 (rOf s g) →
      g.cfg.cfg = c ∨ BootFol s) :
    ghostRest (GF := GF) γ md c id s ⊢ ⌜s.role = .leader → c.voters ≠ ∅⌝ ∗ ghostRest γ md c id s := by
  have Hne : ∀ c : CfgM, c.incoming ≠ ∅ → c.voters ≠ ∅ := by
    intro c hi hv
    apply hi
    apply GMap.set_eq
    intro x
    refine ⟨fun hx => ?_, fun hx => absurd hx (GMap.not_elem_of_empty _)⟩
    have := GMap.elem_of_union_l c.outgoing hx
    rw [show c.incoming ∪ c.outgoing = c.voters from rfl, hv] at this
    exact absurd this (GMap.not_elem_of_empty _)
  cases md with
  | static =>
    unfold ghostRest
    simp only [ghostRestM]
    iintro ⟨%Hn, %HC, #Hl⟩
    isplitr
    · ipureintro; intro _; rw [CfgStatic.voters HC.1]; exact γ.reCfg_ne
    iframe Hl
    ipureintro; exact ⟨Hn, HC⟩
  | dyn dec c0 h0 g =>
    unfold ghostRest
    simp only [ghostRestM]
    iintro ⟨%Hn, ⟨%Hd, H0, H1⟩, #Hl⟩
    isplitr
    · ipureintro
      intro hl
      have Hok := cfgFold_ok Hd.2.cfg h0
      rcases Ht dec c0 h0 g rfl _ Hd.2 with hc | hb
      · rw [← hc]; exact Hne _ Hok.2.1
      · have h1 := hb.1; rw [hl] at h1; cases h1
    iframe Hl
    isplitr; · ipureintro; exact Hn
    iframe H0 H1
    ipureintro; exact Hd


variable [CrashGS GF] in
/-- (D22 S-b′3) The certificate link, read out. -/
theorem ghostRest_certLink (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState) :
    ghostRest (GF := GF) γ md c id s ⊢ certLink γ s.gh.sn ∗ ghostRest γ md c id s := by
  unfold ghostRest
  iintro ⟨%Hn, H, #Hl, #Hw, #Hx⟩
  iframe Hl H Hw Hx
  ipureintro; exact Hn

variable [CrashGS GF] in
/-- The ghost state `raft.Step` keeps (see the file header). -/
def ownStepGhost (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState) : IProp GF :=
  iprop(ownRaftGhost γ id (toPState s) md.isDyn ∗ ghostRest γ md c id s)

variable [CrashGS GF] in
/-- (2026-11-02, stage II (p)) The certificate link, read out of the ghost state. -/
theorem ownStepGhost_certLink (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState) :
    ownStepGhost (GF := GF) γ md c id s ⊢ certLink γ s.gh.sn ∗ ownStepGhost γ md c id s := by
  iintro H
  iunfold ownStepGhost at H
  icases H with ⟨Hg, Hr⟩
  icases ghostRest_certLink γ md c id s $$ Hr with ⟨#Hl, Hr⟩
  iframe Hl
  iunfold ownStepGhost
  iframe Hg Hr

variable [CrashGS GF] in
/-- (2026-10-19, D21 M2r) The node's modes are the cluster's (`NsLink`), read out. -/
theorem ownStepGhost_nsLink (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState) :
    ownStepGhost (GF := GF) γ md c id s ⊢ ⌜NsLink γ s⌝ ∗ ownStepGhost γ md c id s := by
  iintro H
  iunfold ownStepGhost at H
  icases H with ⟨Hg, Hr⟩
  icases ghostRest_nsLink γ md c id s $$ Hr with ⟨%Hnl, Hr⟩
  isplitr
  · ipureintro; exact Hnl
  iunfold ownStepGhost
  iframe Hg Hr

variable [CrashGS GF] in
/-- `LeadOk` and the leader's own witness, read out of `ownRaftGhost`. -/
private theorem ownRaftGhost_leadInfo (γ : RaftNames) (id : w64) (ps : PState) (md : Bool) :
    ownRaftGhost (GF := GF) γ id ps md ⊢
      ⌜LeadOk id ps⌝ ∗ leaderWit γ id ps ∗ ownRaftGhost γ id ps md := by
  iintro Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  isplitr
  · ipureintro; exact Hlead_ok
  isplitr
  · iexact Hlead
  iapply ownRaftGhost_intro γ id ps γs V πc kl Hsname Hidnz Hmode Hfresh $$ Hslot Hvirt Hpend [] Hout Htally Hlead Hlg [] [] [] Hlcm Hrd
  · ipureintro; exact Hhist
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · iapply durWit_congr γ id ps _ ?_ ?_ ?_ $$ Hdw
    all_goals first | rfl | exact Int.le_refl _

variable [CrashGS GF] in
private theorem leaderWit_isLeader' (γ : RaftNames) (id : w64) (ps : PState)
    (h : ps.role = .leader) : leaderWit (GF := GF) γ id ps ⊢ isLeader γ id ps.term := by
  unfold leaderWit; simp only [h]; exact .rfl

variable [CrashGS GF] in
variable [CrashGS GF] in
/-- (raft-final, 2026-10-29, U7: the design's §2.1) **The node's leader leads its term**: from
`leadW` for another node, from `LeadOk` and `leaderWit` for itself (a node records itself only as
leader). Not at a pre-candidate (raft-final phase 2): `toPState` hides its leader (`lead := 0`),
so nothing witnesses a physical `lead` left there. -/
theorem ownStepGhost_lead (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState)
    (Hr : s.role ≠ .preCandidate) :
    ownStepGhost (GF := GF) γ md c id s ⊢
      (□ (⌜s.lead ≠ W64 0⌝ -∗ isLeader γ s.lead s.term)) ∗ ownStepGhost γ md c id s := by
  iintro H
  iunfold ownStepGhost at H
  icases H with ⟨Hg, Hrest⟩
  icases ownRaftGhost_leadInfo γ id (toPState s) md.isDyn $$ Hg with ⟨%Hlo, #Hlw, Hg⟩
  iunfold ghostRest at Hrest
  icases Hrest with ⟨%Hn, Hm, #Hcl, #Hw, #Hx⟩
  have hl : (toPState s).lead = s.lead := toPState_lead_nonpre s Hr
  isplitr
  · iintro !> %Hnz
    by_cases hid : s.lead = id
    · have hrole : (toPState s).role = .leader :=
        Classical.byContradiction fun h => Hlo h (by rw [hl]; exact hid)
      rw [hid, show s.term = (toPState s).term from rfl]
      iapply leaderWit_isLeader' γ id (toPState s) hrole $$ Hlw
    · rw [← hl, show s.term = (toPState s).term from rfl]
      iunfold leadW at Hw
      iapply Hw
      ipureintro; exact ⟨by rw [hl]; exact Hnz, by rw [hl]; exact hid⟩
  iunfold ownStepGhost
  iframe Hg
  iunfold ghostRest
  iframe Hm Hcl Hw Hx
  ipureintro; exact Hn

variable [CrashGS GF] in
variable [CrashGS GF] in
/-- (raft-final, 2026-10-29, U7: the design's §2.1) **A stamped transfer request to the node at its
term finds it with no leader, if it is a follower**: the request's witness (`isLeader γ id T`, from
`isRaftMsg`) and the node's leader's (`ownStepGhost_lead`) agree (`isLeader_unique`), and a node
records itself only as leader (`LeadOk`). What `raft.Step`'s transfer arm needs (until then a premise
of `RestMsgOk`). -/
theorem ownStepGhost_xferRefute (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState)
    (T : w64) :
    ownStepGhost (GF := GF) γ md c id s ∗ isLeader γ id T ⊢
      ⌜T = s.term → s.role = .follower → s.lead = W64 0⌝ ∗ ownStepGhost γ md c id s := by
  iintro ⟨H, #Hi⟩
  by_cases hc : s.role = .follower ∧ T = s.term
  · obtain ⟨hf, hT⟩ := hc
    subst hT
    icases ownStepGhost_lead γ md c id s (by rw [hf]; decide) $$ H with ⟨#Hl, H⟩
    iunfold ownStepGhost at H
    icases H with ⟨Hg, Hrest⟩
    icases ownRaftGhost_leadInfo γ id (toPState s) md.isDyn $$ Hg with ⟨%Hlo, -, Hg⟩
    by_cases hz : s.lead = W64 0
    · isplitr
      · ipureintro; intro _ _; exact hz
      iunfold ownStepGhost; iframe Hg Hrest
    · ihave #Hl2 : isLeader (GF := GF) γ s.lead s.term $$ []
      · iapply Hl; ipureintro; exact hz
      icases isLeader_unique γ s.lead id s.term $$ Hl2 Hi with %Heq
      exact (Hlo (by rw [toPState_role, hf]; decide)
        (by rw [toPState_lead_nonpre s (by rw [hf]; decide)]; exact Heq)).elim
  · isplitr
    · ipureintro; intro h1 h2; exact absurd ⟨h2, h1⟩ hc
    iexact H

variable [CrashGS GF] in
/-- (antithesis parity B1, option (b)) A big separating conjunction over a set of pairs, one more
pair inserted. -/
private theorem bigSepM_set_insert (Φ : w64 × w64 → Unit → IProp GF) (X : GSet (w64 × w64))
    (p : w64 × w64) :
    Φ p () ∗ ([∗map] q ↦ u ∈ X, Φ q u) ⊢ [∗map] q ↦ u ∈ (insert p X : GSet (w64 × w64)), Φ q u := by
  by_cases hin : p ∈ X
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hin
    have hid : (insert p X : GSet (w64 × w64)) = X :=
      GMap.insert_id _ _ () (by cases u; exact hu)
    rw [hid]
    exact sep_elim_right
  · exact (BigSepM.bigSepM_insert (PROP := IProp GF) (Φ := Φ) (m := X)
      (i := p) (x := ()) (Option.not_isSome_iff_eq_none.1 hin)).2

variable [CrashGS GF] in
/-- Recording a witnessed pair in `NGhost.xw`. -/
private theorem xfW_insert (γ : RaftNames) (s : NState) (p : w64 × w64) :
    isLeader (GF := GF) γ p.1 p.2 ∗ xfW γ s ⊢
      xfW γ { s with gh := { s.gh with xw := insert p s.gh.xw } } := by
  unfold xfW
  have e : ({ s with gh := { s.gh with xw := insert p s.gh.xw } } : NState).gh.xw =
      (insert p s.gh.xw : GSet (w64 × w64)) := rfl
  have ex : xtW (GF := GF) γ ({ s with gh := { s.gh with xw := insert p s.gh.xw } } : NState) =
      xtW γ s := rfl
  have ea : akW (GF := GF) γ ({ s with gh := { s.gh with xw := insert p s.gh.xw } } : NState) =
      akW γ s := rfl
  have ep : peW (GF := GF) γ ({ s with gh := { s.gh with xw := insert p s.gh.xw } } : NState) =
      peW γ s := rfl
  rw [e, ex, ea, ep]
  iintro ⟨#Hl, #Hw, #Ht, #Ha, #Hp⟩
  isplitl []
  · iapply bigSepM_set_insert (fun (q : w64 × w64) (_ : Unit) => isLeader (GF := GF) γ q.1 q.2)
    isplitl []
    · iexact Hl
    · iexact Hw
  · iframe Ht Ha Hp

variable [CrashGS GF] in
/-- (antithesis parity B1, option (b)) Recording a witnessed pair in `NGhost.xt`. -/
private theorem xtW_insert (γ : RaftNames) (s : NState) (p : w64 × w64) :
    (∃ i : w64, ⌜uint.Z i ≠ 0⌝ ∗ isAcked (GF := GF) γ p.1 p.2 i) ∗ xfW γ s ⊢
      xfW γ { s with gh := { s.gh with xt := insert p s.gh.xt } } := by
  unfold xfW xtW
  have e : ({ s with gh := { s.gh with xt := insert p s.gh.xt } } : NState).gh.xt =
      (insert p s.gh.xt : GSet (w64 × w64)) := rfl
  have ew : ({ s with gh := { s.gh with xt := insert p s.gh.xt } } : NState).gh.xw = s.gh.xw := rfl
  have ea : akW (GF := GF) γ ({ s with gh := { s.gh with xt := insert p s.gh.xt } } : NState) =
      akW γ s := rfl
  have ep : peW (GF := GF) γ ({ s with gh := { s.gh with xt := insert p s.gh.xt } } : NState) =
      peW γ s := rfl
  rw [e, ew, ea, ep]
  iintro ⟨#Ha, #Hw, #Ht, #Hk, #Hp⟩
  isplitl []
  · iexact Hw
  isplitl []
  · iapply bigSepM_set_insert
      (fun (q : w64 × w64) (_ : Unit) => iprop(∃ i : w64, ⌜uint.Z i ≠ 0⌝ ∗ isAcked (GF := GF) γ q.1 q.2 i))
    isplitl []
    · iexact Ha
    · iexact Ht
  · iframe Hk Hp

variable [CrashGS GF] in
/-- (2026-11-30, #66 tier 2, T2 stage 2) Recording a witnessed pair in `NGhost.ak`. -/
private theorem akW_insert (γ : RaftNames) (s : NState) (p : w64 × w64) :
    (∃ i : w64, ackFrag (GF := GF) γ p.1 p.2 i) ∗ xfW γ s ⊢
      xfW γ { s with gh := { s.gh with ak := insert p s.gh.ak } } := by
  unfold xfW akW
  have e : ({ s with gh := { s.gh with ak := insert p s.gh.ak } } : NState).gh.ak =
      (insert p s.gh.ak : GSet (w64 × w64)) := rfl
  have ew : ({ s with gh := { s.gh with ak := insert p s.gh.ak } } : NState).gh.xw = s.gh.xw := rfl
  have et : xtW (GF := GF) γ ({ s with gh := { s.gh with ak := insert p s.gh.ak } } : NState) =
      xtW γ s := rfl
  have ep : peW (GF := GF) γ ({ s with gh := { s.gh with ak := insert p s.gh.ak } } : NState) =
      peW γ s := rfl
  rw [e, ew, et, ep]
  iintro ⟨#Ha, #Hw, #Ht, #Hk, #Hp⟩
  iframe Hw Ht Hp
  iapply bigSepM_set_insert
    (fun (q : w64 × w64) (_ : Unit) => iprop(∃ i : w64, ackFrag (GF := GF) γ q.1 q.2 i))
  isplitl []
  · iexact Ha
  · iexact Hk

variable [CrashGS GF] in
/-- (antithesis parity B1, option (b)) **Recording a timeout request**: a destination and term with
its acknowledgement of an index past `0` (from the leader's `matchedOk` or an append response's
`isMessage`), into `NGhost.xt`. What `raft.Step` does before a step that may send a `MsgTimeoutNow`
(`send`'s clause (c)). -/
theorem ownStepGhost_xt_record (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState)
    (p : w64 × w64) :
    (∃ i : w64, ⌜uint.Z i ≠ 0⌝ ∗ isAcked (GF := GF) γ p.1 p.2 i) -∗ ownStepGhost (GF := GF) γ md c id s -∗
      ownStepGhost γ md c id { s with gh := { s.gh with xt := insert p s.gh.xt } } := by
  iintro #Ha H
  iunfold ownStepGhost at H
  icases H with ⟨Hg, Hrest⟩
  iunfold ghostRest at Hrest
  icases Hrest with ⟨%Hn, Hm, #Hcl, #Hw, #Hx⟩
  have hp : toPState { s with gh := { s.gh with xt := insert p s.gh.xt } } = toPState s := rfl
  have hm : ghostRestM (GF := GF) γ md c id { s with gh := { s.gh with xt := insert p s.gh.xt } } =
      ghostRestM γ md c id s := by cases md <;> rfl
  iunfold ownStepGhost
  rw [hp]
  iframe Hg
  iunfold ghostRest
  rw [hm, hp]
  isplitr
  · ipureintro; exact Hn
  iframe Hm Hcl Hw
  iapply xtW_insert γ s p
  iframe Ha Hx

variable [CrashGS GF] in
/-- (2026-11-30, #66 tier 2, T2 stage 2) **Recording an append response**: a sender and term with its
entered acknowledgement (`ackFrag`, from the response's `isMessage`), into `NGhost.ak`. What
`raft.Step` does before a leader steps a rejecting response, or one accepting a non-zero index. -/
theorem ownStepGhost_ak_record (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState)
    (p : w64 × w64) :
    (∃ i : w64, ackFrag (GF := GF) γ p.1 p.2 i) -∗ ownStepGhost (GF := GF) γ md c id s -∗
      ownStepGhost γ md c id { s with gh := { s.gh with ak := insert p s.gh.ak } } := by
  iintro #Ha H
  iunfold ownStepGhost at H
  icases H with ⟨Hg, Hrest⟩
  iunfold ghostRest at Hrest
  icases Hrest with ⟨%Hn, Hm, #Hcl, #Hw, #Hx⟩
  have hp : toPState { s with gh := { s.gh with ak := insert p s.gh.ak } } = toPState s := rfl
  have hm : ghostRestM (GF := GF) γ md c id { s with gh := { s.gh with ak := insert p s.gh.ak } } =
      ghostRestM γ md c id s := by cases md <;> rfl
  iunfold ownStepGhost
  rw [hp]
  iframe Hg
  iunfold ghostRest
  rw [hm, hp]
  isplitr
  · ipureintro; exact Hn
  iframe Hm Hcl Hw
  iapply akW_insert γ s p
  iframe Ha Hx

variable [CrashGS GF] in
/-- `bigSepM_set_insert` over a set of ids. -/
private theorem bigSepM_set_insert1 (Φ : w64 → Unit → IProp GF) (X : GMap w64 Unit) (k : w64) :
    Φ k () ∗ ([∗map] q ↦ u ∈ X, Φ q u) ⊢ [∗map] q ↦ u ∈ (insert k X : GMap w64 Unit), Φ q u := by
  by_cases hin : (X !! k).isSome
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hin
    have hid : (insert k X : GMap w64 Unit) = X :=
      GMap.insert_id _ _ () (by cases u; exact hu)
    rw [hid]
    exact sep_elim_right
  · exact (BigSepM.bigSepM_insert (PROP := IProp GF) (Φ := Φ) (m := X)
      (i := k) (x := ()) (Option.not_isSome_iff_eq_none.1 hin)).2

variable [CrashGS GF] in
/-- I-R. (W02 `hBF`) Recording a peer with its evidence in `NGhost.pe`. -/
private theorem peW_insert (γ : RaftNames) (s : NState) (k : w64) :
    □ (⌜γ.reBoot ≠ []⌝ -∗ peerEvidence (GF := GF) γ k) ∗ xfW γ s ⊢
      xfW γ { s with gh := { s.gh with pe := insert k s.gh.pe } } := by
  unfold xfW peW
  have e : ({ s with gh := { s.gh with pe := insert k s.gh.pe } } : NState).gh.pe =
      (insert k s.gh.pe : GMap w64 Unit) := rfl
  have ew : ({ s with gh := { s.gh with pe := insert k s.gh.pe } } : NState).gh.xw = s.gh.xw := rfl
  have et : xtW (GF := GF) γ ({ s with gh := { s.gh with pe := insert k s.gh.pe } } : NState) =
      xtW γ s := rfl
  have ea : akW (GF := GF) γ ({ s with gh := { s.gh with pe := insert k s.gh.pe } } : NState) =
      akW γ s := rfl
  rw [e, ew, et, ea]
  iintro ⟨#He, #Hw, #Ht, #Ha, #Hp⟩
  iframe Hw Ht Ha
  iapply bigSepM_set_insert1
    (fun (q : w64) (_ : Unit) => iprop(□ (⌜γ.reBoot ≠ []⌝ -∗ peerEvidence (GF := GF) γ q)))
  isplitl []
  · iexact He
  · iexact Hp

variable [CrashGS GF] in
/-- I-R. (W02 `hBF`) **Recording a peer's evidence**: a peer with `peerEvidence` (in a bootstrapped
cluster) into `NGhost.pe`. What `raft.Step` does before stepping a reply (from its `replyEntered`), so that
`stepLeader` may set the sender's `active` flag (`PrvalsOk`'s clause). -/
theorem ownStepGhost_pe_record (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState)
    (k : w64) :
    □ (⌜γ.reBoot ≠ []⌝ -∗ peerEvidence (GF := GF) γ k) -∗ ownStepGhost (GF := GF) γ md c id s -∗
      ownStepGhost γ md c id { s with gh := { s.gh with pe := insert k s.gh.pe } } := by
  iintro #He H
  iunfold ownStepGhost at H
  icases H with ⟨Hg, Hrest⟩
  iunfold ghostRest at Hrest
  icases Hrest with ⟨%Hn, Hm, #Hcl, #Hw, #Hx⟩
  have hp : toPState { s with gh := { s.gh with pe := insert k s.gh.pe } } = toPState s := rfl
  have hm : ghostRestM (GF := GF) γ md c id { s with gh := { s.gh with pe := insert k s.gh.pe } } =
      ghostRestM γ md c id s := by cases md <;> rfl
  iunfold ownStepGhost
  rw [hp]
  iframe Hg
  iunfold ghostRest
  rw [hm, hp]
  isplitr
  · ipureintro; exact Hn
  iframe Hm Hcl Hw
  iapply peW_insert γ s k
  iframe He Hx

variable [CrashGS GF] in
variable [CrashGS GF] in
/-- (raft-final, 2026-10-29, U7: the design's §2.2) **Recording a stamped transfer request**: the
node's leader and term, with the leader's witness (`ownStepGhost_lead`), into `NGhost.xw`. What
`raft.Step`'s transfer arm does before `stepFollower` forwards the request (`send`'s clause (c)). Not at a pre-candidate, as
`ownStepGhost_lead`. -/
theorem ownStepGhost_xw_record (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState)
    (Hl : s.lead ≠ W64 0) (Hr : s.role ≠ .preCandidate) :
    ownStepGhost (GF := GF) γ md c id s ⊢
      ownStepGhost γ md c id { s with gh := { s.gh with xw := insert (s.lead, s.term) s.gh.xw } } := by
  iintro H
  icases ownStepGhost_lead γ md c id s Hr $$ H with ⟨#Hld, H⟩
  ihave #Hl2 : isLeader (GF := GF) γ s.lead s.term $$ []
  · iapply Hld; ipureintro; exact Hl
  iunfold ownStepGhost at H
  icases H with ⟨Hg, Hrest⟩
  iunfold ghostRest at Hrest
  icases Hrest with ⟨%Hn, Hm, #Hcl, #Hw, #Hx⟩
  have hp : toPState { s with gh := { s.gh with xw := insert (s.lead, s.term) s.gh.xw } } =
      toPState s := rfl
  have hm : ghostRestM (GF := GF) γ md c id
      { s with gh := { s.gh with xw := insert (s.lead, s.term) s.gh.xw } } =
      ghostRestM γ md c id s := by cases md <;> rfl
  iunfold ownStepGhost
  rw [hp]
  iframe Hg
  iunfold ghostRest
  rw [hm, hp]
  isplitr
  · ipureintro; exact Hn
  iframe Hm Hcl Hw
  iapply xfW_insert γ s (s.lead, s.term)
  iframe Hl2 Hx

variable [CrashGS GF] in
/-- (2026-11-24, #33 S4) **A transfer request recorded as stepped** (`NGhost.xs`): the step's ghost
state reads nothing of it. What `raft.Step`'s transfer arm does before the step. -/
theorem ownStepGhost_set_xs (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState) (b : Bool) :
    ownStepGhost (GF := GF) γ md c id s ⊢
      ownStepGhost γ md c id { s with gh := { s.gh with xs := b } } := by
  iintro H
  iunfold ownStepGhost at H
  icases H with ⟨Hg, Hrest⟩
  iunfold ghostRest at Hrest
  icases Hrest with ⟨%Hn, Hm, #Hcl, #Hw, #Hx⟩
  have hp : toPState { s with gh := { s.gh with xs := b } } = toPState s := rfl
  have hm : ghostRestM (GF := GF) γ md c id { s with gh := { s.gh with xs := b } } =
      ghostRestM γ md c id s := by cases md <;> rfl
  iunfold ownStepGhost
  rw [hp]
  iframe Hg
  iunfold ghostRest
  rw [hm, hp]
  isplitr
  · ipureintro; exact Hn
  have hx : xfW (GF := GF) γ { s with gh := { s.gh with xs := b } } = xfW γ s := rfl
  rw [hx]
  iframe Hm Hcl Hw Hx

variable [CrashGS GF] in
/-- (antithesis parity B1, transfer source) **The forwarded requests' senders set** (`NGhost.xsrc`): the
step's ghost state reads nothing of it. What `raft.Step`'s transfer arm does before the step. -/
theorem ownStepGhost_set_xsrc (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState)
    (Z : GSet w64) :
    ownStepGhost (GF := GF) γ md c id s ⊢
      ownStepGhost γ md c id { s with gh := { s.gh with xsrc := Z } } := by
  iintro H
  iunfold ownStepGhost at H
  icases H with ⟨Hg, Hrest⟩
  iunfold ghostRest at Hrest
  icases Hrest with ⟨%Hn, Hm, #Hcl, #Hw, #Hx⟩
  have hp : toPState { s with gh := { s.gh with xsrc := Z } } = toPState s := rfl
  have hm : ghostRestM (GF := GF) γ md c id { s with gh := { s.gh with xsrc := Z } } =
      ghostRestM γ md c id s := by cases md <;> rfl
  iunfold ownStepGhost
  rw [hp]
  iframe Hg
  iunfold ghostRest
  rw [hm, hp]
  isplitr
  · ipureintro; exact Hn
  have hx : xfW (GF := GF) γ { s with gh := { s.gh with xsrc := Z } } = xfW γ s := rfl
  rw [hx]
  iframe Hm Hcl Hw Hx

variable [CrashGS GF] in
/-- (D22 S-b′4) The mode is `γ`'s (`ownRaftGhost_mode`), read out. -/
theorem ownStepGhost_mode (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState) :
    ownStepGhost (GF := GF) γ md c id s ⊢ ⌜γ.reDyn.isSome = md.isDyn⌝ ∗ ownStepGhost γ md c id s := by
  iintro H
  iunfold ownStepGhost at H
  icases H with ⟨Hg, Hr⟩
  ihave %Hm := ownRaftGhost_mode γ id (toPState s) (md := md.isDyn) $$ Hg
  isplitr
  · ipureintro; exact Hm
  iunfold ownStepGhost
  iframe Hg Hr

variable [CrashGS GF] in
/-- The commit invariant, from the ghost state in either mode (2026-10-14, stage R). -/
theorem ownStepGhost_inv (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState) :
    ownStepGhost (GF := GF) γ md c id s ⊢ raftCommitInv γ := by
  unfold ownStepGhost
  iintro ⟨Hg, -⟩
  iapply ownRaftGhost_inv_md γ id (toPState s) $$ Hg

variable [CrashGS GF] in
/-- `ackIn` at equal arguments (2026-10-16, stage R8a): for an `ackIn` stated at a term and an index
that are only definitionally the ones a lemma wants (`(toPState s).term`, `(absMsg …).index`). -/
theorem ackIn_cast (γ : RaftNames) {t t' i i' : w64} (ht : t = t') (hi : i = i') :
    ackIn (GF := GF) γ t i ⊢ ackIn γ t' i' := by
  subst ht hi; exact .rfl

variable [CrashGS GF] in
/-- (2026-10-19, D21 M3) In the no-snapshot mode a leader's last index is at least `2`
(`ownRaftGhost_leader_last`, the mode only with a bootstrap log, `NsLink`): what
`applyConfChange` needs for a peer it starts tracking (`PrLo`). -/
theorem ownRaftGhost_ns_last (γ : RaftNames) (id : w64) (s : NState) {md : Bool}
    (Hnl : NsLink γ s) :
    ⊢ ownRaftGhost (GF := GF) γ id (toPState s) md -∗
      ⌜s.gh.ns = true → s.role = .leader →
        2 ≤ plogLastIndexZ s.logst.prev (s.logst.sents ++ s.logst.uents)⌝ ∗
      ownRaftGhost γ id (toPState s) md := by
  iintro Hg
  icases ownRaftGhost_leader_last γ id (toPState s) $$ Hg with ⟨%H, Hg⟩
  iframe Hg
  ipureintro
  intro hns hl
  exact H (by rw [toPState_role]; exact (proleRole_leader _).2 hl) (Hnl.boot hns)

variable [CrashGS GF] in
theorem ownStepGhost_ns_last (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState) :
    ⊢ ownStepGhost (GF := GF) γ md c id s -∗
      ⌜s.gh.ns = true → s.role = .leader →
        2 ≤ plogLastIndexZ s.logst.prev (s.logst.sents ++ s.logst.uents)⌝ ∗
      ownStepGhost γ md c id s := by
  unfold ownStepGhost
  iintro ⟨Hg, Hr⟩
  icases ghostRest_nsLink γ md c id s $$ Hr with ⟨%Hnl, Hr⟩
  icases ownRaftGhost_ns_last γ id s Hnl $$ Hg with ⟨%H, Hg⟩
  iframe Hg Hr
  ipureintro; exact H

variable [CrashGS GF] in
/-- (2026-11-30, #66 tier 2, T2 stage 2: F2) A leader's last entry is of its term (`campOwn`), on a
node's state. -/
theorem ownRaftGhost_lastTermN (γ : RaftNames) (id : w64) (s : NState) {md : Bool} :
    ⊢ ownRaftGhost (GF := GF) γ id (toPState s) md -∗
      ⌜s.role = .leader → (plogLast s.logst.prev (s.logst.sents ++ s.logst.uents)).term' = s.term⌝ ∗
      ownRaftGhost γ id (toPState s) md := by
  iintro Hg
  icases ownRaftGhost_leader_lastTerm γ id (toPState s) $$ Hg with ⟨%H, Hg⟩
  iframe Hg
  ipureintro
  intro hl
  exact H (by rw [toPState_role]; exact (proleRole_leader _).2 hl)

variable [CrashGS GF] in
/-- (2026-11-30, #66 tier 2, T2 stage 2: F2) A leader's last entry is of its term (`campOwn`). -/
theorem ownStepGhost_lastTerm (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState) :
    ⊢ ownStepGhost (GF := GF) γ md c id s -∗
      ⌜s.role = .leader → (plogLast s.logst.prev (s.logst.sents ++ s.logst.uents)).term' = s.term⌝ ∗
      ownStepGhost γ md c id s := by
  unfold ownStepGhost
  iintro ⟨Hg, Hr⟩
  icases ownRaftGhost_lastTermN γ id s $$ Hg with ⟨%H, Hg⟩
  iframe Hg Hr
  ipureintro; exact H

variable [CrashGS GF] in
/-- In the dynamic mode, `ownStepGhost` is `ownRaftGhostR`, over the decisions the node witnessed
(2026-10-28, the decision switch). -/
theorem ownStepGhost_dyn (γ : RaftNames) (dec : CCDec) (c0 : CCState) (h0 : CfgOk c0) (g : RGh)
    (c : CfgM) (id : w64) (s : NState) :
    ownStepGhost (GF := GF) γ (.dyn dec c0 h0 g) c id s ⊣⊢
      ⌜γ.dyn = some (DynCfg.ofFold dec c0 h0) ∧ NsLink γ s⌝ ∗
        decLb γ g.decs ∗ ownRaftGhostR γ (effDec dec g.decs) c0 id (rOf s g) ∗
        -- (raft-final, 2026-10-29, U7) with the leader witness and the transfer records' witnesses
        (certLink γ s.gh.sn ∗ leadW γ id (toPState s) ∗ xfW γ s) := by
  simp only [ownStepGhost, ghostRest, ghostRestM, GMode.isDyn, ownRaftGhostR, rOf.proj_p,
    rOf.proj_fp]
  constructor
  · iintro ⟨Hg, %Hnl, ⟨%Hdc, #HM, #Hfr⟩, #Hcl⟩
    obtain ⟨HD, HI⟩ := Hdc
    isplitr
    · ipureintro; exact ⟨HD, Hnl⟩
    iframe Hg Hfr Hcl HM
    ipureintro; exact HI
  · iintro ⟨%Hdc, #HM, ⟨Hg, %HI, #Hfr⟩, #Hcl⟩
    obtain ⟨HD, Hnl⟩ := Hdc
    iframe Hg Hfr Hcl
    isplitr
    · ipureintro; exact Hnl
    iframe HM
    ipureintro; exact ⟨HD, HI⟩

variable [CrashGS GF] in
/-- (2026-10-28, the decision switch) **The node witnesses more of the client's decisions**: a lower
bound of the decision map joins the ghost part's (the two agree, `decLb_compat`; the invariant reads
the decoder through defined folds only, `RInv.mono_dec`). -/
theorem ownStepGhost_absorb (γ : RaftNames) (dec : CCDec) (c0 : CCState) (h0 : CfgOk c0)
    (g : RGh) (c : CfgM) (id : w64) (s : NState) (M : DecMap) :
    decLb (GF := GF) γ M ∗ ownStepGhost γ (.dyn dec c0 h0 g) c id s ⊢
      ownStepGhost γ (.dyn dec c0 h0 { g with decs := g.decs ∪ M }) c id s := by
  simp only [ownStepGhost, ghostRest, ghostRestM, GMode.isDyn]
  iintro ⟨#HM, Hg, %Hnl, ⟨%Hdc, #Hg0, #Hfr⟩, #Hcl⟩
  obtain ⟨HD, HI⟩ := Hdc
  ihave #Hu := decLb_union γ g.decs M $$ [Hg0 HM]
  · iframe Hg0 HM
  iframe Hg Hcl Hu
  rw [show rOf s { g with decs := g.decs ∪ M } = rOf s g from rfl]
  iframe Hfr
  ipureintro
  exact ⟨Hnl, HD, HI.mono_dec (effDec_mono dec (DecCompat.sub_left g.decs M))⟩
variable [CrashGS GF] in
/-- A branch's step updates the mode's ghost state: statically `ownRaftGhost_stepC`,
dynamically `ownRaftGhostR_stepR` (the premises `DynHyp` from `Hdh`, given the invariant). -/
theorem ghost_stepCDM (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (m : MessageM)
    (B : Int) (HB : B < 2 ^ 64)
    (s : NState) (recv : List Msg) (s' : NState) (Hstep : StepCD c id B m s recv s')
    (Hdh : ∀ (dec : CCDec) (c0 : CCState) (h0 : CfgOk c0) (g : RGh), md = .dyn dec c0 h0 g →
      ∀ d' : CCDec, RInv d' c0 (rOf s g) →
        (g.cfg.cfg = c ∨ BootFol s) ∧ DynHyp (effDec dec g.decs) m s s' g) :
    ⊢ notCrashed -∗ ⧖ (B.toNat - γ.reBoot.length) -∗ ([∗list] x ∈ recv, recvMsg (GF := GF) γ x) -∗ rdCred γ (rdCount recv) -∗ msgsTks γ recv -∗ £ 1 -∗
      ownRaftGhost γ id (toPState s) md.isDyn -∗ ghostRestM γ md c id s ={⊤}=∗
      notCrashed ∗ ∃ md', ⌜md.StepOut c id m s s' md'⌝ ∗
        ownRaftGhost γ id (toPState s') md'.isDyn ∗ ghostRestM γ md' c id s' := by
  cases md with
  | static =>
    simp only [ghostRestM, GMode.isDyn]
    iintro Hnc #Hrc Hrecv Hcr Htk Hlc Hg %HC
    imod ownRaftGhost_stepC γ c HC.1 id HC.2 B HB (toPState s) recv (toPState s') Hstep.1 $$ Hnc Hrc
      Hrecv Hcr Htk Hlc Hg
      with ⟨Hnc, Hg⟩
    imodintro
    iframe Hnc
    iexists GMode.static
    iframe Hg
    isplitr
    · ipureintro; exact ⟨rfl, B, recv, Hstep.1⟩
    ipureintro; exact HC
  | dyn dec c0 h0 g =>
    simp only [ghostRestM, GMode.isDyn]
    iintro Hnc #Hrc Hrecv Hcr Htk Hlc Hg ⟨%Hdc, #HM, #Hfr⟩
    obtain ⟨HD, HI⟩ := Hdc
    obtain ⟨hc, Hdh'⟩ := Hdh dec c0 h0 g rfl _ HI
    obtain ⟨cidx', Hcm, HR⟩ := Hstep.2 (AdmS (effDec dec (g.decs)) c0 (fun _ => False)) (effDec dec (g.decs))
      g hc Hdh'
    ihave Hown : ownRaftGhostR γ (effDec dec (g.decs)) c0 id (rOf s g) $$ [Hg]
    · simp only [ownRaftGhostR, rOf.proj_p, rOf.proj_fp]
      iframe Hg Hfr
      ipureintro; exact HI
    imod ownRaftGhostR_stepR γ dec (g.decs) c0 h0 HD (fun _ => False) id B HB (rOf s g) recv _ HR
      $$ Hnc Hrc HM [] Hrecv Hcr Htk Hlc Hown with ⟨Hnc, Hown⟩
    · imodintro
      iintro %fp %h
      exact h.elim
    imodintro
    iframe Hnc
    iexists GMode.dyn dec c0 h0 { g with cidx := cidx' }
    iunfold ownRaftGhostR at Hown
    icases Hown with ⟨Hg, %HI', #Hfr'⟩
    simp only [rOf.proj_p, rOf.proj_fp]
    iframe Hg
    isplitr
    · ipureintro
      refine ⟨_, ?_, rfl, B, recv, by
        exact StepR.mono (fun _ _ h => h.1) HR⟩
      rcases Hcm with h | ⟨h1, h2⟩
      · exact .inr (.inl (by rw [h]))
      · exact .inr (.inr (.inl ⟨h1, by rw [h2]⟩))
    iframe Hfr' HM
    ipureintro; exact ⟨HD, HI'⟩

variable [CrashGS GF] in
/-- `ghost_stepCDM` with (D21 M3) `NsLink` kept: the step keeps the mode (`NGhost.ns`). -/
theorem ghost_stepCD (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (m : MessageM)
    (B : Int) (HB : B < 2 ^ 64)
    (s : NState) (recv : List Msg) (s' : NState) (Hstep : StepCD c id B m s recv s')
    (Hdh : ∀ (dec : CCDec) (c0 : CCState) (h0 : CfgOk c0) (g : RGh), md = .dyn dec c0 h0 g →
      ∀ d' : CCDec, RInv d' c0 (rOf s g) →
        (g.cfg.cfg = c ∨ BootFol s) ∧ DynHyp (effDec dec g.decs) m s s' g)
    (Hng : s'.gh = s.gh ∧ s'.logst.storage = s.logst.storage)
    -- (Q8 stage 1 slice 10) the new outbox's messages, traced (`NsLink`'s `OutTr`)
    (Hot : OutTrStep s s' := by outtr_tac) :

    ⊢ notCrashed -∗ ⧖ (B.toNat - γ.reBoot.length) -∗ ([∗list] x ∈ recv, recvMsg (GF := GF) γ x) -∗ rdCred γ (rdCount recv) -∗ msgsTks γ recv -∗ £ 1 -∗
      ownRaftGhost γ id (toPState s) md.isDyn -∗ ghostRest γ md c id s ={⊤}=∗
      notCrashed ∗ ∃ md', ⌜md.StepOut c id m s s' md'⌝ ∗
        ownRaftGhost γ id (toPState s') md'.isDyn ∗ ghostRest γ md' c id s' := by
  iintro Hnc #Hrc #Hrecv Hcr Htk Hlc Hg Hrest
  iunfold ghostRest at Hrest
  icases Hrest with ⟨%Hnl, Hrest, #Hcl, #Hw, #Hx⟩
  ihave #Hrm := recvMsgs_isMessage γ recv $$ Hrecv
  ihave #Hw' := leadW_stepC γ c id B (toPState s) recv (toPState s') Hstep.1 $$ Hrm Hw
  imod ghost_stepCDM γ md c id m B HB s recv s' Hstep Hdh $$ Hnc Hrc Hrecv Hcr Htk Hlc Hg Hrest
    with ⟨Hnc, %md', %Hout, Hg, Hrest⟩
  imodintro
  iframe Hnc
  iexists md'
  iframe Hg
  isplitr
  · ipureintro; exact Hout
  iunfold ghostRest
  iframe Hrest Hw'
  isplitr
  · ipureintro
    exact Hnl.step Hng.1 Hot
  rw [show certLink (GF := GF) γ s'.gh.sn = certLink γ s.gh.sn by rw [Hng.1],
    show xfW (GF := GF) γ s' = xfW γ s by unfold xfW xtW akW peW; rw [Hng.1]]
  iframe Hcl Hx

variable [CrashGS GF] in
/-- Two code states that the mode's ghost state reads alike (2026-10-14, stage B7 part 2): the
same protocol state, `applied`, pending snapshot and (at a leader) `pendingConfIndex`. -/
theorem rOf_congr {s s' : NState} (g : RGh) (hp : toPState s' = toPState s)
    (ha : s'.logst.applied = s.logst.applied) (hs : s'.logst.snap = s.logst.snap)
    (hpci : pciR s' = pciR s) : rOf s' g = rOf s g := by
  unfold rOf; rw [hp, ha, hs, hpci]; try rfl

variable [CrashGS GF] in
theorem ownStepGhost_congr (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) {s s' : NState}
    (hp : toPState s' = toPState s) (ha : s'.logst.applied = s.logst.applied)
    (hs : s'.logst.snap = s.logst.snap) (hpci : pciR s' = pciR s)
    (hg : s'.gh.ns = s.gh.ns := by rfl) (hxw : s'.gh.xw = s.gh.xw := by rfl)
    (hld : s'.lead = s.lead := by rfl)
    (hst : s'.gh.sn = s.gh.sn := by rfl)
    (htr : s'.gh.tr = s.gh.tr := by rfl)
    (hxt : s'.gh.xt = s.gh.xt := by first | rfl | assumption)
    (hak : s'.gh.ak = s.gh.ak := by first | rfl | assumption)
    (hpe : s'.gh.pe = s.gh.pe := by first | rfl | assumption) :
    ownStepGhost (GF := GF) γ md c id s ⊢ ownStepGhost γ md c id s' := by
  have hn : NsLink γ s' = NsLink γ s := by
    have ho : s'.outbox = s.outbox := by
      have := congrArg PState.outbox hp; simpa only [toPState] using this
    unfold NsLink OutTr; rw [hg, htr, ho]
  have hx : xfW (GF := GF) γ s' = xfW γ s := by unfold xfW xtW akW peW; rw [hxw, hxt, hak, hpe]
  cases md with
  | static =>
    simp only [ownStepGhost, ghostRest, ghostRestM]; rw [hp, hn, hst, hx]
  | dyn dec c0 h0 g =>
    simp only [ownStepGhost, ghostRest, ghostRestM]
    have hr := rOf_congr g hp ha hs hpci
    rw [hp, hr, hn, hst, hx]

variable [CrashGS GF] in
/-- What the mode keeps beyond `ownRaftGhost` survives a change of the code state that keeps
what it reads (2026-10-14, stage B7 part 2): the log, its boundary, the commit index, the term,
the role, `applied`, the pending snapshot and `pciR` -- e.g. a `Ready`'s drain of the outbox
and of the `ReadState`s, or `acceptReady`'s moves of `applying` and of what the storage holds. -/
theorem ghostRest_keep (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) {s s' : NState}
    (hb : (toPState s').base = (toPState s).base) (hl : (toPState s').log = (toPState s).log)
    (hc : (toPState s').commit = (toPState s).commit) (ht : (toPState s').term = (toPState s).term)
    (hr : (toPState s').role = (toPState s).role) (ha : s'.logst.applied = s.logst.applied)
    (hs : s'.logst.snap = s.logst.snap) (hpci : pciR s' = pciR s)
    (hg : s'.gh.ns = s.gh.ns := by rfl) (hxw : s'.gh.xw = s.gh.xw := by rfl)
    (hld : s'.lead = s.lead := by rfl) (hro : s'.role = s.role := by rfl)
    (hst : s'.gh.sn = s.gh.sn := by rfl)
    -- (Q8 stage 1 slice 10) the trace mode kept, the outbox only drained (`NsLink`'s `OutTr`)
    (htr : s'.gh.tr = s.gh.tr := by rfl)
    (hout : ∀ m ∈ s'.outbox, m ∈ s.outbox := by intro _ hm; first | exact hm | simp at hm)
    (hxt : s'.gh.xt = s.gh.xt := by first | rfl | assumption)
    (hak : s'.gh.ak = s.gh.ak := by first | rfl | assumption)
    (hpe : s'.gh.pe = s.gh.pe := by first | rfl | assumption) :
    ghostRest (GF := GF) γ md c id s ⊢ ghostRest γ md c id s' := by
  have hn : NsLink γ s → NsLink γ s' := fun H =>
    ⟨by rw [hg]; exact H.1, by rw [htr]; exact H.2.1, fun m hm => H.2.2 m (hout m hm)⟩
  have hx : xfW (GF := GF) γ s' = xfW γ s := by unfold xfW xtW akW peW; rw [hxw, hxt, hak, hpe]
  have hlw : leadW (GF := GF) γ id (toPState s') = leadW γ id (toPState s) := by
    have hl' : (toPState s').lead = (toPState s).lead := by
      show (if s'.role = .preCandidate then W64 0 else s'.lead) =
        (if s.role = .preCandidate then W64 0 else s.lead)
      rw [hro, hld]
    unfold leadW; rw [hl', ht]
  cases md with
  | static =>
    simp only [ghostRest, ghostRestM]; rw [hst, hx, hlw]
    iintro ⟨%Hnl, %H, #Hcl, #Hw, #Hx⟩
    iframe Hcl Hw Hx
    ipureintro; exact ⟨hn Hnl, H⟩
  | dyn dec c0 h0 g =>
    simp only [ghostRest, ghostRestM]
    rw [hst, hx, hlw]
    iintro ⟨%Hnl, ⟨%H, #HM, #Hfr⟩, #Hcl, #Hw, #Hx⟩
    isplitr
    · ipureintro; exact hn Hnl
    iframe Hcl Hw Hx
    obtain ⟨HD, HI⟩ := H
    iframe HM
    iframe Hfr
    ipureintro
    exact ⟨HD, HI.frame (by simp [rOf]) (by simp [rOf, hb]) (by simp [rOf, hl])
      (by simp [rOf, hc]) (by simp [rOf, ha]) (by simp [rOf, hs]) (by simp [rOf])
      (by simp [rOf]) (.inr ⟨by simp [rOf, hr], by simp [rOf, hpci]⟩)⟩

/-- (D22 S-b′4, 2026-10-20) What the step needs of the mode: statically, once the `ConfState` names
the node (the restore exit: `restore` refuses it otherwise), a non-joint `ConfState` with the ghost
state's voters (the configuration a restore installs is then still `CfgStatic`), its ids within the
tracked bound (D19p), which the message's certificate gives (`snapOkIf_of_cert`); (2026-10-28, stage
U3c) dynamically the message's certificate (`raftSnapCert`), whose dynamic clause, once the
`ConfState` names the node, is A3: the `ConfState` denotes the fold of the snapshot's prefix
(`SnapConfOk`), for any recorded prefix ending at the snapshot's entry id (records agree, so there
is one; the message shows one exists, `isMessage_snap_prefix`). (Until U3c dynamically A3
unconditionally, `GMode.SnapOk`, a premise of `raft.Step`, `GMode.SnapDyn`, which no `RawNode` could
supply: the model's step asked a refused snapshot's admissibility too, `StepCDS`.) -/
def GMode.SnapOkIf (γ : RaftNames) (id : w64) : GMode → SnapshotM → CSLists → IProp GF
  | .static, sv, scfg => iprop(⌜scfg.Has id → GMap.listToSet scfg.voters = γ.reCfg ∧
      scfg.outgoing = [] ∧
      ∀ T, γ.reTracked = some T → (snapCfg sv scfg).voters ∪ (snapCfg sv scfg).learners ⊆ T⌝)
  | .dyn _ _ _ _, sv, scfg => raftSnapCert γ (snapTrip sv scfg)

variable [CrashGS GF] in
instance GMode.SnapOkIf_persistent (γ : RaftNames) (id : w64) (md : GMode) (sv : SnapshotM)
    (scfg : CSLists) : Persistent (md.SnapOkIf (GF := GF) γ id sv scfg) := by
  cases md <;> unfold GMode.SnapOkIf <;> infer_instance

variable [CrashGS GF] in
/-- (D22 S-b′4) The step's need of the mode from the message's certificate (statically: the
static mode is `γ`'s, `ownRaftGhost`'s flag; dynamically the certificate itself). -/
theorem snapOkIf_of_cert (γ : RaftNames) (md : GMode) (id : w64) (ps : PState)
    (sv : SnapshotM) (scfg : CSLists) (Hcl : scfg = sv.Metadata'.ConfState'.lists) :
    ⊢ ownRaftGhost (GF := GF) γ id ps md.isDyn -∗ raftSnapCert γ (snapTrip sv scfg) -∗
      md.SnapOkIf γ id sv scfg ∗ ownRaftGhost γ id ps md.isDyn := by
  cases md with
  | static =>
    iintro Hg #Hc
    ihave %Hm := ownRaftGhost_mode γ id ps (md := GMode.isDyn .static) $$ Hg
    have Hn : γ.reDyn = none := by
      simp only [GMode.isDyn] at Hm
      cases h : γ.reDyn with
      | none => rfl
      | some _ => simp [h] at Hm
    iframe Hg
    unfold raftSnapCert
    icases Hc with ⟨-, %Hs, -⟩
    simp only [GMode.SnapOkIf]
    ipureintro
    intro hhas
    obtain ⟨h1, h2, h3⟩ := Hs Hn id hhas
    refine ⟨h1, h2, fun T hT => ?_⟩
    have := h3 T hT
    simp only [SnapTrip.cfgM, snapTrip] at this
    subst Hcl
    exact this
  | dyn dec c0 h0 g =>
    iintro Hg #Hc
    iframe Hg
    simp only [GMode.SnapOkIf]
    iexact Hc

variable [CrashGS GF] in
/-- A node's committed prefix, with records, is a prefix of the global committed log (persistent;
read off the ghost state's log ghost). -/
theorem ownRaftGhost_cmt (γ : RaftNames) (id : w64) (ps : PState) {md : Bool} :
    ownRaftGhost (GF := GF) γ id ps md ⊢
      ∃ fp, ⌜FullOk ps.base fp⌝ ∗ logRecs γ base0 fp ∗ isCommitted γ (cprefix fp ps) := by
  iintro Hg
  iunfold ownRaftGhost at Hg
  icases Hg with ⟨%γv, %voted, %kl, Hg⟩
  iNamed Hg
  iapply ownLogGhost_cmt γ id ps kl $$ Hlg

variable [CrashGS GF] in
/-- (Q8 stage 1 slice 10) The log's shape (`LogOk`: the commit index within the log), read out of the
ghost state. -/
theorem ownRaftGhost_logOk (γ : RaftNames) (id : w64) (s : PState) {md : Bool} :
    ownRaftGhost (GF := GF) γ id s md ⊢ ⌜LogOk s⌝ := by
  iintro Hg
  iunfold ownRaftGhost at Hg
  icases Hg with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  icases ownLogGhost_recs γ id s kl _ $$ Hlg with ⟨%Hl, -⟩
  ipureintro; exact Hl

variable [CrashGS GF] in
variable [CrashGS GF] in
/-- (2026-11-10, trace-check Q8 stage 1 slice 10) **The receipt-bound law**: in a cluster whose time
receipts' bound past its bootstrap log is at most `traceNumBound` (the traced cluster's; `readyFits`
states `receiptBound GF + Cluster.bootLen ≤ 2 ^ 61` at the node API, `InvNode.lean`), a node's last
index and commit index are below `traceNumBound`: the last index is `0` or has a record
(`ownRaftGhost_lastRec`), whose time receipt is below the receipts' bound (`lastRec_receipt`,
`preceipt_lt`), and the commit index is within the log (`LogOk`). What a traced step's lines need of
the node's numbers (`TraceEv.Ok`, `nodeEvOf_ok`, `sendEvOf_ok`). **Terms are not bounded by
receipts**: a failed election raises a term without an entry; the `RawNode`'s term budget bounds
them (`InvNodeChan.lean`, `termLB`), which a traced `raft.Step` takes as a premise. -/
theorem ownRaftGhost_traceBound (γ : RaftNames) (id : w64) (s : PState) {md : Bool}
    (Hfit : receiptBound GF + γ.reBoot.length ≤ traceNumBound) :
    ⊢ ownRaftGhost (GF := GF) γ id s md ==∗
      ⌜plogLastIndexZ s.base s.log < traceNumBound ∧ uint.Z s.commit < traceNumBound⌝ ∗
      ownRaftGhost γ id s md := by
  iintro Hg
  ihave %Hok := ownRaftGhost_logOk γ id s $$ Hg
  ihave ⟨#Hlr, %HB⟩ := ownRaftGhost_lastRec γ id s $$ Hg
  imod lastRec_receipt γ _ $$ Hlr with #Hrc
  ihave %Hlt := preceipt_lt _ $$ Hrc
  imodintro
  iframe Hg
  ipureintro
  have h0 : (0 : Int) ≤ plogLastIndexZ s.base s.log := by
    unfold plogLastIndexZ; have := uint_Z_nonneg s.base.index'; omega
  have hb : traceNumBound = 2 ^ 61 := rfl
  have hc := Hok.2.2
  constructor <;> omega

variable [CrashGS GF] in
/-- I-R. A boot-window message cannot take the install exit. An index
above the local commit in that window is present at the boot term. -/
theorem ownRaftGhost_bootTerms (γ : RaftNames) (id : w64) (s : NState) (dyn : Bool) :
    ownRaftGhost (GF := GF) γ id (toPState s) dyn ⊢
      ⌜∀ i : w64, uint.Z s.logst.committed < uint.Z i → uint.Z i ≤ γ.reBoot.length →
        plogTermAt s.logst.prev (s.logst.sents ++ s.logst.uents) i =
          plogTermAt base0 γ.reBoot i⌝ ∗ ownRaftGhost γ id (toPState s) dyn := by
  apply persistent_entails_right
  iintro Hg
  iunfold ownRaftGhost at Hg
  icases Hg with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  iunfold ownLogGhost at Hlg
  icases Hlg with ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  icases bootIn_off γ id (toPState s) _ rfl $$ Hboot with %Hboot
  ipureintro
  intro i Hci Hib
  have Hbl : uint.Z (toPState s).base.index' ≤ uint.Z (toPState s).commit := Hlog_ok.2.1
  obtain ⟨t, Ht⟩ := Hboot.1
  have Hfull' := full_term_at (toPState s).base fp (toPState s).log i Hfull.1
    (by show uint.Z s.logst.prev.index' ≤ uint.Z i
        have : uint.Z s.logst.prev.index' ≤ uint.Z s.logst.committed := Hbl
        omega)
  show plogTermAt (toPState s).base (toPState s).log i = _
  rw [← Hfull', ← Ht]
  apply plogTermAt_app_l
  unfold plogLastIndexZ; rw [base0_index]; omega

variable [CrashGS GF] in
variable [CrashGS GF] in
/-- A `MsgSnap` branch's step updates the mode's ghost state (2026-10-14, stage B8): statically
`ownRaftGhost_stepC`, the configuration afterwards still the ghost state's (`GMode.SnapOkIf`);
dynamically `ownRaftGhostR_stepR` at the snapshot's prefix `fp0`, the one the message shows
(`isMessage_snap_prefix`), whose fold the `ConfState` denotes on the install exit (the
certificate, `GMode.SnapOkIf`; 2026-10-28, stage U3c: a refused one is a frame step, `StepCDS`). -/
theorem ghost_stepCDSM (γ : RaftNames) (md : GMode) (c c' : CfgM) (id : w64) (m : MessageM)
    (Hms : m.Type' = MsgSnap) (sv : SnapshotM) (scfg : CSLists) (s : NState) (recv : List Msg) (s' : NState)
    (a : Msg) (Ha : a.ty = .snap ∧ entryID.mk a.logterm a.index = snapId sv)
    (B : Int) (HB : B < 2 ^ 64)
    (Hstep : StepCDS c c' (snapCfg sv scfg) (scfg.Has id) id B (snapId sv) s recv s')
    (Hc' : c' = c ∨ (c' = snapCfg sv scfg ∧ scfg.Has id))
    -- (2026-12-04, route (A)) the configuration tie (`raft.Step`'s premise)
    (Ht : md.Tie c s) :
    ⊢ notCrashed -∗ ⧖ (B.toNat - γ.reBoot.length) -∗ isMessage (GF := GF) γ a -∗ ([∗list] x ∈ recv, recvMsg γ x) -∗ rdCred γ (rdCount recv) -∗ msgsTks γ recv -∗ £ 1 -∗
      md.SnapOkIf γ id sv scfg -∗ ownRaftGhost γ id (toPState s) md.isDyn -∗ ghostRestM γ md c id s ={⊤}=∗
      notCrashed ∗ ∃ md', ⌜md.StepOut c id m s s' md'⌝ ∗
        ownRaftGhost γ id (toPState s') md'.isDyn ∗ ghostRestM γ md' c' id s' := by
  cases md with
  | static =>
    simp only [ghostRestM, GMode.isDyn, GMode.SnapOkIf]
    iintro Hnc #Hrc - Hrecv Hcr Htk Hlc %Hso Hg %HC
    imod ownRaftGhost_stepC γ c HC.1 id HC.2 B HB (toPState s) recv (toPState s') Hstep.1 $$ Hnc Hrc
      Hrecv Hcr Htk Hlc Hg
      with ⟨Hnc, Hg⟩
    imodintro
    iframe Hnc
    iexists GMode.static
    iframe Hg
    isplitr
    · ipureintro; exact ⟨rfl, B, recv, Hstep.1⟩
    ipureintro
    rcases Hc' with rfl | ⟨rfl, Hhas⟩
    · exact HC
    · have Hso := Hso Hhas
      refine ⟨⟨?_, ?_, HC.1.2.2⟩, fun T hT => ⟨Hso.2.2 T hT, (HC.2 T hT).2⟩⟩
      · simp only [snapCfg, csCfgM]; exact Hso.1
      · simp only [snapCfg, csCfgM]; rw [Hso.2.1]; try rfl
  | dyn dec c0 h0 g =>
    simp only [ghostRestM, GMode.isDyn, GMode.SnapOkIf]
    iintro Hnc #Hrc #Hm Hrecv Hcr Htk Hlc #Hso Hg ⟨%Hdc, #HM0, #Hfr⟩
    obtain ⟨HD, HI0⟩ := Hdc
    have hc : g.cfg.cfg = c ∨ BootFol s := Ht
    -- the snapshot's prefix, from the message, and A3 of it on the install exit
    -- (the certificate's dynamic clause); (2026-10-28, stage U3c) none needed otherwise
    icases isMessage_snap_prefix γ a Ha.1 $$ Hm with ⟨%fp0, %Hfp0, #Hr0, #Hc0⟩
    rw [Ha.2] at Hfp0
    icases ownRaftGhost_bootTerms γ id s _ $$ Hg with ⟨%hbt,Hg⟩
    ihave %hmsg := isMessage_snap_bootTerm γ a Ha.1 $$ Hm
    let install := scfg.Has id ∧ uint.Z (toPState s).commit < uint.Z (snapId sv).index' ∧
      ¬ PlogMatches (toPState s).base (toPState s).log (snapId sv)
    have hpast : install → γ.reBoot.length ≤ fp0.length := by
      rintro ⟨_,hcm,hnm⟩
      have hlen : (fp0.length : Int) = uint.Z a.index := by rw [← Ha.2] at Hfp0; exact Hfp0.1
      apply Nat.le_of_not_gt; intro h
      apply hnm
      unfold PlogMatches
      rw [← Ha.2]
      have hci : uint.Z s.logst.committed < uint.Z a.index := by rw [← Ha.2] at hcm; exact hcm
      have hle : uint.Z a.index ≤ γ.reBoot.length := by omega
      exact (hbt _ hci hle).trans (hmsg hle)
    unfold raftSnapCert
    icases Hso with ⟨-, -, #Hsd, -⟩
    -- (2026-10-28, the decision switch) the certificate's decisions join the node's
    ihave #HMs : iprop(∃ Ms : DecMap, decLb γ Ms ∗ ⌜∃ cs, install →
        cfgFold (effDec dec Ms) c0 fp0 = some cs ∧ cs.cfg = snapCfg sv scfg⌝) $$ []
    · by_cases hid : install
      · -- the certificate's fold, over the decisions it recorded (`raftSnapCert`)
        icases Hsd $$ %id %hid.1 %_ %HD %fp0 Hr0 %Hfp0 with ⟨%Mc, #HMc, %Hf⟩
        specialize Hf (hpast hid)
        simp only [DynCfg.ofFold] at Hf
        obtain ⟨cs, h1, h2⟩ := Option.map_eq_some_iff.1 Hf
        iexists Mc
        iframe HMc
        ipureintro; exact ⟨cs, fun _ => ⟨h1, h2⟩⟩
      · iexists ∅
        isplitr; · iapply decLb_empty
        ipureintro; exact ⟨g.cfg, fun h => absurd h hid⟩
    icases HMs with ⟨%Ms, #HMs, %Hsc⟩
    icases decLb_compat γ (g.decs) Ms $$ [HM0 HMs] with %Hcm
    · iframe HM0 HMs
    ihave #HM : decLb γ ((g.decs) ∪ Ms) $$ [HM0 HMs]
    · iapply decLb_union γ (g.decs) Ms; iframe HM0 HMs
    have HI : RInv (effDec dec ((g.decs) ∪ Ms)) c0 (rOf s g) :=
      HI0.mono_dec (effDec_mono dec (DecCompat.sub_left (g.decs) Ms))
    obtain ⟨cs, Hcs0'⟩ := Hsc
    have Hcs0 : install → cfgFold (effDec dec ((g.decs) ∪ Ms)) c0 fp0 = some cs ∧
        cs.cfg = snapCfg sv scfg := fun h =>
      ⟨cfgFold_mono (effDec_mono dec (DecCompat.sub_right Hcm)) (Hcs0' h).1, (Hcs0' h).2⟩
    -- (2026-10-28, stage U3) the prefix and the node's committed prefix: both committed
    icases (entails_wand (persistent_entails_left (ownRaftGhost_cmt γ id (toPState s)))) $$ Hg
      with ⟨Hg, %fp1, %Hf1, #Hfr1, #Hc1⟩
    icases FullOk_unique γ (toPState s).base fp1 g.fp Hf1 HI.full $$ Hfr1 Hfr with %He
    icases isCommitted_agree γ _ _ $$ Hc1 Hc0 with %Hag0
    have Hag : SnapAgree s g fp0 := by
      unfold cprefix at Hag0; rw [He] at Hag0
      unfold SnapAgree
      rw [show (rOf s g).full = g.fp ++ (toPState s).log from rfl, ← toNat_uZ]; exact Hag0
    obtain ⟨g', hg', hgc', hgf', hgp', HR⟩ := Hstep.2 (AdmS (effDec dec ((g.decs) ∪ Ms)) c0
      (fun fp => fp = fp0)) (effDec dec ((g.decs) ∪ Ms)) g fp0 cs
      hc Hfp0 Hag (fun hid hc hn => ⟨(Hcs0 ⟨hid,hc,hn⟩).2, ⟨(Hcs0 ⟨hid,hc,hn⟩).1, rfl⟩⟩)
    ihave Hown : ownRaftGhostR γ (effDec dec ((g.decs) ∪ Ms)) c0 id (rOf s g) $$ [Hg]
    · simp only [ownRaftGhostR, rOf.proj_p, rOf.proj_fp]
      iframe Hg Hfr
      ipureintro; exact HI
    imod ownRaftGhostR_stepR γ dec ((g.decs) ∪ Ms) c0 h0 HD (fun fp => fp = fp0) id B HB (rOf s g)
      recv _ HR $$ Hnc Hrc HM [] Hrecv Hcr Htk Hlc Hown with ⟨Hnc, Hown⟩
    · imodintro
      iintro %fp %h
      subst h
      iexact Hr0
    imodintro
    iframe Hnc
    iexists GMode.dyn dec c0 h0 { g' with decs := (g.decs) ∪ Ms }
    iunfold ownRaftGhostR at Hown
    icases Hown with ⟨Hg, %HI', #Hfr'⟩
    simp only [rOf.proj_p, rOf.proj_fp]
    iframe Hg
    isplitr
    · ipureintro
      refine ⟨{ g' with decs := (g.decs) ∪ Ms }, .inl ⟨Hms, hgc', hgf', ?_, ?_⟩, rfl, B, recv,
        StepR.mono (fun _ _ h => h.1) HR⟩
      · exact DecCompat.sub_left (g.decs) Ms
      · intro hp; show g'.fp = g.fp; rw [hgp' hp]
    iframe Hfr' HM
    rw [show rOf s' { g' with decs := (g.decs) ∪ Ms } = rOf s' g' from rfl]
    ipureintro; exact ⟨HD, HI'⟩

variable [CrashGS GF] in
/-- `ghost_stepCDSM` with (D21 M3) `NsLink` kept. -/
theorem ghost_stepCDS (γ : RaftNames) (md : GMode) (c c' : CfgM) (id : w64) (m : MessageM)
    (Hms : m.Type' = MsgSnap) (sv : SnapshotM) (scfg : CSLists) (s : NState) (recv : List Msg) (s' : NState)
    (a : Msg) (Ha : a.ty = .snap ∧ entryID.mk a.logterm a.index = snapId sv)
    (B : Int) (HB : B < 2 ^ 64)
    (Hstep : StepCDS c c' (snapCfg sv scfg) (scfg.Has id) id B (snapId sv) s recv s')
    (Hc' : c' = c ∨ (c' = snapCfg sv scfg ∧ scfg.Has id))
    -- (2026-12-04, route (A)) the configuration tie (`raft.Step`'s premise)
    (Ht : md.Tie c s)
    (Hng : s'.gh = s.gh ∧ s'.logst.storage = s.logst.storage)
    -- (Q8 stage 1 slice 10) the new outbox's messages, traced (`NsLink`'s `OutTr`)
    (Hot : OutTrStep s s' := by outtr_tac) :
    ⊢ notCrashed -∗ ⧖ (B.toNat - γ.reBoot.length) -∗ isMessage (GF := GF) γ a -∗ ([∗list] x ∈ recv, recvMsg γ x) -∗ rdCred γ (rdCount recv) -∗ msgsTks γ recv -∗ £ 1 -∗
      md.SnapOkIf γ id sv scfg -∗ ownRaftGhost γ id (toPState s) md.isDyn -∗ ghostRest γ md c id s ={⊤}=∗
      notCrashed ∗ ∃ md', ⌜md.StepOut c id m s s' md'⌝ ∗
        ownRaftGhost γ id (toPState s') md'.isDyn ∗ ghostRest γ md' c' id s' := by
  iintro Hnc #Hrc #Hm #Hrecv Hcr Htk Hlc #Hso Hg Hrest
  iunfold ghostRest at Hrest
  icases Hrest with ⟨%Hnl, Hrest, #Hcl, #Hw, #Hx⟩
  ihave #Hrm := recvMsgs_isMessage γ recv $$ Hrecv
  ihave #Hw' := leadW_stepC γ c id B (toPState s) recv (toPState s') Hstep.1 $$ Hrm Hw
  imod ghost_stepCDSM γ md c c' id m Hms sv scfg s recv s' a Ha B HB Hstep Hc' Ht $$ Hnc Hrc Hm Hrecv
    Hcr Htk Hlc Hso Hg Hrest with ⟨Hnc, %md', %Hout, Hg, Hrest⟩
  imodintro
  iframe Hnc
  iexists md'
  iframe Hg
  isplitr
  · ipureintro; exact Hout
  iunfold ghostRest
  iframe Hrest Hw'
  isplitr
  · ipureintro
    exact Hnl.step Hng.1 Hot
  rw [show certLink (GF := GF) γ s'.gh.sn = certLink γ s.gh.sn by rw [Hng.1],
    show xfW (GF := GF) γ s' = xfW γ s by unfold xfW xtW akW peW; rw [Hng.1]]
  iframe Hcl Hx

end ghost

end EtcdGrove
end Perennial
