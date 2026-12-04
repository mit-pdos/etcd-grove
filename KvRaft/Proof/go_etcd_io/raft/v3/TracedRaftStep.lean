-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/TracedRaftStep.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Lean-first (no Rocq counterpart). **`raft.Step` on the capability: the statement** (2026-11-10, trace-check
Q8 stage 1 slice 13, `notes/decisions.md`, "Q8 stage 1 (slice 13)"). Not proved: a definition, the target
of piece 2 of the plan.

`raft.Step.spec` is one spec for both modes: the caller's resources `R` through the gates of the path
(`stepGates`) and the closing wand (`stepClose`), which since slice 13 learns the code's end state on the
types a traced node steps (`StepEnd`). An untraced caller supplies them from the struct's nil logger
(`stepBundle_none`, `TracedUntracedRaftStep.lean`). A traced caller supplies them from the capability
(`trCapB`) in the idle phase at the state the step starts in, and gets the capability back in the idle
phase at the state `Step` returns: that is **`stepBundle_traced.statement`** below, the traced
counterpart of `stepBundle_none`; with `raft.Step.spec` it gives `raft.Step`'s traced triple (the
capability in, `SimIdle C s`, and out, `SimIdle C s'`), as `raft.Step.untraced` follows from
`stepBundle_none`.

What only the node API can supply is premised: the received message's token (`recvTokOf`: its
specification message in flight, for a traced type), its numbers (`MsgTrOk`, from `isRaftMsg`), the
terms' bound (`termLB`'s, as a pure bound), the receipts' fit (`readyFits`', for
`ownRaftGhost_traceBound`); and the traced node's configuration (`TracedConfigOk`: pre-vote and
check-quorum off) and message types (`TrStepTy`).

**Slice 13's finding** (the broadcast paths not derivable while the gates' resources were not indexed
by the outbox) **is resolved by slice 14's indexing**; a traced caller's families are `trFam`
(`TracedFamilies.lean`). Proved path by path (`stepBundle_traced.on`, slice 15,
`TracedRaftStepPaths.lean`; the local paths that log lines, slice 18a, `TracedRaftStepLocal.lean`).
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.TracedRecvGate
public import KvRaft.Proof.go_etcd_io.raft.v3.LemmasStepGates
public import KvRaft.Proof.go_etcd_io.raft.v3.TracedRecvTok

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 TraceSim

section shape
variable [GooseExts]

/-- **What a traced receive's line reads of the physical message beyond its specification message**
(premise of `stepBundle_traced.on` since slice 19b, slice 18b's finding; the node API's: raft never sends otherwise, `handleHeartbeat` and
`bcastHeartbeat`): a heartbeat carries no entries (the line logs the entry count, the specification's
heartbeat has none) and a heartbeat response does not reject (the specification's is a success); and a
vote request, an append request or a heartbeat is not from its destination (its response's send line,
skipped by the specification, is of a message to another node: `lineEffect_skipResp`; `isRaftMsg`'s
`SentMsgShape` states it; slice 19b added the append request and the heartbeat). (2026-11-11, slice 30c,
plan Q28 (c), the coordinator's) And a traced message's term is not `0`: raft handles a term-`0` message
as of the node's term, the specification drops it as stale; raft never sends one (`SentMsgShape`'s
term clause, `isRaftMsg_trRecv`). -/
def TrRecvShape (m : MessageM) (ents : List EntryM) : Prop :=
  (m.Type' = MsgHeartbeat → ents = []) ∧ (m.Type' = MsgHeartbeatResp → m.Reject' = false) ∧
    (m.Type' = MsgVote ∨ m.Type' = MsgApp ∨ m.Type' = MsgHeartbeat → m.From' ≠ m.To') ∧
    (∀ ty, mtypeOf m.Type' = some ty → ty.traced = true → m.Term' ≠ W64 0)

end shape

section voteEnd
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- (Implementation step 2) A vote request's answer (`VoteEnd`): a `MsgVoteResp` queued. -/
theorem outTyStep_voteEnd {id : w64} {s1 s' : NState} {m : MessageM} (hvt : m.Type' = MsgVote)
    (h : VoteEnd id s1 m s') : OutTyStep s1 s' := by
  have hv : ∀ rej, TrOutMsg (vrespMsgOf id s1 m rej) := fun rej =>
    .inl (by unfold vrespMsgOf; rw [if_pos hvt]; rfl)
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact OutTyStep.of_app _ rfl rfl rfl rfl (fun _ x hx => by rw [List.mem_singleton.1 hx]; exact hv _)
  · exact OutTyStep.sendMsgs (fun _ x hx => by rw [List.mem_singleton.1 hx]; exact hv _)

end voteEnd

section stepNodeOk
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- (2026-11-11, slice 30c) **What the traced paths read of the node's state beyond
`stepBundle_traced.on`'s premises**, all the node API's, read off `ownRaftPhysC` before the call: the
leader's `Match` values within its log (`PrvalsOk`, `ownRaftPhysC_prvals_ok`; a no-op commit's
`advanceCommitIndex_noop` needs every `Match` within the log), the `Progress` values' domain the
tracker's (`ownTrackerC_prvals_dom`), and an append response's sender tracked (`RawNode.Step`'s third
guard, `ErrStepPeerNotFound`: a response from a node without a `Progress` is not stepped). What a
leader's accepted `MsgAppResp` needs (the path `LeadAcc`, slice 29c). -/
def StepNodeOk (s : NState) (m : MessageM) : Prop :=
  PrvalsOk s ∧ domSet s.prvals = domSet s.progress ∧ (m.Type' = MsgAppResp → m.From' ∈ domSet s.progress)

end stepNodeOk

section traced
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

-- (2026-11-11, slice 26n) `recvTokOf` moved to `TracedRecvTok.lean` (imported by `InvRawnode.lean`).

/-- (2026-11-10, slice 15) **The node's last event after `Step`**: the one before (`Λ`, no line logged) or
one of the step's lines. Until slice 15 the statement gave back `Λ` itself, which a path logging a line
cannot (the capability's `simBoot` records the line as the node's last event). -/
def stepLastEv (Λ : Option TraceEv → Prop) : Option TraceEv → Prop := fun o => Λ o ∨ o.isSome = true

/-- **`raft.Step`'s resources from the capability, on the paths `Path`** (the statement; see the
header): at a traced node (`s.gh.tr = some γd`) idle at `s`, on a message `m` whose path at `s` is
one of `Path`'s, the capability, the received message's token and the node's premises give, after an
update, resources `R` with `Step`'s gates for the message and the closing wand whose result is the
capability idle at the end state `s'` the wand is given. (2026-11-10, slice 15) Parameterized by the
paths so that the proofs come path by path (`stepBundle_traced.statement` is `Path := True`), and
three premises found needed (`notes/decisions.md`, "Q8 stage 1 (slice 15)"): a local message's term
is zero (a local message at a higher term steps the node down with no receive line before, a
`BecomeFollower` line the specification cannot take); `MsgHup` not at a leader (`hup`'s
`BecomeCandidate` gate, `hupGates`' `"Hgbc"`, is asked whatever the role, and a leader has no
`Timeout` step); the log never compacted (`TrNoSnap`, which `candidateGates`'/`leaderGates`'
`"#Hnosnap"` ask unguarded, from the Draft's P2); a traced message addressed to the node (the receive
line's event is the node's, `SendEvOf … m.dst`, and the specification delivers it to its
destination). And the node's last event after the step is `stepLastEv Λ`, not `Λ`. (2026-11-10, slice
18a, `notes/decisions.md`, "Q8 stage 1 (slice 18a)") No learners (`c.learners = ∅`) and the tracker's
peers within the configuration: a heartbeat's and an append's send line needs its destination a voter.
The log terms' bound the append and vote-request lines need (`blt`) is not a premise: raft's ghost state,
which the gates hand the caller's families, gives it (`ownRaftGhost_terms_le`). (2026-11-11, slice 22a,
Q19 (a), the coordinator's) The capability with any `booted` flag `bt` in, and with some flag out:
`node.run` may step a message before the node's first `Ready` line, and every path's first line takes
any flag (a receive line, `trCap_fire_recv`; `BecomeCandidate` and the leader's sends,
`trCap_fire_any`, not bootstrap-named; a skipped `BecomeFollower` only after a receive line).
(2026-11-12, implementation step 2, design revision 3's N1 and revision 2's A2) The end resource also
says that the flag only goes up (`bt = true → bt' = true`: a path that logs a line closes at `true`, one
that logs none at `bt`) and that the step stays in the traced scope and queues only `TrOutMsg`s
(`OutTyStep`, `StepGhostMode.lean`). -/
abbrev stepBundle_traced.on (Path : NState → MessageM → Prop) : Prop :=
  ∀ (γ : RaftNames) (md : GMode) (c : CfgM) (r : Loc) (id : w64) (s : NState) (m : MessageM)
    (ents : List EntryM) (sn : Option SnapshotM) (ctx : List w8) (rs : List Loc) (γd : GName)
    (Λ : Option TraceEv → Prop) (bt : Bool),
  Path s m →
  s.gh.tr = some γd →
  -- a traced node's configuration (`TracedConfigOk`) and message types
  s.prevote = false → s.cq = false → TrStepTy m.Type' → NStateWf s →
  -- (slice 15) a local message (`tickElection`'s, `tickHeartbeat`'s, `Propose`'s) at term zero, and
  -- `MsgHup` stepped by a node that is not leading (`tickElection` is a non-leader's tick)
  (m.Type' = MsgHup ∨ m.Type' = MsgBeat ∨ m.Type' = MsgProp → m.Term' = W64 0) →
  (m.Type' = MsgHup → s.role ≠ .leader) →
  -- (slice 15) a traced message is the node's (rafthttp delivers a message to its `To`)
  (∀ ty, mtypeOf m.Type' = some ty → ty.traced = true → m.To' = id) →
  -- the numbers the lines read (`TraceEv.Ok`): the terms (`termLB`'s bound at the node API), the
  -- message's (`isRaftMsg`'s `MsgTrOk`), the receipts' fit (`readyFits`)
  uint.Z s.term + 1 < traceNumBound → uint.Z m.Term' < traceNumBound →
  (∀ ty, mtypeOf m.Type' = some ty → MsgTrOk γ (absMsg ty m ents ctx)) →
  receiptBound GF + γ.reBoot.length ≤ traceNumBound →
  -- (slice 18a) no learners at a traced node (the Draft's P3: a traced cluster's voters only), and the
  -- tracker's peers the configuration's (`ownRaftPhysC`'s, read off before the call): a heartbeat's
  -- or an append's destination is then a voter, as its send line needs
  c.learners = ∅ → domSet s.progress ⊆ c.voters ∪ c.learners →
  -- (slice 19b) no pre-candidate (`ownRaftPhysC_precand` with `s.prevote = false`, read off before the
  -- call), and what a receive line reads of the physical message that its specification message does
  -- not record (`TrRecvShape`: the node API's, from `isRaftMsg`'s `SentMsgShape`)
  s.role ≠ .preCandidate → TrRecvShape m ents →
  -- (slice 19b) a heartbeat or an append request is received in a cluster started from a bootstrap
  -- log (the Draft's traced cluster, `StartNode` with its peers): the receiver's commit index is then
  -- past `0` (`ownStepGhost_bootCommit`), which the specification's heartbeat handling needs
  -- (`AppendEntriesAlreadyDone` at `index = 1`)
  (m.Type' = MsgHeartbeat ∨ m.Type' = MsgApp → γ.reBoot ≠ []) →
  -- (slice 15) the log never compacted (P2): `TrNoSnap`, persistent; (slice 19b) with the received
  -- message's token, its raft facts (`isMessageC`, persistent, the node API's from `isRaftMsg`): the
  -- commit certificates of a raised commit index
  -- (slice 22a, Q19) the capability with any `booted` flag `bt`: `node.run` may step a message before
  -- the node's first `Ready` line
  (trCapB s.gh.tr γ r id c bt (fun C => SimIdle C s) Λ ∗
      (recvTokOf γd m ents ctx ∗
        □ (∀ ty : MsgType, ⌜mtypeOf m.Type' = some ty ∧ ty.traced = true⌝ -∗
          isMessageC γ (absMsg ty m ents ctx))) ∗
      TrNoSnap s.gh.tr s.logst : IProp GF) ⊢
    |={⊤}=> ∃ R : StepG GF, R.G ∗ stepGates c r id s m ents sn ctx rs (ghostIn γ md c id s R) ∗
      stepClose γ md c id m ents ctx s R
        (fun s' => iprop(⌜OutTyStep s s'⌝ ∗ ∃ bt' : Bool, ⌜bt = true → bt' = true⌝ ∗
          trCapB s.gh.tr γ r id c bt' (fun C => SimIdle C s') (stepLastEv Λ)))

/-- **`stepBundle_traced.on` with a path that reads the cluster's names and the batch** (`PropLead`'s:
a batch of normal entries, a cluster with a bootstrap log). The premises and the conclusion are
`stepBundle_traced.on`'s verbatim (as `stepBundle_traced.onC`'s). (2026-11-12, implementation step 2)
Moved here from `TracedRaftStepPropBundle.lean`, for `stepBundle_traced_localNoLine`'s batch. -/
abbrev stepBundle_traced.onG (Path : RaftNames → List EntryM → NState → MessageM → Prop) : Prop :=
  ∀ (γ : RaftNames) (md : GMode) (c : CfgM) (r : Loc) (id : w64) (s : NState) (m : MessageM)
    (ents : List EntryM) (sn : Option SnapshotM) (ctx : List w8) (rs : List Loc) (γd : GName)
    (Λ : Option TraceEv → Prop) (bt : Bool),
  Path γ ents s m →
  s.gh.tr = some γd →
  s.prevote = false → s.cq = false → TrStepTy m.Type' → NStateWf s →
  (m.Type' = MsgHup ∨ m.Type' = MsgBeat ∨ m.Type' = MsgProp → m.Term' = W64 0) →
  (m.Type' = MsgHup → s.role ≠ .leader) →
  (∀ ty, mtypeOf m.Type' = some ty → ty.traced = true → m.To' = id) →
  uint.Z s.term + 1 < traceNumBound → uint.Z m.Term' < traceNumBound →
  (∀ ty, mtypeOf m.Type' = some ty → MsgTrOk γ (absMsg ty m ents ctx)) →
  receiptBound GF + γ.reBoot.length ≤ traceNumBound →
  c.learners = ∅ → domSet s.progress ⊆ c.voters ∪ c.learners →
  s.role ≠ .preCandidate → TrRecvShape m ents →
  (m.Type' = MsgHeartbeat ∨ m.Type' = MsgApp → γ.reBoot ≠ []) →
  (trCapB s.gh.tr γ r id c bt (fun C => SimIdle C s) Λ ∗
      (recvTokOf γd m ents ctx ∗
        □ (∀ ty : MsgType, ⌜mtypeOf m.Type' = some ty ∧ ty.traced = true⌝ -∗
          isMessageC γ (absMsg ty m ents ctx))) ∗
      TrNoSnap s.gh.tr s.logst : IProp GF) ⊢
    |={⊤}=> ∃ R : StepG GF, R.G ∗ stepGates c r id s m ents sn ctx rs (ghostIn γ md c id s R) ∗
      stepClose γ md c id m ents ctx s R
        (fun s' => iprop(⌜OutTyStep s s'⌝ ∗ ∃ bt' : Bool, ⌜bt = true → bt' = true⌝ ∗
          trCapB s.gh.tr γ r id c bt' (fun C => SimIdle C s') (stepLastEv Λ)))

/-- (2026-12-04, raft boot-pending route (A)) **`stepBundle_traced.on` with the configuration tie**
(`GMode.Tie`, `raft.Step.spec`'s premise, until then `ownStepGhost`'s), on paths that read the names,
the batch and the configuration: the premises of `stepBundle_traced.on`, the tie after the path. The
paths whose ghost steps read the tie (a candidate's win, `ghost_stepWin_reg`; a leader's commit,
`ghost_stepAppCommit`) are over it, and the node API's bundles (`stepBundle_traced.on_of_statement`). -/
abbrev stepBundle_traced.onMT (Path : RaftNames → List EntryM → CfgM → NState → MessageM → Prop) : Prop :=
  ∀ (γ : RaftNames) (md : GMode) (c : CfgM) (r : Loc) (id : w64) (s : NState) (m : MessageM)
    (ents : List EntryM) (sn : Option SnapshotM) (ctx : List w8) (rs : List Loc) (γd : GName)
    (Λ : Option TraceEv → Prop) (bt : Bool),
  Path γ ents c s m →
  md.Tie c s →
  s.gh.tr = some γd →
  s.prevote = false → s.cq = false → TrStepTy m.Type' → NStateWf s →
  (m.Type' = MsgHup ∨ m.Type' = MsgBeat ∨ m.Type' = MsgProp → m.Term' = W64 0) →
  (m.Type' = MsgHup → s.role ≠ .leader) →
  (∀ ty, mtypeOf m.Type' = some ty → ty.traced = true → m.To' = id) →
  uint.Z s.term + 1 < traceNumBound → uint.Z m.Term' < traceNumBound →
  (∀ ty, mtypeOf m.Type' = some ty → MsgTrOk γ (absMsg ty m ents ctx)) →
  receiptBound GF + γ.reBoot.length ≤ traceNumBound →
  c.learners = ∅ → domSet s.progress ⊆ c.voters ∪ c.learners →
  s.role ≠ .preCandidate → TrRecvShape m ents →
  (m.Type' = MsgHeartbeat ∨ m.Type' = MsgApp → γ.reBoot ≠ []) →
  (trCapB s.gh.tr γ r id c bt (fun C => SimIdle C s) Λ ∗
      (recvTokOf γd m ents ctx ∗
        □ (∀ ty : MsgType, ⌜mtypeOf m.Type' = some ty ∧ ty.traced = true⌝ -∗
          isMessageC γ (absMsg ty m ents ctx))) ∗
      TrNoSnap s.gh.tr s.logst : IProp GF) ⊢
    |={⊤}=> ∃ R : StepG GF, R.G ∗ stepGates c r id s m ents sn ctx rs (ghostIn γ md c id s R) ∗
      stepClose γ md c id m ents ctx s R
        (fun s' => iprop(⌜OutTyStep s s'⌝ ∗ ∃ bt' : Bool, ⌜bt = true → bt' = true⌝ ∗
          trCapB s.gh.tr γ r id c bt' (fun C => SimIdle C s') (stepLastEv Λ)))

/-- `stepBundle_traced.onMT` on a path of the state and the message. -/
abbrev stepBundle_traced.onT (Path : NState → MessageM → Prop) : Prop :=
  stepBundle_traced.onMT (GF := GF) (hG := hG) (fun _ _ _ => Path)

/-- `stepBundle_traced.onMT` on a path of the names, the batch, the state and the message. -/
abbrev stepBundle_traced.onGT (Path : RaftNames → List EntryM → NState → MessageM → Prop) : Prop :=
  stepBundle_traced.onMT (GF := GF) (hG := hG) (fun γ ents _ => Path γ ents)

/-- `stepBundle_traced.onMT` on a path of the configuration, the state and the message. -/
abbrev stepBundle_traced.onCT (Path : CfgM → NState → MessageM → Prop) : Prop :=
  stepBundle_traced.onMT (GF := GF) (hG := hG) (fun _ _ => Path)

/-- A path that reads neither the names nor the batch. -/
theorem stepBundle_traced.on_of_onG {Path : NState → MessageM → Prop}
    (h : stepBundle_traced.onG (GF := GF) (hG := hG) (fun _ _ => Path)) :
    stepBundle_traced.on (GF := GF) (hG := hG) Path := h

/-- **The closing wand's capability with any `booted` flag** (slice 22a, Q19): a close giving the
capability back booted gives it back with some flag. (2026-11-12, implementation step 2, design N1, A2)
With the step's `OutTyStep`, and the flag monotone: the pre's flag `bt` implies the post's, which is
`true`. -/
theorem stepClose_anyB (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (m : MessageM)
    (ents : List EntryM) (ctx : List w8) (s : NState) (R : StepG GF) (tr : Option GName) (γ' : RaftNames)
    (r : Loc) (c' : CfgM) (Φ : NState → List w64 → ServerC → List Etcdraft.Msg → Prop)
    (Λ : Option TraceEv → Prop) (bt : Bool) :
    stepClose γ md c id m ents ctx s R
        (fun s' => iprop(⌜OutTyStep s s'⌝ ∗ trCapB tr γ' r id c' true (Φ s') Λ)) ⊢
      stepClose γ md c id m ents ctx s R
        (fun s' => iprop(⌜OutTyStep s s'⌝ ∗ ∃ bt' : Bool, ⌜bt = true → bt' = true⌝ ∗
          trCapB tr γ' r id c' bt' (Φ s') Λ)) := by
  iintro H
  iunfold stepClose at H
  iunfold stepClose
  iintro %s' %B %recv %h1 %h2 %h3 Hout
  imod H $$ %s' %B %recv %h1 %h2 %h3 Hout with ⟨Hgh, ⟨%Hty, Hc⟩, %Ho⟩
  imodintro
  iframe Hgh
  isplitl [Hc]
  · isplitr; · ipureintro; exact Hty
    iexists true
    isplitr; · ipureintro; exact fun _ => rfl
    iexact Hc
  ipureintro; exact Ho


/-- (Implementation step 2) **`stepClose_anyB` with the step's `OutTyStep` read off its end state**
(`StepEnd`): a path whose close gives the capability back booted and whose end state `StepEnd`
determines (the receive paths). -/
theorem stepClose_anyB_end {γ : RaftNames} {md : GMode} {c : CfgM} {id : w64} {m : MessageM}
    {ents : List EntryM} {ctx : List w8} {s : NState} {R : StepG GF} {tr : Option GName} {γ' : RaftNames}
    {r : Loc} {c' : CfgM} {Φ : NState → List w64 → ServerC → List Etcdraft.Msg → Prop}
    {Λ : Option TraceEv → Prop} {bt : Bool}
    (hty : ∀ s', StepEnd c id m ents ctx s s' → OutTyStep s s') :
    stepClose γ md c id m ents ctx s R (fun s' => trCapB tr γ' r id c' true (Φ s') Λ) ⊢
      stepClose γ md c id m ents ctx s R
        (fun s' => iprop(⌜OutTyStep s s'⌝ ∗ ∃ bt' : Bool, ⌜bt = true → bt' = true⌝ ∗
          trCapB tr γ' r id c' bt' (Φ s') Λ)) := by
  iintro H
  iunfold stepClose at H
  iunfold stepClose
  iintro %s' %B %recv %h1 %h2 %h3 Hout
  imod H $$ %s' %B %recv %h1 %h2 %h3 Hout with ⟨Hgh, Hc, %Ho⟩
  imodintro
  iframe Hgh
  isplitl [Hc]
  · isplitr; · ipureintro; exact hty s' h2
    iexists true
    isplitr; · ipureintro; exact fun _ => rfl
    iexact Hc
  ipureintro; exact Ho

/-- (2026-11-12, implementation step 2) **The closing wand at a weaker end resource.** -/
theorem stepClose_wand (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (m : MessageM)
    (ents : List EntryM) (ctx : List w8) (s : NState) (R : StepG GF) (G1 G2 : NState → IProp GF)
    (h : ∀ s', G1 s' ⊢ G2 s') :
    stepClose γ md c id m ents ctx s R G1 ⊢ stepClose γ md c id m ents ctx s R G2 := by
  iintro H
  iunfold stepClose at H
  iunfold stepClose
  iintro %s' %B %recv %h1 %h2 %h3 Hout
  imod H $$ %s' %B %recv %h1 %h2 %h3 Hout with ⟨Hgh, Hc, %Ho⟩
  imodintro
  iframe Hgh
  isplitl [Hc]
  · iapply (h s') $$ Hc
  ipureintro; exact Ho

/-- (Implementation step 2) **A bundle's resources at a weaker end resource**: what a caller stepping
at a state `s2` other than its own `s` (a tick's `abortLeaderTransfer`) uses to restate the end resource
at `s`. -/
theorem stepBundle_close_conv {P : IProp GF} {γ : RaftNames} {md : GMode} {c : CfgM} {r : Loc} {id : w64}
    {s : NState} {m : MessageM} {ents : List EntryM} {sn : Option SnapshotM} {ctx : List w8}
    {rs : List Loc} {G1 G2 : NState → IProp GF} (h : ∀ s', G1 s' ⊢ G2 s')
    (hb : P ⊢ |={⊤}=> ∃ R : StepG GF, R.G ∗ stepGates c r id s m ents sn ctx rs (ghostIn γ md c id s R) ∗
      stepClose γ md c id m ents ctx s R G1) :
    P ⊢ |={⊤}=> ∃ R : StepG GF, R.G ∗ stepGates c r id s m ents sn ctx rs (ghostIn γ md c id s R) ∗
      stepClose γ md c id m ents ctx s R G2 := by
  iintro HP
  imod hb $$ HP with ⟨%R, HG, Hg, Hc⟩
  imodintro
  iexists R
  iframe HG Hg
  iapply stepClose_wand γ md c id m ents ctx s R G1 G2 h $$ Hc

/-- (Implementation step 2) The end resource's `OutTyStep` from a step at `s2`, one in scope from `s`. -/
theorem outTyStep_gout_trans {s s2 : NState} (hg : s2.gh.tr = s.gh.tr) (h12 : OutTyStep s s2)
    (X : NState → IProp GF) (s' : NState) :
    iprop(⌜OutTyStep s2 s'⌝ ∗ X s') ⊢ iprop(⌜OutTyStep s s'⌝ ∗ X s') := by
  iintro ⟨%h, H⟩
  iframe H
  ipureintro; exact OutTyStep.trans hg h12 h

/-- **`raft.Step`'s resources from the capability, on every path** (2026-11-11, slice 30c: the assembly,
`stepBundle_traced`, `TracedRaftStepBundle.lean`; until then `stepBundle_traced.on (fun _ _ => True)`).
`stepBundle_traced.on`'s premises (the per-path form), with:
- no `Path`;
- (slice 30c, slice 28n's design) the storage acknowledgements too (`AckTy`: `Advance`'s), an append
  acknowledgement at most at the node's term (`raft.Step.spec`'s premise);
- `MsgUnreachable` (`ReportUnreachable`'s; slice 27n's path premised it, `UnreachPath`) and
  `MsgStorageApplyResp` among the local types at term `0`;
- no `MsgHup → s.role ≠ .leader`: `hup` at a leader does nothing (slice 26n, `stepBundle_hup_R` at any
  role);
- no `m.Type' = MsgHeartbeat ∨ m.Type' = MsgApp → γ.reBoot ≠ []`: the capability's `id ∈ C` and
  `C.length ≤ γ.reBoot.length` (amendment A6, Q24) give it (`trCapB_reBoot`);
- (slice 24a's) a proposal's batch non-empty, of normal entries (`Propose`'s single normal entry; an
  empty batch or a configuration change is not traced: `PropLead`); its bootstrap log from the
  capability as above;
- (slice 29c's) `StepNodeOk`;
- (plan Q28 (c)) the term of a traced message not `0`, now a clause of `TrRecvShape`;
- (2026-11-12, implementation step 2) `.on`'s end resource: `OutTyStep` and the monotone flag. -/
abbrev stepBundle_traced.statement : Prop :=
  ∀ (γ : RaftNames) (md : GMode) (c : CfgM) (r : Loc) (id : w64) (s : NState) (m : MessageM)
    (ents : List EntryM) (sn : Option SnapshotM) (ctx : List w8) (rs : List Loc) (γd : GName)
    (Λ : Option TraceEv → Prop) (bt : Bool),
  -- (2026-12-04, raft boot-pending route (A)) the configuration tie (`stepBundle_traced.onMT`'s)
  md.Tie c s →
  s.gh.tr = some γd →
  s.prevote = false → s.cq = false → (TrStepTy m.Type' ∨ AckTy m.Type') → NStateWf s →
  (m.Type' = MsgHup ∨ m.Type' = MsgBeat ∨ m.Type' = MsgProp ∨ m.Type' = MsgUnreachable ∨
    m.Type' = MsgStorageApplyResp → m.Term' = W64 0) →
  (m.Type' = MsgStorageAppendResp → uint.Z m.Term' ≤ uint.Z s.term) →
  (∀ ty, mtypeOf m.Type' = some ty → ty.traced = true → m.To' = id) →
  uint.Z s.term + 1 < traceNumBound → uint.Z m.Term' < traceNumBound →
  (∀ ty, mtypeOf m.Type' = some ty → MsgTrOk γ (absMsg ty m ents ctx)) →
  receiptBound GF + γ.reBoot.length ≤ traceNumBound →
  c.learners = ∅ → domSet s.progress ⊆ c.voters ∪ c.learners →
  s.role ≠ .preCandidate → TrRecvShape m ents →
  (m.Type' = MsgProp → ents ≠ [] ∧ ∀ e ∈ ents, e.Type' = EntryNormal) →
  StepNodeOk s m →
  (trCapB s.gh.tr γ r id c bt (fun C => SimIdle C s) Λ ∗
      (recvTokOf γd m ents ctx ∗
        □ (∀ ty : MsgType, ⌜mtypeOf m.Type' = some ty ∧ ty.traced = true⌝ -∗
          isMessageC γ (absMsg ty m ents ctx))) ∗
      TrNoSnap s.gh.tr s.logst : IProp GF) ⊢
    |={⊤}=> ∃ R : StepG GF, R.G ∗ stepGates c r id s m ents sn ctx rs (ghostIn γ md c id s R) ∗
      stepClose γ md c id m ents ctx s R
        (fun s' => iprop(⌜OutTyStep s s'⌝ ∗ ∃ bt' : Bool, ⌜bt = true → bt' = true⌝ ∗
          trCapB s.gh.tr γ r id c bt' (fun C => SimIdle C s') (stepLastEv Λ)))

end traced

end EtcdGrove
end Perennial
