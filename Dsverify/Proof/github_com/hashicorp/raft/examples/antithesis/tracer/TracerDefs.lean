/-
Lean-first (no Rocq counterpart).

# The tracer's shared state, as the specs see it (#68 H2b, 2026-11-30)

The vocabulary of the specs of `tracer/tracer.go` (`Tracer`'s methods):

* `TracerCtx`: the tracer's sink (`SinkCtx`), the raft server it will be attached to (`γ`, `rc`, `i`: what
  `Attach` publishes of the `*Raft`, `isRaft`), and the two lock invariants' ghost contents: `roleR role`,
  the role last reported (`lastRole`, under `roleMu`), and `flightR f`, the request in flight (`flight`,
  under `replyMu`);
* `isTracer t tc γa` (persistent): a `*Tracer` of `tc`, its `attached` channel a broadcast channel (names
  `γa`) whose close publishes `t.r` with `isRaft` (`attP`);
* `attachTok t tc γa`: what `Attach` needs to publish (the `r` field, the channel's close);
* `roleStep tc role Q`: what reporting `role` asks of its caller under `roleMu`, from the role last
  reported `old`: `Q` if `old = role`, else the sink's step of the role event, giving back `roleR role`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.SinkDefs
public import Dsverify.Proof.github_com.hashicorp.raft.core.Laws
public import Perennial.Golang.Theory.Chan.Idioms.Broadcast
public import Perennial.Golang.Theory.Chan.Idioms.Bag

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftTrace

open Iris Iris.BI HraftCheck HraftCollect
open github_com.hashicorp.raft (RCtx isRaft)
open github_com.hashicorp.raft.gprot (GNames)

/-- **A tracer's context**: its sink, the raft server it reports (ghost names `γ`, context `rc`, id `i`),
and the ghost contents of its two locks (the role last reported; the request in flight). -/
structure TracerCtx [GooseExts] (GF : BundledGFunctors) where
  sc : SinkCtx GF
  γ : GNames
  rc : RCtx GF
  i : github_com.hashicorp.raft.proto.SID
  roleR : GoString → IProp GF
  flightR : Loc → IProp GF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]

/-- **What `Attach` publishes** (the `attached` channel's close): `t.r`, the server's `*Raft`, at raft's
context `tc.rc` with the names `NewRaft` allocated (helper sv: unknown when the tracer is made, before
`NewRaft`; the client's predicates do not depend on them); (helper lcd) with the role observer registered
(`RegisterObserver`'s post, `obsRegW`). -/
def attP (t : Loc) (tc : TracerCtx GF) : IProp GF :=
  iprop(∃ (r : Loc) (nm : github_com.hashicorp.raft.RNames),
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"r"] ↦□ r ∗ ⌜r ≠ null⌝ ∗
    isRaft r tc.γ { tc.rc with names := nm } tc.i ∗ github_com.hashicorp.raft.obsRegW tc.rc)

/-- (helper sv) A commit index's provenance does not depend on raft's internal names. -/
theorem cidxProv_names (γ : GNames) (rc : RCtx GF) (i : github_com.hashicorp.raft.proto.SID)
    (nm : github_com.hashicorp.raft.RNames) (c : Nat) :
    github_com.hashicorp.raft.cidxProv γ { rc with names := nm } i c ⊢ github_com.hashicorp.raft.cidxProv γ rc i c := by
  with_unfolding_all exact .rfl

/-- (helper sv) An observation's role quarter does not depend on raft's internal names. -/
theorem obsRole_names (rc : RCtx GF) (nm : github_com.hashicorp.raft.RNames) (i : github_com.hashicorp.raft.proto.SID) (st0 : w32) (b : Bool)
    (d : GoInterface) :
    github_com.hashicorp.raft.obsRole { rc with names := nm } i st0 b d ⊣⊢ github_com.hashicorp.raft.obsRole rc i st0 b d := by
  constructor <;> with_unfolding_all exact .rfl

/-- (helper lcd) The observer registration does not depend on raft's internal names. -/
theorem obsRegW_names (rc : RCtx GF) (nm : github_com.hashicorp.raft.RNames) :
    github_com.hashicorp.raft.obsRegW { rc with names := nm } ⊢ github_com.hashicorp.raft.obsRegW rc := by
  with_unfolding_all exact .rfl

instance attP_persistent (t : Loc) (tc : TracerCtx GF) : Persistent (attP (GF := GF) t tc) := by
  unfold attP; infer_instance

/-- `roleMu`'s invariant: the role last reported. -/
def roleInv (t : Loc) (tc : TracerCtx GF) : IProp GF :=
  iprop(∃ role : GoString,
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"lastRole"] ↦ role ∗ tc.roleR role)

instance tr_hdrOk_persistent (h : github_com.hashicorp.raft.RPCHeader) (snd : github_com.hashicorp.raft.proto.SID) :
    Persistent (github_com.hashicorp.raft.hdrOk (GF := GF) h snd) := by
  unfold github_com.hashicorp.raft.hdrOk; infer_instance

open github_com.hashicorp.raft (RPC RPCResponse hdrOk cidxProv) in
/-- (helper tx) **What `reportReply(rpc, resp)` may do with raft's answer `resp`** (the caller's step `Q`
after it): an error is not reported; an answer to an AppendEntries, a vote, a pre-vote or a TimeoutNow
(the request read-only forever, the response struct owned, of the request's type) is reported as `rpc.reply`, with
the commit index the tracer reads (`commitIndex`, with its provenance), by the caller's step, which takes
back the response struct. -/
def replyStep (tc : TracerCtx GF) (rpc : RPC) (resp : RPCResponse) (Q : IProp GF) : IProp GF :=
  iprop((⌜resp.Error' ≠ interface.nil⌝ ∗ Q) ∨
    (⌜resp.Error' = interface.nil⌝ ∗
     ((∃ (p q : Loc) (rq : github_com.hashicorp.raft.AppendEntriesRequest)
          (rp : github_com.hashicorp.raft.AppendEntriesResponse) (snd : github_com.hashicorp.raft.proto.SID)
          (k0 : Nat) (ents : List github_com.hashicorp.raft.proto.Entry),
        ⌜rpc.Command' = interface.mkOk (go.GoType.PointerType github_com.hashicorp.raft.AppendEntriesRequest.ty) #p ∧
          resp.Response' = interface.mkOk (go.GoType.PointerType github_com.hashicorp.raft.AppendEntriesResponse.ty) #q⌝ ∗
        p ↦□ rq ∗ hdrOk rq.RPCHeader' snd ∗ logPtrsAt rq.Entries' k0 ents ∗ q ↦ rp ∗
        (q ↦ rp -∗ ∀ c : w64, cidxProv tc.γ tc.rc tc.i (uint.nat c) -∗ ∀ r : Nat,
          emitStep tc.sc (evReplyV go!"append" (nameV snd) (aeReqV rq ents) (aeRespV rp) c) r
            (fun r' => iprop(tc.sc.R r' ∗ Q)))) ∨
      (∃ (p q : Loc) (rq : github_com.hashicorp.raft.RequestVoteRequest)
          (rp : github_com.hashicorp.raft.RequestVoteResponse) (c0 : github_com.hashicorp.raft.proto.SID),
        ⌜rpc.Command' = interface.mkOk (go.GoType.PointerType github_com.hashicorp.raft.RequestVoteRequest.ty) #p ∧
          resp.Response' = interface.mkOk (go.GoType.PointerType github_com.hashicorp.raft.RequestVoteResponse.ty) #q⌝ ∗
        p ↦□ rq ∗ hdrOk rq.RPCHeader' c0 ∗ q ↦ rp ∗
        (q ↦ rp -∗ ∀ c : w64, cidxProv tc.γ tc.rc tc.i (uint.nat c) -∗ ∀ r : Nat,
          emitStep tc.sc (evReplyV go!"vote" (nameV c0) (rvReqV rq) (voteRespV rp.Term' rp.Granted') c) r
            (fun r' => iprop(tc.sc.R r' ∗ Q)))) ∨
      (∃ (p q : Loc) (rq : github_com.hashicorp.raft.RequestPreVoteRequest)
          (rp : github_com.hashicorp.raft.RequestPreVoteResponse) (c0 : github_com.hashicorp.raft.proto.SID),
        ⌜rpc.Command' = interface.mkOk (go.GoType.PointerType github_com.hashicorp.raft.RequestPreVoteRequest.ty) #p ∧
          resp.Response' = interface.mkOk (go.GoType.PointerType github_com.hashicorp.raft.RequestPreVoteResponse.ty) #q⌝ ∗
        p ↦□ rq ∗ hdrOk rq.RPCHeader' c0 ∗ q ↦ rp ∗
        (q ↦ rp -∗ ∀ c : w64, cidxProv tc.γ tc.rc tc.i (uint.nat c) -∗ ∀ r : Nat,
          emitStep tc.sc (evReplyV go!"prevote" (nameV c0) (pvReqV rq) (voteRespV rp.Term' rp.Granted') c) r
            (fun r' => iprop(tc.sc.R r' ∗ Q)))) ∨
      (∃ (p q : Loc) (rq : github_com.hashicorp.raft.TimeoutNowRequest) (c0 : github_com.hashicorp.raft.proto.SID),
        ⌜rpc.Command' = interface.mkOk (go.GoType.PointerType github_com.hashicorp.raft.TimeoutNowRequest.ty) #p ∧
          resp.Response' = interface.mkOk (go.GoType.PointerType github_com.hashicorp.raft.TimeoutNowResponse.ty) #q⌝ ∗
        p ↦□ rq ∗ hdrOk rq.RPCHeader' c0 ∗
        (∀ r : Nat,
          emitStep tc.sc (evReplyTNV (nameV c0)) r (fun r' => iprop(tc.sc.R r' ∗ Q)))))))

open github_com.hashicorp.raft (RPC RPCResponse) in
/-- (helper tx) **The request in flight `f`** (`replyMu`'s, with the deployment's ghost `flightR`): none, or
an `*inFlight` (fields never written) whose `in` channel raft answers on (`Pin`; (helper fl, C1) a single-producer
channel whose consumer's token, at nothing received, the cell keeps) and whose `out` channel is the transport's
(`Pout`, its producer's token at nothing sent), with the step from raft's answer to the wire's (`replyStep`, which leaves
`flightR null`: the flight is over once its reply is reported). -/
def flightCell (tc : TracerCtx GF) (f : Loc) : IProp GF :=
  iprop((⌜f = null⌝ ∗ tc.flightR null) ∨
    ∃ (rpc : RPC) (inC outC : GoChan) (γi γo : SpscNames) (Pin Pout : RPCResponse → IProp GF),
      ⌜f ≠ null⌝ ∗ f ↦□ github_com.hashicorp.raft.examples.antithesis.tracer.inFlight.mk rpc inC outC ∗
      isSpsc (V := RPCResponse) γi inC (fun _ v => Pin v) (fun _ => iprop(False)) ∗ spscConsumer (V := RPCResponse) γi [] ∗
      github_com.hashicorp.raft.respCh γo outC Pout ∗
      (∀ resp, Pin resp -∗ |={⊤}=> replyStep tc rpc resp iprop(Pout resp ∗ tc.flightR null)))

/-- `replyMu`'s invariant: the request in flight. -/
def replyInv (t : Loc) (tc : TracerCtx GF) : IProp GF :=
  iprop(∃ f : Loc,
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"flight"] ↦ f ∗ flightCell tc f)

/-- **A `*Tracer` of `tc`** (persistent): its sink, its `attached` broadcast channel (names `γa`), its two
locks. -/
def isTracer (t : Loc) (tc : TracerCtx GF) (γa : ChanNames) : IProp GF :=
  iprop(∃ (s : Loc) (ch : GoChan) (rm fm : Loc),
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"sink"] ↦□ s ∗
    isTraceSink s tc.sc ∗
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"attached"] ↦□ ch ∗
    ownBroadcastChan ch γa (attP t tc) .Unknown ∗
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"roleMu"] ↦□ rm ∗
    sync.isMutex rm (roleInv t tc) ∗
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"replyMu"] ↦□ fm ∗
    sync.isMutex fm (replyInv t tc))

instance isTracer_persistent (t : Loc) (tc : TracerCtx GF) (γa : ChanNames) :
    Persistent (isTracer (GF := GF) t tc γa) := by
  unfold isTracer; infer_instance

/-- **What `Attach` needs to publish**: the `r` field (nil), the channel's close. -/
def attachTok (t : Loc) (tc : TracerCtx GF) (γa : ChanNames) : IProp GF :=
  iprop(∃ ch : GoChan,
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"attached"] ↦□ ch ∗
    ownBroadcastChan ch γa (attP t tc) .Pending ∗
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"r"] ↦ (null : Loc))

/-- **Reporting `role`** (its caller's part, under `roleMu`, the role last reported `old`): `Q` if it is
`role`; else the sink's step of the role event, which gives back the role reported, `role`. -/
def roleStep (tc : TracerCtx GF) (role : GoString) (Q : IProp GF) : IProp GF :=
  iprop(∀ old : GoString, tc.roleR old -∗
    ((⌜old = role⌝ -∗ |={⊤}=> tc.roleR old ∗ Q) ∧
     (⌜old ≠ role⌝ -∗ ∀ r, emitStep tc.sc (evRoleV role) r (fun r' => iprop(tc.sc.R r' ∗ tc.roleR role ∗ Q)))))

/-- (helper ty) `roleStep`'s body at the role last reported `old` (its `roleR old` already taken). -/
def roleStep1 (tc : TracerCtx GF) (old role : GoString) (Q : IProp GF) : IProp GF :=
  iprop((⌜old = role⌝ -∗ |={⊤}=> tc.roleR old ∗ Q) ∧
     (⌜old ≠ role⌝ -∗ ∀ r, emitStep tc.sc (evRoleV role) r (fun r' => iprop(tc.sc.R r' ∗ tc.roleR role ∗ Q))))

open github_com.hashicorp.raft (stateN) in
/-- (helper ty) **A role report off raft's main goroutine** (`syncRole`'s step, under `roleMu`, from the
role last reported `old`): raft's role `st` is peeked at the read (`Raft.State()`'s third form, hook R6's
mirror `rc.hk.elect.role`, at `⊤ ∖ stateN`, on any goroutine), with `roleR old` in hand, and then reported
as `roleStep` does. (helper rp) The peek is also lent the `state` cell's half of raft's role ghost
(`rc.dur.role`) at `st`: a caller holding a write window's quarter (`roleW`) learns the role read is the
window's. (helper lcd) It is given raft (`isRaft`, its `state` cell) and the observer's registration
(`obsRegW`), which `Attach` publishes before any sync. -/
def syncStep (tc : TracerCtx GF) (Q : IProp GF) : IProp GF :=
  iprop(∀ old : GoString, tc.roleR old -∗
    (∃ (r : Loc) (nm : github_com.hashicorp.raft.RNames), isRaft r tc.γ { tc.rc with names := nm } tc.i) -∗
    github_com.hashicorp.raft.obsRegW tc.rc -∗ ∀ st : w32,
    tc.rc.hk.elect.role tc.i st ∗ ghostVar tc.rc.dur.role (1 : Qp).half.half st ={⊤ \ ↑stateN}=∗
    tc.rc.hk.elect.role tc.i st ∗ ghostVar tc.rc.dur.role (1 : Qp).half.half st ∗
    roleStep1 tc old (roleNameV (uint.nat st)) Q)

/-- (helper rp) **`Attach` has run** (persistent): the `attached` channel is closed (its broadcast `.Done`),
so `raftOrNil()` returns the `*Raft` (`raftOrNil`'s spec at `dn = true`); `await` gives it. -/
def attDone (t : Loc) (tc : TracerCtx GF) (γa : ChanNames) : IProp GF :=
  iprop(∃ ch : GoChan,
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"attached"] ↦□ ch ∗
    ownBroadcastChan ch γa (attP t tc) .Done)

instance attDone_persistent (t : Loc) (tc : TracerCtx GF) (γa : ChanNames) :
    Persistent (attDone (GF := GF) t tc γa) := by
  unfold attDone; infer_instance

/-- (helper rp) **What `syncRole()` asks of its caller**: once `Attach` has run (`dn = true`, the caller holds
`attDone`), the report step `syncStep tc Q`; otherwise `Q` (no `*Raft` yet: nothing read nor reported) as
well. -/
def syncArg (tc : TracerCtx GF) (dn : Bool) (Q : IProp GF) : IProp GF :=
  match dn with
  | true => syncStep tc Q
  | false => iprop(Q ∧ syncStep tc Q)

theorem syncArg_false (tc : TracerCtx GF) (Q : IProp GF) :
    iprop(Q ∧ syncStep tc Q) ⊢ syncArg tc false Q := .rfl

theorem syncArg_true (tc : TracerCtx GF) (Q : IProp GF) : syncStep tc Q ⊢ syncArg tc true Q := .rfl

/-- (helper rp) **What `beforeWrite(pre)` asks of its caller**: unless `pre` (`NewRaft`'s own writes), `Attach`
has run and the sync is made (`syncStep tc Q`); with `pre`, maybe not (`Q` as well). -/
def syncArgPre (tc : TracerCtx GF) (pre : Bool) (Q : IProp GF) : IProp GF :=
  match pre with
  | false => syncStep tc Q
  | true => iprop(Q ∧ syncStep tc Q)

/-- (helper rp) The `attDone` premise at `dn = false`: nothing. -/
theorem attDone_false (t : Loc) (tc : TracerCtx GF) (γa : ChanNames) :
    ⊢ (⌜false = true⌝ -∗ attDone (GF := GF) t tc γa) := by
  iintro %h; cases h

end defs

end HraftTrace
end EtcdGrove
end Perennial
