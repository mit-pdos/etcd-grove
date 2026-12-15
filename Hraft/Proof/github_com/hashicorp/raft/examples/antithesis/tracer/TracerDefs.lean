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

public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.SinkDefs
public import Hraft.Proof.github_com.hashicorp.raft.core.Laws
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
  /-- (helper rxd) **The null cell's token** (exclusive): the idle cell (`nullCell`) always holds it; the deliverer
  takes it at its set (the store of the request in flight, under `replyMu`) and gives it to the delivery law's set
  step (`rxSet`), which makes raft's annotations of the request; the reply's obligation gives it back. So a
  flusher at the idle cell, lent it, knows no request is with raft. (helper fd) Indexed by the request in flight's
  response channel: the idle cell holds `cellR none`, the set step makes `cellR (some γc)` (`γc` the channel it
  annotates the request with), the cell in flight holds it and lends it to a flusher (`flushArg`), and the flight's
  end gives `cellR none` back. -/
  cellR : Option SpscNames → IProp GF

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
    (d : GoInterface) (T : Nat) :
    github_com.hashicorp.raft.obsRole { rc with names := nm } i st0 b d T ⊣⊢ github_com.hashicorp.raft.obsRole rc i st0 b d T := by
  constructor <;> with_unfolding_all exact .rfl

/-- (helper lcd) The observer registration does not depend on raft's internal names. -/
theorem obsRegW_names (rc : RCtx GF) (nm : github_com.hashicorp.raft.RNames) :
    github_com.hashicorp.raft.obsRegW { rc with names := nm } ⊢ github_com.hashicorp.raft.obsRegW rc := by
  with_unfolding_all exact .rfl

instance attP_persistent (t : Loc) (tc : TracerCtx GF) : Persistent (attP (GF := GF) t tc) := by
  unfold attP; infer_instance

/-- (helper rp) **`Attach` has run** (persistent): the `attached` channel is closed (its broadcast `.Done`),
so `raftOrNil()` returns the `*Raft` (`raftOrNil`'s spec at `dn = true`); `await` gives it. -/
def attDone (t : Loc) (tc : TracerCtx GF) (γa : ChanNames) : IProp GF :=
  iprop(∃ ch : GoChan,
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"attached"] ↦□ ch ∗
    ownBroadcastChan ch γa (attP t tc) .Done)

instance attDone_persistent (t : Loc) (tc : TracerCtx GF) (γa : ChanNames) :
    Persistent (attDone (GF := GF) t tc γa) := by
  unfold attDone; infer_instance

/-- (#68 H2b, helper hh: FC2) **`Attach` has run**, of some names of the `attached` channel (`replyStep`'s, which
cannot name `isTracer`'s: the flight cell is part of `isTracer`); `isTracer_att` gives `isTracer` at those names. -/
def attS (t : Loc) (tc : TracerCtx GF) : IProp GF := iprop(∃ γa : ChanNames, attDone t tc γa)

instance attS_persistent (t : Loc) (tc : TracerCtx GF) : Persistent (attS (GF := GF) t tc) := by
  unfold attS; infer_instance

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
back the response struct. (#68 H2b, helper hh: FC2) The commit index is read before the request's kind is known, under
the caller's lower bound `k` (`0`, or raft's `cidxLb` with `Attach` run: an append's success answer carries raft's
commit bound, §12.2 F-11), which the read's value is at least. (#68 H2b, helper hy: §12.8.b, race S2 (b2)) A
TimeoutNow's answer is reported as two events, its receive `rpc.recv` and then its reply. -/
def replyStep (t : Loc) (tc : TracerCtx GF) (rpc : RPC) (resp : RPCResponse) (Q : IProp GF) : IProp GF :=
  iprop((⌜resp.Error' ≠ interface.nil⌝ ∗ Q) ∨
    (⌜resp.Error' = interface.nil⌝ ∗ ∃ k : Nat,
     (⌜k = 0⌝ ∨ attS t tc ∗ github_com.hashicorp.raft.cidxLb tc.rc k) ∗
     ∀ c : w64, cidxProv tc.γ tc.rc tc.i (uint.nat c) -∗ ⌜k ≤ uint.nat c⌝ -∗
     ((∃ (p q : Loc) (rq : github_com.hashicorp.raft.AppendEntriesRequest)
          (rp : github_com.hashicorp.raft.AppendEntriesResponse) (snd : github_com.hashicorp.raft.proto.SID)
          (k0 : Nat) (ents : List github_com.hashicorp.raft.proto.Entry),
        ⌜rpc.Command' = interface.mkOk (go.GoType.PointerType github_com.hashicorp.raft.AppendEntriesRequest.ty) #p ∧
          resp.Response' = interface.mkOk (go.GoType.PointerType github_com.hashicorp.raft.AppendEntriesResponse.ty) #q⌝ ∗
        p ↦□ rq ∗ hdrOk rq.RPCHeader' snd ∗ logPtrsAt rq.Entries' k0 ents ∗ q ↦ rp ∗
        (q ↦ rp -∗ ∀ r : Nat,
          emitStep tc.sc (evReplyV go!"append" (nameV snd) (aeReqV rq ents) (aeRespV rp) c) r
            (fun r' => iprop(tc.sc.R r' ∗ Q)))) ∨
      (∃ (p q : Loc) (rq : github_com.hashicorp.raft.RequestVoteRequest)
          (rp : github_com.hashicorp.raft.RequestVoteResponse) (c0 : github_com.hashicorp.raft.proto.SID),
        ⌜rpc.Command' = interface.mkOk (go.GoType.PointerType github_com.hashicorp.raft.RequestVoteRequest.ty) #p ∧
          resp.Response' = interface.mkOk (go.GoType.PointerType github_com.hashicorp.raft.RequestVoteResponse.ty) #q⌝ ∗
        p ↦□ rq ∗ hdrOk rq.RPCHeader' c0 ∗ q ↦ rp ∗
        (q ↦ rp -∗ ∀ r : Nat,
          emitStep tc.sc (evReplyV go!"vote" (nameV c0) (rvReqV rq) (voteRespV rp.Term' rp.Granted') c) r
            (fun r' => iprop(tc.sc.R r' ∗ Q)))) ∨
      (∃ (p q : Loc) (rq : github_com.hashicorp.raft.RequestPreVoteRequest)
          (rp : github_com.hashicorp.raft.RequestPreVoteResponse) (c0 : github_com.hashicorp.raft.proto.SID),
        ⌜rpc.Command' = interface.mkOk (go.GoType.PointerType github_com.hashicorp.raft.RequestPreVoteRequest.ty) #p ∧
          resp.Response' = interface.mkOk (go.GoType.PointerType github_com.hashicorp.raft.RequestPreVoteResponse.ty) #q⌝ ∗
        p ↦□ rq ∗ hdrOk rq.RPCHeader' c0 ∗ q ↦ rp ∗
        (q ↦ rp -∗ ∀ r : Nat,
          emitStep tc.sc (evReplyV go!"prevote" (nameV c0) (pvReqV rq) (voteRespV rp.Term' rp.Granted') c) r
            (fun r' => iprop(tc.sc.R r' ∗ Q)))) ∨
      (∃ (p q : Loc) (rq : github_com.hashicorp.raft.TimeoutNowRequest) (c0 : github_com.hashicorp.raft.proto.SID),
        ⌜rpc.Command' = interface.mkOk (go.GoType.PointerType github_com.hashicorp.raft.TimeoutNowRequest.ty) #p ∧
          resp.Response' = interface.mkOk (go.GoType.PointerType github_com.hashicorp.raft.TimeoutNowResponse.ty) #q⌝ ∗
        p ↦□ rq ∗ hdrOk rq.RPCHeader' c0 ∗
        (∀ r : Nat,
          emitStep tc.sc (evRecvV go!"timeoutnow" (nameV c0) {}) r (fun r' => iprop(tc.sc.R r' ∗
            ∀ r2 : Nat, emitStep tc.sc (evReplyTNV (nameV c0)) r2 (fun r'' => iprop(tc.sc.R r'' ∗ Q)))))))))

open github_com.hashicorp.raft (RPCResponse) in
/-- (helper fe) **A used response channel**: its consumer's token at one answer received. The flight's end hands it
to the client (the cell's step, the obligations' ends), which keeps it, so that a later set step lent the
consumer's token of its new channel at nothing received (`rxSet`) knows that channel is fresh (`chanUsed_fresh`). -/
def chanUsed (γi : SpscNames) : IProp GF :=
  iprop(∃ v : RPCResponse, spscConsumer (V := RPCResponse) γi [v])

open github_com.hashicorp.raft (RPCResponse) in
/-- (helper fe) A used channel is not the fresh one. -/
theorem chanUsed_fresh (γi : SpscNames) :
    ⊢ chanUsed (GF := GF) γi -∗ spscConsumer (V := RPCResponse) γi [] -∗ iprop(False) := by
  unfold chanUsed spscConsumer
  iintro ⟨%v, H1⟩ H2
  ihave %h := dghostVar_agree _ _ _ _ _ $$ H1 H2
  simp at h

/-- (helper rxb) **The idle cell** (no request in flight): its half of the taken flag `b` (the other half is the
delivering goroutine's, `dlTok`), and the idle token `flightR null` unless the deliverer has taken it (`b`). -/
def nullCell (tc : TracerCtx GF) (γd : GName) : IProp GF :=
  iprop(∃ b : Bool, ghostVar γd (1 : Qp).half b ∗ (⌜b = true⌝ ∨ tc.flightR null) ∗ tc.cellR none)

open github_com.hashicorp.raft (RPC RPCResponse) in
/-- (helper tx) **The request in flight `f`** (`replyMu`'s, with the deployment's ghost `flightR`): none, or
an `*inFlight` (fields never written) whose `in` channel raft answers on (`Pin`; (helper fl, C1) a single-producer
channel whose consumer's token, at nothing received, the cell keeps; (helper rxa) buffered, capacity `> 0`) and whose `out` channel is the transport's
(`Pout`, its producer's token at nothing sent), with the step from raft's answer to the wire's (`replyStep`, which leaves
`flightR null`: the flight is over once its reply is reported). (helper rxb) The taken flag `γd`: at no request
in flight, `nullCell`; in flight, its half at `false` (the deliverer is waiting for the reply). -/
def flightCell (t : Loc) (tc : TracerCtx GF) (γd : GName) (f : Loc) : IProp GF :=
  iprop((⌜f = null⌝ ∗ nullCell tc γd) ∨
    ∃ (rpc : RPC) (inC outC : GoChan) (γi γo : SpscNames) (Pin Pout : RPCResponse → IProp GF),
      ⌜f ≠ null⌝ ∗ ⌜0 < sint.Z γi.chanName.chanCap⌝ ∗ ghostVar γd (1 : Qp).half false ∗
      f ↦□ github_com.hashicorp.raft.examples.antithesis.tracer.inFlight.mk rpc inC outC ∗
      isSpsc (V := RPCResponse) γi inC (fun _ v => Pin v) (fun _ => iprop(False)) ∗ spscConsumer (V := RPCResponse) γi [] ∗
      github_com.hashicorp.raft.respCh γo outC Pout ∗ tc.cellR (some γi) ∗
      (∀ resp, Pin resp -∗ tc.cellR (some γi) -∗ spscConsumer (V := RPCResponse) γi [resp] -∗ |={⊤}=>
        replyStep t tc rpc resp iprop(Pout resp ∗ tc.flightR null ∗ tc.cellR none)))

/-- `replyMu`'s invariant: the request in flight. -/
def replyInv (t : Loc) (tc : TracerCtx GF) (γd : GName) : IProp GF :=
  iprop(∃ f : Loc,
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"flight"] ↦ f ∗ flightCell t tc γd f)

/-- **A `*Tracer` of `tc`** (persistent): its sink, its `attached` broadcast channel (names `γa`), its two
locks. -/
def isTracer (t : Loc) (tc : TracerCtx GF) (γa : ChanNames) : IProp GF :=
  iprop(∃ (s : Loc) (ch : GoChan) (rm fm : Loc),
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"sink"] ↦□ s ∗
    isTraceSink s tc.sc ∗
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"attached"] ↦□ ch ∗
    ownBroadcastChan ch γa (attP t tc) .Unknown ∗
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"roleMu"] ↦□ rm ∗
    (∃ γm, sync.isMutex γm rm (roleInv t tc)) ∗
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"replyMu"] ↦□ fm ∗
    ∃ γd : GName, (∃ γm, sync.isMutex γm fm (replyInv t tc γd)))

instance isTracer_persistent (t : Loc) (tc : TracerCtx GF) (γa : ChanNames) :
    Persistent (isTracer (GF := GF) t tc γa) := by
  unfold isTracer; infer_instance

/-- (#68 H2b, helper hh: FC2) A closed broadcast channel is one at an unknown state. -/
theorem ownBroadcastChan_done_unknown (ch : GoChan) (γ : ChanNames) (Q : IProp GF) :
    ownBroadcastChan (GF := GF) ch γ Q .Done ⊢ ownBroadcastChan ch γ Q .Unknown := by
  rw [ownBroadcastChan_unseal]
  unfold ownBroadcastChanDef
  iintro ⟨%γch, #H, -⟩
  iexists γch
  iframe H

/-- (#68 H2b, helper hh: FC2) **`isTracer` at the names `Attach`'s fact is of** (the flight cell's `attS`). -/
theorem isTracer_att (t : Loc) (tc : TracerCtx GF) (γa γa' : ChanNames) :
    isTracer (GF := GF) t tc γa ∗ attDone t tc γa' ⊢ isTracer t tc γa' := by
  iintro ⟨#Ht, #Hd⟩
  iunfold isTracer at Ht
  icases Ht with ⟨%s, %ch, %rm, %fm, #H1, #H2, #H3, -, #H5, #H6, #H7, %γd, #H8⟩
  iunfold attDone at Hd
  icases Hd with ⟨%ch', #Hch', #Hb⟩
  icombine H3 Hch' gives %he
  subst he
  iunfold isTracer
  iexists s, ch, rm, fm
  iframe H1 H2 H3 H5 H6 H7
  isplitr
  · iapply ownBroadcastChan_done_unknown $$ Hb
  iexists γd
  iexact H8

/-- (helper rxb) **The delivering goroutine's token** (`deliver`'s, exclusive): `replyMu` with its taken flag `γd`,
the flag's other half at `b`; at `b` (no request in flight, the idle cell taken), the idle token `flightR null`. -/
def dlTok (t : Loc) (tc : TracerCtx GF) (b : Bool) : IProp GF :=
  iprop(∃ (fm : Loc) (γd : GName),
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"replyMu"] ↦□ fm ∗
    (∃ γm, sync.isMutex γm fm (replyInv t tc γd)) ∗ ghostVar γd (1 : Qp).half b ∗ (⌜b = false⌝ ∨ tc.flightR null))

theorem dlTok_true (t : Loc) (tc : TracerCtx GF) :
    dlTok t tc true ⊢ ∃ (fm : Loc) (γd : GName),
      t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"replyMu"] ↦□ fm ∗
      (∃ γm, sync.isMutex γm fm (replyInv t tc γd)) ∗ ghostVar γd (1 : Qp).half true ∗ tc.flightR null := by
  iintro Hd
  iunfold dlTok at Hd
  icases Hd with ⟨%fm, %γd, #H1, #H2, Hg, (%h | Hi)⟩
  · cases h
  · iexists fm, γd
    iframe H1 H2 Hg Hi

/-- (helper rxb) The deliverer's set: its half at `true` (the idle cell taken) refutes a request in flight; both
halves become `false`. -/
theorem flightCell_set (t : Loc) (tc : TracerCtx GF) (γd : GName) (f : Loc) :
    flightCell t tc γd f ∗ ghostVar γd (1 : Qp).half true ⊢
      |={⊤}=> ghostVar γd (1 : Qp).half false ∗ ghostVar γd (1 : Qp).half false ∗ tc.cellR none := by
  iintro ⟨Hc, Hg⟩
  iunfold flightCell at Hc
  icases Hc with (⟨-, Hn⟩ | ⟨%rpc, %inC, %outC, %γi, %γo, %Pin, %Pout, -, -, Hg', -⟩)
  · iunfold nullCell at Hn
    icases Hn with ⟨%b, Hg', -, Hcr⟩
    imod ghostVar_update_halves false γd true b $$ Hg Hg' with ⟨Hg, Hg'⟩
    imodintro
    iframe Hg Hg' Hcr
  · ihave %h := ghostVar_agree γd true _ false _ $$ Hg Hg'
    cases h

/-- (helper rxb) A flush at the idle cell: the deliverer (its half at `false`) takes the idle token. -/
theorem nullCell_flush (tc : TracerCtx GF) (γd : GName) (dl : Bool) :
    nullCell tc γd ∗ (⌜dl = false⌝ ∨ ghostVar γd (1 : Qp).half false) ⊢
      |={⊤}=> nullCell tc γd ∗ (⌜dl = false⌝ ∨ ghostVar γd (1 : Qp).half true ∗ tc.flightR null) := by
  iintro ⟨Hn, (%h | Hg)⟩
  · imodintro
    iframe Hn
    ileft; ipureintro; exact h
  · iunfold nullCell at Hn
    icases Hn with ⟨%b, Hg', Hi, Hcr⟩
    ihave %h := ghostVar_agree γd b _ false _ $$ Hg' Hg
    subst h
    icases Hi with (%h | Hi)
    · cases h
    imod ghostVar_update_halves true γd false false $$ Hg' Hg with ⟨Hg', Hg⟩
    imodintro
    isplitl [Hg' Hcr]
    · iunfold nullCell
      iexists true
      iframe Hg' Hcr
      ileft; ipureintro; rfl
    iright
    iframe Hg Hi

/-- (helper rxb) A reported reply leaves the idle cell. -/
theorem nullCell_of (tc : TracerCtx GF) (γd : GName) :
    ghostVar γd (1 : Qp).half false ∗ tc.flightR null ∗ tc.cellR none ⊢ nullCell tc γd := by
  iintro ⟨Hg, Hi, Hcr⟩
  iunfold nullCell
  iexists false
  iframe Hg Hi Hcr

/-- (helper rxb) The deliverer's token from its pieces. -/
theorem dlTok_close (t : Loc) (tc : TracerCtx GF) (fm : Loc) (γd : GName) (dl b : Bool) :
    t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"replyMu"] ↦□ fm ∗
      (∃ γm, sync.isMutex γm fm (replyInv t tc γd)) ∗
      (⌜dl = false⌝ ∨ ghostVar γd (1 : Qp).half b ∗ (⌜b = false⌝ ∨ tc.flightR null)) ⊢
      (⌜dl = false⌝ ∨ dlTok t tc b) := by
  iintro ⟨#H1, #H2, (%h | ⟨Hg, Hi⟩)⟩
  · ileft; ipureintro; exact h
  · iright
    iunfold dlTok
    iexists fm, γd
    iframe H1 H2 Hg Hi

/-- (helper rxb) `flushReply`'s lock: `isTracer`'s, or the deliverer's (`dlTok`'s, the same `replyMu`). -/
theorem flush_open (t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (dl : Bool) :
    isTracer t tc γa ∗ (⌜dl = false⌝ ∨ dlTok t tc false) ⊢ ∃ (fm : Loc) (γd : GName),
      t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"replyMu"] ↦□ fm ∗
      (∃ γm, sync.isMutex γm fm (replyInv t tc γd)) ∗ (⌜dl = false⌝ ∨ ghostVar γd (1 : Qp).half false) := by
  iintro ⟨#Ht, (%h | Hd)⟩
  · iunfold isTracer at Ht
    icases Ht with ⟨%s, %ch, %rm, %fm, -, -, -, -, -, -, #Hfm, %γd, #Hfl⟩
    iexists fm, γd
    iframe Hfm Hfl
    ileft; ipureintro; exact h
  · iunfold dlTok at Hd
    icases Hd with ⟨%fm, %γd, #Hfm, #Hfl, Hg, -⟩
    iexists fm, γd
    iframe Hfm Hfl
    iright; iexact Hg

open github_com.hashicorp.raft (RPCResponse) in
/-- (helper fg) **A flusher's step at a request in flight**, after the client's part: the cell's token back with `P'`, or
(an answer sent on `γi`) the producer's token at it, which alone gives the cell's token back (so no second flusher
sees the sent state of one flight while the first holds its token: helper ff's gap), and, once the flight is over (the
null cell's token, lent), `P'`. -/
def flushSent (tc : TracerCtx GF) (P' : IProp GF) (γi : SpscNames) : IProp GF :=
  iprop((tc.cellR (some γi) ∗ P') ∨ ∃ r : RPCResponse, spscProducer (V := RPCResponse) γi [r] ∗
    (spscProducer (V := RPCResponse) γi [r] ={⊤}=∗ tc.cellR (some γi)) ∗
    (tc.cellR none ={⊤}=∗ tc.cellR none ∗ P'))

open github_com.hashicorp.raft (RPCResponse) in
/-- (helper rxc, step 3b) **A flusher's step** (`flushReply`'s caller, under `replyMu`), ending in `P'`: at the idle
cell, from its idle part (the taken flag `b`, at `false` the idle token `flightR null`, lent) and (helper rxd) the null
cell's token `cellR` (lent); at a request in flight
whose `in` channel has the names `γi`, before the select, either `P'`, or the producer's token of `γi` at an
answer sent (then the select is ready: `spsc_nb_recv_au_sent`), given back after the reply's report for `P'`.
A writer's flush takes the sent answer's token out of the deployment's flight invariant this way; a flusher that
needs nothing passes `flushArg tc True` (`flushArg_true`). -/
def flushArg (tc : TracerCtx GF) (P' : IProp GF) : IProp GF :=
  iprop((∀ b : Bool, (⌜b = true⌝ ∨ tc.flightR null) -∗ tc.cellR none ={⊤}=∗
      (⌜b = true⌝ ∨ tc.flightR null) ∗ tc.cellR none ∗ P') ∧
    (∀ γi : SpscNames, tc.cellR (some γi) ={⊤}=∗ flushSent tc P' γi))

theorem flushArg_true (tc : TracerCtx GF) : ⊢ flushArg (GF := GF) tc iprop(True) := by
  iunfold flushArg
  isplit
  · iintro %b Hb Hcr
    imodintro
    iframe Hb Hcr
  · iintro %γi Hcr
    imodintro
    iunfold flushSent
    ileft
    iframe Hcr

/-- (helper rxc) The flusher's step at the idle cell. -/
theorem nullCell_step (tc : TracerCtx GF) (γd : GName) (P' : IProp GF) :
    nullCell tc γd ∗ flushArg tc P' ⊢ |={⊤}=> nullCell tc γd ∗ P' := by
  iintro ⟨Hn, Hf⟩
  iunfold nullCell at Hn
  icases Hn with ⟨%b, Hg, Hi, Hcr⟩
  iunfold flushArg at Hf
  icases Hf with ⟨Hf, -⟩
  imod Hf $$ %b Hi Hcr with ⟨Hi, Hcr, HP⟩
  imodintro
  iframe HP
  iunfold nullCell
  iexists b
  iframe Hg Hi Hcr

open github_com.hashicorp.raft (RPCResponse) in
/-- (helper rxc) The flusher's step at a request in flight, before the select. -/
theorem flushArg_flight (tc : TracerCtx GF) (P' : IProp GF) (γi : SpscNames) :
    flushArg tc P' ∗ tc.cellR (some γi) ⊢ |={⊤}=> flushSent tc P' γi := by
  iintro ⟨Hf, Hcr⟩
  iunfold flushArg at Hf
  icases Hf with ⟨-, Hf⟩
  iapply Hf $$ Hcr

open github_com.hashicorp.raft (RPCResponse) in
/-- (helper fg) At the receive: the cell's token back (in the sent case, for the producer's token, which the select
returned), and what gives `P'` once the flight is over. -/
theorem flushSent_recv (tc : TracerCtx GF) (P' : IProp GF) (γi : SpscNames) :
    ((tc.cellR (some γi) ∗ P') ∨ ∃ r : RPCResponse, spscProducer (V := RPCResponse) γi [r] ∗
      ((spscProducer (V := RPCResponse) γi [r] ={⊤}=∗ tc.cellR (some γi)) ∗
        (tc.cellR none ={⊤}=∗ tc.cellR none ∗ P'))) ⊢
      |={⊤}=> tc.cellR (some γi) ∗ ((tc.cellR none ={⊤}=∗ tc.cellR none ∗ P') ∨ P') := by
  iintro (⟨Hcr, HP⟩ | ⟨%r, Hpr, Hb, HK⟩)
  · imodintro; iframe Hcr; iright; iexact HP
  · imod Hb $$ Hpr with Hcr
    imodintro; iframe Hcr; ileft; iexact HK

/-- (helper rxc) After the select: `P'` (helper fg: the cell's token is back before the reply's report, `P'` after it). -/
theorem flushArg_close (tc : TracerCtx GF) (P' : IProp GF) :
    ((tc.cellR none ={⊤}=∗ tc.cellR none ∗ P') ∨ P') ∗ tc.cellR none ⊢
      |={⊤}=> tc.cellR none ∗ P' := by
  iintro ⟨(HK | HP), Hcn⟩
  · iapply HK $$ Hcn
  · imodintro; iframe HP Hcn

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
(`obsRegW`), which `Attach` publishes before any sync. (#68 H2b, helper hy: §12.8.a, race S) Between the read and
the report, the sync flushes (`flushReply`, under `roleMu`): the peek names the flush's step `flushArg tc P'` and what
its `P'` gives, the report's step. -/
def syncStep (tc : TracerCtx GF) (Q : IProp GF) : IProp GF :=
  iprop(∀ old : GoString, tc.roleR old -∗
    (∃ (r : Loc) (nm : github_com.hashicorp.raft.RNames), isRaft r tc.γ { tc.rc with names := nm } tc.i) -∗
    github_com.hashicorp.raft.obsRegW tc.rc -∗ ∀ st : w32,
    tc.rc.hk.elect.role tc.i st ∗ ghostVar tc.rc.dur.role (1 : Qp).half.half st ={⊤ \ ↑stateN}=∗
    tc.rc.hk.elect.role tc.i st ∗ ghostVar tc.rc.dur.role (1 : Qp).half.half st ∗
    ∃ P' : IProp GF, flushArg tc P' ∗ (P' -∗ roleStep1 tc old (roleNameV (uint.nat st)) Q))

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
