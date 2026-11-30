/-
Lean-first (no Rocq counterpart).

# The tracer's reports as Lean values (#68 H2, 2026-11-30)

The vocabulary of the specs of `examples/antithesis/tracer`'s report builders (`events.go`): for each
builder, the Lean record (the checker's `HraftCheck.Event`, `Entry`, `Req`, `Resp`) that the Go value
it builds holds, exactly as the Go builds it (its `Has` bits the Go's, `Bad` zero, every absent field
zero; a raft `uint64` is reported as a Go `int`, `int(x)`, so the Lean number is `sint.Z x`). An
entry is read from raft's protocol entry (`proto.Entry`, which a `*raft.Log` holds: `logPtr`), a
request from raft's Go request struct (the fields `iface/Net.lean`'s `aeReq`/`rvReq`/`pvReq` read).

`eventAt p dq ev`: a Go `*Event` holding `ev`, the struct at fraction `dq`, what it points to
read-only; a builder's result is owned (`eventOwn`, so that the `Sink` can set `Has`/`Node` and copy
it), and `eventOwn_persist` freezes it into the checker's `eventRO`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.SpecVocab
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.Base
public import Dsverify.Proof.github_com.hashicorp.raft.iface.Net

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftTrace

open Iris Iris.BI HraftCheck

/-! ## Names -/

/-- `Name(id)`: the checker's name of kit server ID `id`, `"raft" + id`, and `""` for `""`. -/
def nameV (id : Str) : Str := if id = [] then [] else go!"raft" ++ id

/-- `typeName(t)`: the report's name of raft's entry type `t` (`LogCommand` 0, `LogNoop` 1,
`LogAddPeerDeprecated` 2, `LogRemovePeerDeprecated` 3, `LogBarrier` 4, `LogConfiguration` 5). -/
def typeNameV (t : Nat) : Str :=
  if t = 0 then go!"command" else if t = 1 then go!"noop" else if t = 4 then go!"barrier"
  else if t = 5 then go!"config" else if t = 2 then go!"addpeerdeprecated"
  else if t = 3 then go!"removepeerdeprecated" else go!"unknown"

/-- `roleName(st)`: the report's name of raft's state `st` (`Follower` 0, `Candidate` 1, `Leader` 2,
`Shutdown` 3). -/
def roleNameV (st : Nat) : Str :=
  if st = 0 then go!"follower" else if st = 1 then go!"candidate" else if st = 2 then go!"leader"
  else if st = 3 then go!"shutdown" else go!"unknown"

/-! ## Entries, requests, responses -/

section pure
variable [GooseExts]

/-- `entryOf(l)` of a `*raft.Log` holding the protocol entry `e`: its term (as a Go `int`), its
type's name, and its data's bytes for a command, `""` else. -/
def entOf (e : github_com.hashicorp.raft.proto.Entry) : Entry :=
  { term := sint.Z (W64 e.term), type := typeNameV e.kind,
    value := if e.kind = 0 then e.data else [] }

/-- `entriesOf(logs)`: `entOf` of each. -/
def entsOf (es : List github_com.hashicorp.raft.proto.Entry) : List Entry := es.map entOf

/-- `appendReq(a)` of the AppendEntries request `rq` whose entries are `ents`. -/
def aeReqV (rq : github_com.hashicorp.raft.AppendEntriesRequest)
    (ents : List github_com.hashicorp.raft.proto.Entry) : Req :=
  { has := qTerm ||| qPrevLogIndex ||| qPrevLogTerm ||| qEntries ||| qCommit,
    term := sint.Z rq.Term', prevLogIndex := sint.Z rq.PrevLogEntry',
    prevLogTerm := sint.Z rq.PrevLogTerm', entries := entsOf ents,
    commit := sint.Z rq.LeaderCommitIndex' }

/-- `voteReq(v)` of the RequestVote request `rq`. -/
def rvReqV (rq : github_com.hashicorp.raft.RequestVoteRequest) : Req :=
  { has := qTerm ||| qLastLogIndex ||| qLastLogTerm, term := sint.Z rq.Term',
    lastLogIndex := sint.Z rq.LastLogIndex', lastLogTerm := sint.Z rq.LastLogTerm' }

/-- `preVoteReq(v)` of the pre-vote request `rq`. -/
def pvReqV (rq : github_com.hashicorp.raft.RequestPreVoteRequest) : Req :=
  { has := qTerm ||| qLastLogIndex ||| qLastLogTerm, term := sint.Z rq.Term',
    lastLogIndex := sint.Z rq.LastLogIndex', lastLogTerm := sint.Z rq.LastLogTerm' }

/-- `appendResp(r)` of the AppendEntries response `rp`. -/
def aeRespV (rp : github_com.hashicorp.raft.AppendEntriesResponse) : Resp :=
  { has := rTerm ||| rSuccess, term := sint.Z rp.Term', success := rp.Success' }

/-- `voteResp(term, granted)`. -/
def voteRespV (term : w64) (granted : Bool) : Resp :=
  { has := rTerm ||| rGranted, term := sint.Z term, granted := granted }

/-- `isHeartbeat(a)` of the AppendEntries request `rq`: a term, no previous entry, no entries, no
commit index (`iface/Net.lean`'s `isHb`, with a term). -/
def isHbV (rq : github_com.hashicorp.raft.AppendEntriesRequest) : Bool :=
  decide (rq.Term' ≠ W64 0) && decide (rq.PrevLogEntry' = W64 0) && decide (rq.PrevLogTerm' = W64 0) &&
    decide (rq.Entries'.len = W64 0) && decide (rq.LeaderCommitIndex' = W64 0)

/-! ## The events (each builder's report) -/

/-- `evBoot(term, voteTerm, voteFor, first, last, lastTerm)`. -/
def evBootV (term voteTerm : w64) (voteFor : Str) (first last lastTerm : w64) : Event :=
  { has := fE ||| fTerm ||| fVoteTerm ||| fVoteFor ||| fFirstIndex ||| fLastIndex ||| fLastTerm |||
      fSnapIndex ||| fSnapTerm,
    e := go!"boot", term := sint.Z term, voteTerm := sint.Z voteTerm, voteFor := voteFor,
    firstIndex := sint.Z first, lastIndex := sint.Z last, lastTerm := sint.Z lastTerm }

/-- `evStableSetU(key, v)`: a numeric value. -/
def evStableSetUV (key : Str) (v : w64) : Event :=
  { has := fE ||| fKey ||| fValue, e := go!"stable.set", key := key,
    value := { isStr := false, int := sint.Z v } }

/-- `evStableSetS(key, v)`: a string value. -/
def evStableSetSV (key v : Str) : Event :=
  { has := fE ||| fKey ||| fValue, e := go!"stable.set", key := key, value := { isStr := true, str := v } }

/-- `evLogStore(first, es)`. -/
def evLogStoreV (first : w64) (es : List Entry) : Event :=
  { has := fE ||| fFirst ||| fEntries, e := go!"log.store", first := sint.Z first, entries := es }

/-- `evLogDelete(from, to, first)`. -/
def evLogDeleteV (frm to first : w64) : Event :=
  { has := fE ||| fFrom ||| fTo ||| fFirst, e := go!"log.delete", frm := sint.Z frm, to := sint.Z to,
    first := sint.Z first }

/-- `evRole(role)`. -/
def evRoleV (role : Str) : Event := { has := fE ||| fRole, e := go!"role", role := role }

/-- `evSend(kind, peer, req)`. -/
def evSendV (kind peer : Str) (r : Req) : Event :=
  { has := fE ||| fKind ||| fPeer ||| fReq, e := go!"rpc.send", kind := kind, peer := peer, req := r }

/-- `evFail(kind, peer, req)`. -/
def evFailV (kind peer : Str) (r : Req) : Event :=
  { has := fE ||| fKind ||| fPeer ||| fReq, e := go!"rpc.fail", kind := kind, peer := peer, req := r }

/-- `evReturn(kind, peer, req, resp)`. -/
def evReturnV (kind peer : Str) (r : Req) (rs : Resp) : Event :=
  { has := fE ||| fKind ||| fPeer ||| fReq ||| fResp, e := go!"rpc.return", kind := kind, peer := peer,
    req := r, resp := rs }

/-- `evRecv(kind, src, req)`. -/
def evRecvV (kind src : Str) (r : Req) : Event :=
  { has := fE ||| fKind ||| fSrc ||| fReq, e := go!"rpc.recv", kind := kind, src := src, req := r }

/-- `evReply(kind, src, req, resp, commit)`. -/
def evReplyV (kind src : Str) (r : Req) (rs : Resp) (commit : w64) : Event :=
  { has := fE ||| fKind ||| fSrc ||| fReq ||| fResp ||| fCommit, e := go!"rpc.reply", kind := kind,
    src := src, req := r, resp := rs, commit := sint.Z commit }

/-- `evReplyTN(src)`: a timeout-now's reply (no resp, no commit; an empty request). -/
def evReplyTNV (src : Str) : Event :=
  { has := fE ||| fKind ||| fSrc ||| fReq, e := go!"rpc.reply", kind := go!"timeoutnow", src := src }

/-- `evApply(index, e, commit)`. -/
def evApplyV (index : w64) (x : Entry) (commit : w64) : Event :=
  { has := fE ||| fIndex ||| fEntry ||| fCommit, e := go!"fsm.apply", index := sint.Z index, entry := x,
    commit := sint.Z commit }

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]

/-! ## Go values -/

/-- A Go `[]*raft.Log` holding the protocol entries `ents` at raft indexes `k0, k0 + 1, ...`
(read-only pointers to read-only `Log`s: the form of `aeReq`'s entries, at `k0 = prev + 1`, and of
the log store's `StoreLogs` argument). -/
def logPtrsAt (sl : GoSlice) (k0 : Nat) (ents : List github_com.hashicorp.raft.proto.Entry) :
    IProp GF :=
  iprop(∃ ptrs : List Loc, sl ↦*□ ptrs ∗ ⌜ptrs.length = ents.length⌝ ∗
    [∗list] j ↦ p ∈ ptrs, ∃ e, ⌜ents[j]? = some e⌝ ∗ github_com.hashicorp.raft.logPtr p (k0 + j) e)

instance logPtrsAt_persistent (sl : GoSlice) (k0 : Nat) (ents : List github_com.hashicorp.raft.proto.Entry) :
    Persistent (logPtrsAt (GF := GF) sl k0 ents) := by
  unfold logPtrsAt; infer_instance

/-- **A Go `*Event` holding `ev`**, the struct at fraction `dq`, its entries and request read-only
(`dq = DFrac.discard` is the checker's `eventRO`: `eventAt_discard`). -/
def eventAt (p : Loc) (dq : DFrac) (ev : Event) : IProp GF :=
  iprop(∃ g : G.Event, p ↦{dq} g ∗ ⌜eventRel g ev⌝ ∗ logRO g.Entries' ev.entries ∗ reqRO g.Req' ev.req)

/-- **A Go `*Event` holding `ev`, the struct owned** (a builder's result: the `Sink` sets its `Has` and
`Node` and copies it), its entries and request read-only. -/
def eventOwn (p : Loc) (ev : Event) : IProp GF := eventAt p (DFrac.own 1) ev

/-! ## Laws -/

theorem eventAt_discard (p : Loc) (ev : Event) : eventAt (GF := GF) p DFrac.discard ev ⊣⊢ eventRO p ev := by
  unfold eventAt eventRO; exact .rfl

/-- **An owned event, frozen**: the checker's `eventRO`. -/
theorem eventOwn_persist (p : Loc) (ev : Event) : eventOwn (GF := GF) p ev ⊢ |==> eventRO p ev := by
  iintro Hp
  iunfold eventOwn at Hp
  iunfold eventAt at Hp
  icases Hp with ⟨%g, Hg, %Hr, #He, #Hq⟩
  ipersist Hg
  imodintro
  iunfold eventRO
  iexists g
  iframe Hg He Hq
  ipureintro; exact Hr

/-- The slice's length is the entries'. -/
theorem logPtrsAt_len (sl : GoSlice) (k0 : Nat) (ents : List github_com.hashicorp.raft.proto.Entry) :
    logPtrsAt (GF := GF) sl k0 ents ⊢ ⌜sint.nat sl.len = ents.length⌝ := by
  iintro Hs
  iunfold logPtrsAt at Hs
  icases Hs with ⟨%ptrs, #Hp, %Hl, -⟩
  ihave %H := ownSlice_len $$ Hp
  ipureintro; rw [← Hl]; exact H.1.symm

/-- The nil slice holds no entries (the absent `Entries` of a report). -/
theorem logRO_nil' : ⊢ logRO (GF := GF) slice.nil [] := by
  iunfold logRO
  iexists []
  isplitr
  · iapply ownSlice_nil
  ipureintro; exact .nil

/-- The zero request holds the empty request (`evReplyTN`'s, and the absent `Req` of a report). -/
theorem reqRO_zero : ⊢ reqRO (GF := GF) (zero_val G.Req) ({} : Req) := by
  iunfold reqRO
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  iapply logRO_nil'

end defs

end HraftTrace
end EtcdGrove
end Perennial
