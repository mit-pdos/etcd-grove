/-
Lean-first (no Rocq counterpart).

# H2's refinement (#68): the checker's state against the traced deployment (definitions)

`notes/hraft-antithesis-h2-refinement.md` is the design; this module holds its pure part: the
values the tracer reports (`nameOf`, `entOf`, the event builders of `tracer/events.go`), a node's
view as the tracers' ghost state holds it (`NodeV`: its stores' contents, its announced write, its
last reported role, its FSM position, its request in flight), the simulation relation `Sim`
between the checker's `HraftCheck.State` and raft's protocol state `proto.PState` with the nodes'
views, the reports' tokens and their stable meaning (`TokOk`), and the statement of each event
kind's law (`sim_<kind>.law`): from `Sim` and what the reporting thread knows (its token
premises), the collector's `Checker.next` takes the event without a verdict, to a state related by
`Sim` again (`Takes`).

Defs tier: no proof module imports this file's laws as theorems; the collector's `Report` proof
will take them as `=<lemma>_law_holds` callees (CLAUDE.md, "Import tiers: a proof takes a linked
lemma as a law"). Only the GC frame lemmas, short, are proved here.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Tla.Check
public import Dsverify.Proof.github_com.hashicorp.raft.proto.Model
public import Dsverify.Proof.github_com.hashicorp.raft.proto.Invariant

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftSim

open HraftCheck
open github_com.hashicorp.raft.proto

/-- Raft's protocol entry (`proto.Entry`; `Entry` alone is the checker's). -/
abbrev PEntry := github_com.hashicorp.raft.proto.Entry

/-! ## Reported values (`tracer/events.go`) -/

/-- The checker's name of kit server `i` (`tracer.Name`: `"raft" ++ i`; `""`, the model's `Nil`, for
none). -/
def nameOf (i : SID) : Str := if i = [] then [] else go!"raft" ++ i

/-- The report's name of an entry type (`tracer.typeName`), by raft's `LogType` number. -/
def kindName (k : Nat) : Str :=
  if k = kCommand then go!"command" else if k = kNoop then go!"noop"
  else if k = kBarrier then go!"barrier" else if k = kConfig then go!"config"
  else if k = 2 then go!"addpeerdeprecated" else if k = 3 then go!"removepeerdeprecated"
  else go!"unknown"

/-- A log entry as reported (`tracer.entryOf`): its term, its type, and its data for a command. -/
def entOf (e : PEntry) : HraftCheck.Entry :=
  { term := e.term, type := kindName e.kind, value := if e.kind = kCommand then e.data else [] }

/-- A log as reported. -/
def logOf (L : RLog) : List HraftCheck.Entry := L.map entOf

/-- An append request's report fields (`tracer.appendReq`). -/
def aeReqOf (T prev pt : Nat) (ents : RLog) (lci : Nat) : Req :=
  { has := qTerm ||| qPrevLogIndex ||| qPrevLogTerm ||| qEntries ||| qCommit, term := T,
    prevLogIndex := prev, prevLogTerm := pt, entries := logOf ents, commit := lci }

/-- A vote or pre-vote request's report fields (`tracer.voteReq`, `tracer.preVoteReq`). -/
def rvReqOf (T li lt : Nat) : Req :=
  { has := qTerm ||| qLastLogIndex ||| qLastLogTerm, term := T, lastLogIndex := li, lastLogTerm := lt }

/-- The append fact the model writes for `src`'s request to `dst` (B 36-39, `appendFact` of
`aeReqOf`). -/
def aeFact (src dst : SID) (T prev pt : Nat) (ents : RLog) (lci : Nat) : Fact :=
  { type := go!"append", src := nameOf src, dst := nameOf dst, term := T, prevLogIndex := prev,
    prevLogTerm := pt, entries := logOf ents, commit := lci }

/-- The vote request fact (B 32-34). -/
def voteFactOf (c : SID) (T li lt : Nat) : Fact :=
  { type := go!"vote", src := nameOf c, term := T, lastLogIndex := li, lastLogTerm := lt }

/-- The grant fact (B 351). -/
def grantFactOf (j c : SID) (T : Nat) : Fact :=
  { type := go!"grant", src := nameOf j, dst := nameOf c, term := T }

/-- The pre-grant fact (B 45). -/
def preGrantFactOf (j c : SID) (T : Nat) : Fact :=
  { type := go!"pregrant", src := nameOf j, dst := nameOf c, term := T }

/-- The ack fact (B 64-66). -/
def ackFactOf (j ℓ : SID) (T k : Nat) : Fact :=
  { type := go!"ack", src := nameOf j, dst := nameOf ℓ, term := T, index := k }

/-! ## The reports (`tracer/events.go`'s builders, with the sink's `node` field) -/

/-- A report of node `n`: `ev` with `FNode` and `node` set (`Sink.emit`). -/
def atNode (n : Str) (ev : Event) : Event := { ev with has := ev.has ||| fNode, node := n }

def evStableSetU (key : Str) (v : Nat) : Event :=
  { has := fE ||| fKey ||| fValue, e := go!"stable.set", key, value := { isStr := false, int := v } }

def evStableSetS (key : Str) (v : Str) : Event :=
  { has := fE ||| fKey ||| fValue, e := go!"stable.set", key, value := { isStr := true, str := v } }

def evLogStore (first : Nat) (es : RLog) : Event :=
  { has := fE ||| fFirst ||| fEntries, e := go!"log.store", first := first, entries := logOf es }

def evLogDelete (mn mx first : Nat) : Event :=
  { has := fE ||| fFrom ||| fTo ||| fFirst, e := go!"log.delete", frm := mn, to := mx, first := first }

def evRole (role : Str) : Event := { has := fE ||| fRole, e := go!"role", role }

def evSend (kind peer : Str) (req : Req) : Event :=
  { has := fE ||| fKind ||| fPeer ||| fReq, e := go!"rpc.send", kind, peer, req }

def evFail (kind peer : Str) (req : Req) : Event :=
  { has := fE ||| fKind ||| fPeer ||| fReq, e := go!"rpc.fail", kind, peer, req }

def evReturn (kind peer : Str) (req : Req) (resp : Resp) : Event :=
  { has := fE ||| fKind ||| fPeer ||| fReq ||| fResp, e := go!"rpc.return", kind, peer, req, resp }

def evRecv (kind src : Str) (req : Req) : Event :=
  { has := fE ||| fKind ||| fSrc ||| fReq, e := go!"rpc.recv", kind, src, req }

def evReply (kind src : Str) (req : Req) (resp : Resp) (commit : Nat) : Event :=
  { has := fE ||| fKind ||| fSrc ||| fReq ||| fResp ||| fCommit, e := go!"rpc.reply", kind, src, req,
    resp, commit := commit }

/-- A TimeoutNow's reply (`tracer.evReplyTN`): no response, no commit. -/
def evReplyTN (src : Str) : Event :=
  { has := fE ||| fKind ||| fSrc ||| fReq, e := go!"rpc.reply", kind := go!"timeoutnow", src, req := {} }

def evApply (index : Nat) (e : PEntry) (commit : Nat) : Event :=
  { has := fE ||| fIndex ||| fEntry ||| fCommit, e := go!"fsm.apply", index := index,
    entry := entOf e, commit := commit }

/-- An append (or vote) response's report fields (`tracer.appendResp`, `tracer.voteResp`). -/
def aeRespOf (term : Nat) (success : Bool) : Resp := { has := rTerm ||| rSuccess, term := term, success }
def rvRespOf (term : Nat) (granted : Bool) : Resp := { has := rTerm ||| rGranted, term := term, granted }

/-! ## A node's view (the tracers' ghost state) -/

/-- What a node's stores hold (the tracer's store wrappers keep a ghost half of each; the stable
store's three keys and the log store's entries from index 1). -/
structure Dur where
  term : Nat
  vterm : Nat
  /-- `LastVoteCand`'s bytes (`[]`: none). -/
  vcand : List w8
  log : RLog

/-- A durable write, as announced (`Sink.Begin`): the report is taken, the write not yet made. -/
inductive Write where
  | term (t : Nat)
  | vterm (t : Nat)
  | vcand (c : List w8)
  | store (first : Nat) (es : RLog)
  | del (mn mx : Nat)

/-- The stores after the write `w`. (A store at `first = |log| + 1` appends; a delete of `mn..|log|`
truncates: the only writes raft makes in H2, `core.pendLogOk`.) -/
def Write.apply : Write → Dur → Dur
  | .term t, d => { d with term := t }
  | .vterm t, d => { d with vterm := t }
  | .vcand c, d => { d with vcand := c }
  | .store first es, d => { d with log := d.log.take (first - 1) ++ es }
  | .del mn _, d => { d with log := d.log.take (mn - 1) }

/-- The stores once the announced write, if any, is made: what the checker holds of the node. -/
def Dur.after (d : Dur) : Option Write → Dur
  | none => d
  | some w => w.apply d

/-- **A node's view**: its stores' contents and announced write, the role it last reported
(`Tracer.lastRole`), its FSM's last command (the `fsmOwn` index the FSM wrapper keeps a ghost half
of), and the append request handed to raft whose reply is not reported (`Tracer.flight`; the
binding's `pending`). -/
structure NodeV where
  dur : Dur
  ann : Option Write
  role : Str
  applied : Nat
  flight : Option Fact

/-- The view's durable state as the checker holds it. -/
def NodeV.cur (v : NodeV) : Dur := v.dur.after v.ann

/-! ## The relation -/

/-- **Node `k`'s fields of the checker's state are its view's** (`k` its position in `S.cfg.server`):
the durable variables are its stores' after the announced write; no snapshot, nothing compacted, no
junk (H2); the role, FSM position and pending request are the tracer's. (2026-11-30, helper sc: the
node need not be booted, `ready`; before its boot it has announced nothing. The model's `Init` gives
every server the bootstrapped state, which its stores hold before `boot` reports it: so the laws of
the other nodes' reports hold while some node is not booted, and each law whose step reads `ready`
takes the reporting node's `nameOf i ∈ S.ready`, which its boot report, taken, gives
(`sim_boot`).) -/
def SimNode (S : State) (k : Nat) (i : SID) (v : NodeV) : Prop :=
  S.cfg.server[k]? = some (nameOf i) ∧ (nameOf i ∈ S.ready ∨ v.ann = none) ∧
  S.currentTerm[k]? = some (v.cur.term : Int) ∧ S.voteTerm[k]? = some (v.cur.vterm : Int) ∧
  S.voteFor[k]? = some (nameOf v.cur.vcand) ∧ S.log[k]? = some (logOf v.cur.log) ∧
  S.snap[k]? = some [] ∧ S.base[k]? = some 0 ∧ S.junk[k]? = some 0 ∧
  S.role[k]? = some v.role ∧ S.lastApplied[k]? = some (v.applied : Int) ∧
  S.pending[k]? = some v.flight

/-- **A fact of `msgs` is true of the protocol** (`σ`): an append request is a valid AppendEntries
of its term's leader (`AEok`); a vote request is from a server (2026-11-30, helper sa: was "its
candidate's recorded election", `σ.cand c T = some (li, lt)`; `StartElection` adds the fact at the
`stable.set CurrentTerm` report, before raft's `recordCand`, and no guard reads more than the fact's
presence, `MayVote`); a grant is a recorded vote; an ack is a recorded acknowledgement to its term's leader; a TimeoutNow is from a
node that has led. Pre-votes and pre-grants carry nothing the safety argument reads; their names
are servers. -/
def FactOk (σ : PState) (m : Fact) : Prop :=
  (∃ src dst T prev pt ents lci, m = aeFact src dst T prev pt ents lci ∧ σ.leader T = some src ∧
      dst ∈ σ.srvs ∧ AEok σ T prev pt ents lci) ∨
  (∃ c T li lt, m = voteFactOf c T li lt ∧ c ∈ σ.srvs) ∨
  (∃ j c T, m = grantFactOf j c T ∧ ∃ L b, σ.votes j T = some (c, L, b)) ∨
  (∃ j ℓ T k, m = ackFactOf j ℓ T k ∧ σ.leader T = some ℓ ∧ σ.acked j T k) ∨
  (∃ i j, m = { type := go!"timeoutnow", src := nameOf i, dst := nameOf j } ∧
      j ∈ σ.srvs ∧ ∃ T, σ.leader T = some i) ∨
  (∃ c T li lt, m = { voteFactOf c T li lt with type := go!"prevote" } ∧ c ∈ σ.srvs) ∨
  (∃ j c T, m = preGrantFactOf j c T ∧ j ∈ σ.srvs ∧ c ∈ σ.srvs)

/-- (2026-11-30, helper sc) **Node `j`'s announced write is a leader's append**: the leader of its
stores' term, whose stores hold that term's leader log, appends entries of the term at its end
(`dispatchLogs`' `StoreLogs`; the checker's `LeaderAppend` is taken at the report, raft's ghost step
`leaderAppend` at the store's commit). -/
def LeadApp (σ : PState) (j : SID) (v : NodeV) : Prop :=
  ∃ es, v.ann = some (.store (v.dur.log.length + 1) es) ∧ es ≠ [] ∧ σ.leader v.dur.term = some j ∧
    v.dur.log = σ.llog v.dur.term ∧ ∀ e ∈ es, e.term = v.dur.term

/-- (2026-11-30, helper sc) **The checker's logs, against raft's leader logs** (what `Track`'s
`LogMatching` and the leader-log steps need):
- `lm`: every node's log as the checker holds it (its stores' after the announced write) is
  log-matching for `σ`'s leader logs (`LMok`: a prefix ending in term `t` is `llog t`'s), but for a
  leader's announced append on top of its term's leader log (`LeadApp`; the entries of its term past
  `llog T`, which no other log holds);
- `annLead`: a node reported as leader has announced no truncation, and an append it announced is its
  term's (`LeadApp`);
- `ledAnn`: the checker's leader log of a term whose leader has announced an append holds it;
- `ledSorted`: the leader logs' terms are increasing (`TermFn.with` replaces the term's one point). -/
structure LogInv (S : State) (σ : PState) (V : SID → NodeV) : Prop where
  lm : ∀ j ∈ σ.srvs, LMok σ (V j).cur.log ∨ LeadApp σ j (V j)
  annLead : ∀ j ∈ σ.srvs, (V j).role = leader → ∀ w, (V j).ann = some w →
    (∀ mn mx, w ≠ .del mn mx) ∧ (∀ f es, w = .store f es → LeadApp σ j (V j))
  ledAnn : ∀ ℓ ∈ σ.srvs, ∀ f es, (V ℓ).ann = some (.store f es) → σ.leader (V ℓ).dur.term = some ℓ →
    ∀ p ∈ S.ledLog, p.1 = ((V ℓ).dur.term : Int) → p.2 = logOf (σ.llog (V ℓ).dur.term ++ es)
  ledSorted : S.ledLog.Pairwise (fun a b => a.1 < b.1)

/-- **The simulation relation** between the checker's state `S` (the configuration `cfg`'s: the
servers `σ.srvs`, by name), raft's protocol state `σ` (`gprot`'s authoritative value), and the
nodes' views `V`:
- every server's fields are its view's (`SimNode`), and its view's stores are raft's state: its log
  is `σ`'s (a log write's ghost step fires at its store commit, `core.logWin`), its term and vote at
  least `σ`'s (a term step fires at the `currentTerm` atomic's store, after the write: `TermPend`);
- the facts of `msgs` are true of `σ` (`FactOk`), the leaders are `σ`'s, the votes `σ`'s or the
  node's announced `LastVoteTerm` write (`SetVoteTerm` is taken at its report, raft's vote at its
  commit; 2026-11-30, helper sa);
- a term's leader log is `σ`'s, or `σ`'s with its leader's announced append (the checker's
  `LeaderAppend` is taken at the report, the ghost step at the store's commit);
- the longest committed prefix seen (`chain`) is a prefix of `σ`'s committed log, and every
  `termLen` entry within it and covered by a recorded commit of that term or earlier;
- nothing is violated, and each node in `tn` has a TimeoutNow fact (never garbage, B 610).
The pending request, the copies in flight (`done`) and the reports' tokens are `Sim`'s Iris part
(the collector's invariant, design note §4); `TokOk` is their meaning in `S`. -/
structure Sim (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) : Prop where
  cfg : S.cfg = cfg ∧ cfg.server = setOf (σ.srvs.map nameOf) ∧ cfg.nil = []
  nodes : ∀ i ∈ σ.srvs, ∃ k, SimNode S k i (V i)
  log : ∀ i ∈ σ.srvs, σ.log i = (V i).dur.log
  term : ∀ i ∈ σ.srvs, σ.term i ≤ (V i).dur.term ∧ (σ.srv i).vterm ≤ (V i).dur.vterm
  facts : ∀ m ∈ S.msgs, FactOk σ m
  leaders : ∀ l ∈ S.leaders, ∃ (ℓ : SID) (T : Nat), l = ⟨nameOf ℓ, T⟩ ∧ σ.leader T = some ℓ
  votes : ∀ v ∈ S.votes, ∃ (j c : SID) (T : Nat), v = ⟨nameOf j, T, nameOf c⟩ ∧
    ((∃ L b, σ.votes j T = some (c, L, b)) ∨
      ((V j).ann = some (.vterm T) ∧ (V j).dur.vcand = c ∧ σ.votes j T = none))
  /-- (2026-11-30, helper sc: the announced append is the leader's of `T`, `LeadApp`, at `T`.) -/
  ledLog : ∀ p ∈ S.ledLog, ∃ (ℓ : SID) (T : Nat), p.1 = T ∧ σ.leader T = some ℓ ∧
    (p.2 = logOf (σ.llog T) ∨ ∃ first es, (V ℓ).ann = some (.store first es) ∧ LeadApp σ ℓ (V ℓ) ∧
      (V ℓ).dur.term = T ∧ p.2 = logOf (σ.llog T ++ es))
  chain : ∃ L, S.chain = logOf L ∧ L <+: σ.C
  /-- (2026-11-30, helper sa) every commit summary `termLen[x] = len` is within `chain` and covered by
  a recorded commit of a term `≤ x` (`BecomeLeader`'s `LeaderCompleteness` check reads it). -/
  termLen : ∀ x ∈ S.termLen, x.2 ≤ (S.chain.length : Int) ∧
    ∃ (T0 k' p : Nat), (T0 : Int) ≤ x.1 ∧ x.2 ≤ (k' : Int) ∧ σ.commits T0 k' p
  viol : S.viol = []
  /-- (I3, 2026-11-30, helper sa) a node reported as leader is a recorded leader of its term, raft's,
  and its stores hold that term's leader log (its announced append, if any, not yet made). -/
  leaderOk : ∀ j ∈ σ.srvs, (V j).role = leader →
    ⟨nameOf j, ((V j).cur.term : Int)⟩ ∈ S.leaders ∧ σ.leader (V j).cur.term = some j ∧
      (V j).dur.log = σ.llog (V j).cur.term
  /-- (I4) a node's committed length `srvLen` is within `chain` and within raft's durable (committed,
  never truncated) prefix of its log (`IDur`; so `chain[1..srvLen]` is a prefix of its log). -/
  srvLen : ∀ j ∈ σ.srvs, ∀ k : Nat, S.cfg.server[k]? = some (nameOf j) →
    ∃ n : Nat, S.srvLen[k]? = some (n : Int) ∧ n ≤ S.chain.length ∧ n ≤ (σ.srv j).dur.1
  /-- (I6) a node's vote term is at most its term, and a vote term is a recorded vote, for the node's
  `LastVoteCand` when it is of the node's term (`SetVoteFor` precedes `SetVoteTerm` only in a term not
  yet voted in). -/
  voteRec : ∀ j ∈ σ.srvs, (V j).cur.vterm ≤ (V j).cur.term ∧ (0 < (V j).cur.vterm →
    ∃ c : SID, ⟨nameOf j, ((V j).cur.vterm : Int), nameOf c⟩ ∈ S.votes ∧
      ((V j).cur.vterm = (V j).cur.term → c = (V j).cur.vcand))
  tn : ∀ n ∈ S.tn, ∃ m ∈ S.msgs, m.type = go!"timeoutnow" ∧ m.dst = n
  /-- (I7, 2026-11-30, helper sc) the checker's logs against raft's leader logs. -/
  logs : LogInv S σ V

/-! ## The reports' tokens -/

/-- **A token** a tracer holds (persistent, minted by the collector when it took a report): a fact
it added (`fact`: a vote request at `StartElection`, a TimeoutNow at `rpc.send`, a grant, a
pre-grant or an ack at `rpc.reply`), or a node's reported term (`term`); (2026-11-30, helper gl) a
node's reported leadership of a term (`leader`: `⟨n, T⟩ ∈ leaders`, minted at its `role leader`) or a
recorded vote (`vote`: `⟨j, T, c⟩ ∈ votes`, minted at its `stable.set LastVoteTerm`), a node booted
(`ready`: `n ∈ ready`, minted at its `boot`, the laws' `nameOf i ∈ S.ready`); these sets only
grow but at a restart (B 110-127, undone votes), which `tok_stable.law` excludes. (The append request's
token is not persistent: one per copy, design note §4. A node's own `commitIndex` and `transfer` are not
tokens: its own later steps lower them, B 110-127, M 104-107; they belong to its view, §4.) -/
inductive Tok where
  | fact (m : Fact)
  | term (n : Str) (t : Int)
  | leader (n : Str) (T : Int)
  | vote (j : Str) (T : Int) (c : Str)
  | ready (n : Str)

/-- The position of the name `n` (`State.pos`, as a `Nat`; `0` off `Server`, never used there). -/
def posN (S : State) (n : Str) : Nat := (S.pos n).toNat

/-- **A token's meaning in the checker's state**, stable under every later step and `GC` (design
note §3): the fact is in `msgs`, or the condition under which `Garbage` removed it (B 598-617) holds
and stays true (terms only grow; a later ack of the same pair and term covers an earlier one); a
term token, the node's term at least `t`. -/
def TokOk (S : State) : Tok → Prop
  | .fact m =>
    if m.type = go!"vote" then m ∈ S.msgs ∨ S.over m.term = true
    else if m.type = go!"timeoutnow" then m ∈ S.msgs
    else if m.type = go!"grant" then m ∈ S.msgs ∨ S.currentTerm[posN S m.dst]! > m.term
    else if m.type = go!"pregrant" then m ∈ S.msgs ∨ S.currentTerm[posN S m.dst]! ≥ m.term
    else if m.type = go!"ack" then
      (∃ a ∈ S.msgs, a.type = go!"ack" ∧ a.src = m.src ∧ a.dst = m.dst ∧ a.term = m.term ∧
        a.index ≥ m.index) ∨
      (S.commitIndex[posN S m.dst]! ≥ m.index ∧
        ∀ l ∈ S.leaders, l.server = m.dst → l.term ≥ m.term → S.over l.term = true)
    else False
  | .term n t => S.currentTerm[posN S n]! ≥ t
  | .leader n T => ({ server := n, term := T } : LeaderRec) ∈ S.leaders
  | .vote j T c => ({ voter := j, term := T, cand := c } : VoteRec) ∈ S.votes
  | .ready n => n ∈ S.ready

/-! ## Taking a report -/

/-- **The collector takes `ev`**: from the checker at `S` (no verdict yet), `Checker.next` returns
a checker without a verdict, at `S'` (`collector.Report` panics otherwise). -/
def Takes (S : State) (ev : Event) (S' : State) : Prop :=
  ∃ c : Checker, ({ state := S } : Checker).next ev = .ok c ∧ c.done = false ∧ c.state = S'

/-- Node `i`'s view with its announced write `w` (a report of `Sink.Begin` taken). -/
def annV (V : SID → NodeV) (i : SID) (w : Write) : SID → NodeV :=
  upd V i { V i with ann := some w }

/-- Node `i`'s view after its announced write is made (the store's commit: the stores hold it). -/
def madeV (V : SID → NodeV) (i : SID) : SID → NodeV :=
  upd V i { V i with dur := (V i).cur, ann := none }

/-! ### `LogInv` kept (helper sc) -/

theorem LeadApp.congr {σ : PState} {j : SID} {v v' : NodeV} (ha : v'.ann = v.ann) (hd : v'.dur = v.dur)
    (h : LeadApp σ j v) : LeadApp σ j v' := by
  unfold LeadApp at *; rw [ha, hd]; exact h

theorem NodeV.cur_congr {v v' : NodeV} (ha : v'.ann = v.ann) (hd : v'.dur = v.dur) : v'.cur = v.cur := by
  unfold NodeV.cur; rw [ha, hd]

/-- A view with nothing announced is no leader's announced append. -/
theorem LeadApp.ann_some {σ : PState} {j : SID} {v : NodeV} (h : LeadApp σ j v) : v.ann ≠ none := by
  obtain ⟨es, h1, _⟩ := h; rw [h1]; simp

/-- **`LogInv` kept** when the views keep their stores and announced writes, a node newly reported
leader has announced nothing, and each new leader log is of a term whose leader announced nothing. -/
theorem LogInv.keep {S S' : State} {σ : PState} {V V' : SID → NodeV} (h : LogInv S σ V)
    (hd : ∀ j, (V' j).dur = (V j).dur) (ha : ∀ j, (V' j).ann = (V j).ann)
    (hr : ∀ j, (V' j).role = leader → (V j).role = leader ∨ (V j).ann = none)
    (hl : ∀ p ∈ S'.ledLog, p ∈ S.ledLog ∨ ∀ ℓ ∈ σ.srvs, σ.leader (V ℓ).dur.term = some ℓ →
      p.1 = ((V ℓ).dur.term : Int) → (V ℓ).ann = none)
    (hs : S'.ledLog.Pairwise (fun a b => a.1 < b.1)) : LogInv S' σ V' where
  lm := by
    intro j hj
    rw [NodeV.cur_congr (ha j) (hd j)]
    rcases h.lm j hj with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (h1.congr (ha j) (hd j))
  annLead := by
    intro j hj hrole w hw
    rw [ha j] at hw
    rcases hr j hrole with h1 | h1
    · obtain ⟨a, b⟩ := h.annLead j hj h1 w hw
      exact ⟨a, fun f es e => (b f es e).congr (ha j) (hd j)⟩
    · rw [h1] at hw; cases hw
  ledAnn := by
    intro ℓ hℓ f es hw hlead p hp hp1
    rw [ha ℓ] at hw
    rw [hd ℓ] at hlead hp1 ⊢
    rcases hl p hp with h1 | h1
    · exact h.ledAnn ℓ hℓ f es hw hlead p h1 hp1
    · rw [h1 ℓ hℓ hlead hp1] at hw; cases hw
  ledSorted := hs

/-- **`LogInv` kept by a stable-store write announced** (`CurrentTerm`, `LastVoteTerm`,
`LastVoteCand`: the log is unchanged), the checker's leader logs kept. -/
theorem LogInv.annW {S S' : State} {σ : PState} {V : SID → NodeV} {i : SID} {w : Write}
    (h : LogInv S σ V) (hi : (V i).ann = none) (hlog : ∀ d, (w.apply d).log = d.log)
    (hw : ∀ f es, w ≠ .store f es) (hw2 : ∀ mn mx, w ≠ .del mn mx) (hl : S'.ledLog = S.ledLog) :
    LogInv S' σ (annV V i w) where
  lm := by
    intro j hj
    unfold annV upd
    by_cases e : j = i
    · subst e
      simp only [↓reduceIte]
      rcases h.lm j hj with h1 | h1
      · left
        have : ({ V j with ann := some w } : NodeV).cur.log = (V j).cur.log := by
          unfold NodeV.cur Dur.after; rw [hi]; exact hlog _
        rw [this]; exact h1
      · exact absurd hi h1.ann_some
    · simp only [e, ↓reduceIte]; exact h.lm j hj
  annLead := by
    intro j hj hrole w' hw'
    unfold annV upd at hrole hw' ⊢
    by_cases e : j = i
    · subst e
      simp only [↓reduceIte, Option.some.injEq] at hw'
      subst hw'
      exact ⟨hw2, fun f es e' => absurd e' (hw f es)⟩
    · simp only [e, ↓reduceIte] at hrole hw' ⊢; exact h.annLead j hj hrole w' hw'
  ledAnn := by
    intro ℓ hℓ f es hw' hlead p hp hp1
    rw [hl] at hp
    unfold annV upd at hw' hlead hp1 ⊢
    by_cases e : ℓ = i
    · subst e
      simp only [↓reduceIte, Option.some.injEq] at hw'
      exact absurd hw' (hw f es)
    · simp only [e, ↓reduceIte] at hw' hlead hp1 ⊢; exact h.ledAnn ℓ hℓ f es hw' hlead p hp hp1
  ledSorted := by rw [hl]; exact h.ledSorted

/-! ## The laws (design note §2; one per event kind, stated, proved by the refinement's lemmas)

Each law: from `Sim` at `S` (with `σ` and `V`) and what the reporting thread knows when it reports
(its node's view, `ann = none`: the previous write is made; raft's facts at the report point,
pure here; its tokens, `TokOk`), the event is taken, to a state related by `Sim` with the view
updated as the report says. Raft's facts at a write are `core.pendPre`'s over `σ.srv i` (`s`, the
window's state), stated here on `σ` directly. -/

/-- **stable.set CurrentTerm, adopting** `t` (`setCurrentTerm` in a handler, or a response's term):
`t` is above the node's term, some other node has reported `t` (a term token, from the message that
carried `t`), and the node's reported role is follower (raft steps down first: `setState(Follower)`
precedes every adopting `setCurrentTerm`, raft.go 309, 346, 1458, 1660, 1820, and the tracer reports
the role first). (2026-11-30, helper sa: was "not a candidate at `t - 1`"; `AdoptTerm` makes the
checker's role follower, which `Sim` needs the view's to be: a leader adopting would break `SimNode`.
Raft's window gives the role quarter `roleW rc st` but not `st = Follower`: the hook must add it,
`notes/hraft-antithesis-h2-refinement.md` §7.) -/
abbrev sim_stableSetAdopt.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i j : SID) (t : Nat),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → (V i).ann = none → (V i).dur.term < t →
    j ≠ i → j ∈ σ.srvs → TokOk S (.term (nameOf j) t) → (V i).role = follower →
    ∃ S', Takes S (atNode (nameOf i) (evStableSetU go!"CurrentTerm" t)) S' ∧
      Sim cfg S' σ (annV V i (.term t))

/-- **stable.set CurrentTerm, unchanged** (`NewRaft`'s write-back of the stored term, B 153
`StableSet`'s first arm; 2026-11-30, helper sa): no step but the write's `undo`. -/
abbrev sim_stableSetSame.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i : SID),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → (V i).ann = none →
    ∃ S', Takes S (atNode (nameOf i) (evStableSetU go!"CurrentTerm" (V i).dur.term)) S' ∧
      Sim cfg S' σ (annV V i (.term (V i).dur.term))

/-- **stable.set CurrentTerm, an election** (`electSelf`): the node is a reported candidate, the new
term is its term plus one, and, with pre-vote on and no TimeoutNow (`transfer`), it holds pre-grant
tokens of a quorum for that term (each, its `pregrant` fact or the node's term past it). -/
abbrev sim_stableSetElect.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i : SID) (k : Nat),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → (V i).ann = none → (V i).role = candidate →
    S.cfg.server[k]? = some (nameOf i) →
    (cfg.preVote = false ∨ S.transfer[k]! = true ∨
      ∃ Q : List SID, Q.Nodup ∧ (∀ j ∈ Q, j ∈ σ.srvs ∧ j ≠ i ∧
          TokOk S (.fact (preGrantFactOf j i ((V i).dur.term + 1)))) ∧
        σ.srvs.length < 2 * (Q.length + 1)) →
    ∃ S', Takes S (atNode (nameOf i) (evStableSetU go!"CurrentTerm" ((V i).dur.term + 1))) S' ∧
      Sim cfg S' σ (annV V i (.term ((V i).dur.term + 1))) ∧
      TokOk S' (.fact (voteFactOf i ((V i).dur.term + 1) (V i).dur.log.length (github_com.hashicorp.raft.proto.lastTerm (V i).dur.log)))

/-- **stable.set LastVoteCand** (`persistVote`'s first write, a vote for `c` in the node's term): the
node has not voted in its term, and `c`'s vote request of that term is a fact (its token) not behind
the node's log (raft's check, `requestVote`; for its own vote, `electSelf`'s). -/
abbrev sim_stableSetVoteCand.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i c : SID) (li lt : Nat),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → (V i).ann = none → (V i).dur.vterm ≠ (V i).dur.term →
    TokOk S (.fact (voteFactOf c (V i).dur.term li lt)) → upToDate li lt (V i).dur.log →
    ∃ S', Takes S (atNode (nameOf i) (evStableSetS go!"LastVoteCand" (nameOf c))) S' ∧
      Sim cfg S' σ (annV V i (.vcand c))

/-- **stable.set LastVoteTerm** (`persistVote`'s second write): as the first, `LastVoteCand` holding
`c` (raft's `winPure`); the checker records the vote (`SetVoteTerm`). -/
abbrev sim_stableSetVoteTerm.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i c : SID) (li lt : Nat),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → (V i).ann = none → (V i).dur.vterm ≠ (V i).dur.term →
    (V i).dur.vcand = c → c ≠ [] →
    TokOk S (.fact (voteFactOf c (V i).dur.term li lt)) → upToDate li lt (V i).dur.log →
    ∃ S', Takes S (atNode (nameOf i) (evStableSetU go!"LastVoteTerm" (V i).dur.term)) S' ∧
      Sim cfg S' σ (annV V i (.vterm (V i).dur.term))

/-- **log.store, a leader's append** (`dispatchLogs`): the node is its term's leader (raft's
`leaderIs`), reported as leader, and stores entries of its term at the end of its log. -/
abbrev sim_logStoreLeader.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i : SID) (es : RLog),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → (V i).ann = none → (V i).role = leader →
    σ.leader (V i).dur.term = some i → σ.term i = (V i).dur.term → es ≠ [] →
    (∀ e ∈ es, e.term = (V i).dur.term) →
    ∃ S', Takes S (atNode (nameOf i) (evLogStore ((V i).dur.log.length + 1) es)) S' ∧
      Sim cfg S' σ (annV V i (.store ((V i).dur.log.length + 1) es))

/-- **log.store, a follower's append** (`appendEntries`): the request in flight (`flight`, the
binding's `pending`, set by its `rpc.recv`: `sim_recvAppend`) is valid in the node's term (`AEok`),
its previous entry matches, its first `j` entries are in the log, which ends at `prev + j`; the node
stores the rest. (2026-11-30, helper sc: the request's fact is in `msgs`, the copy token of design note
§1's Iris part, `pending[n] = flight ∈ msgs`; `GC` keeps a pending request. Hook R5's flight token, lent
into the write window, says the write is the pending request's: `flight`, `AEok`, `prevMatch`,
`matchedUpTo` are `core.pendPre`'s `.fstore` facts of that request.) -/
abbrev sim_logStoreFollower.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i src : SID)
    (prev pt : Nat) (ents : RLog) (lci j : Nat),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → (V i).ann = none → (V i).role ≠ leader →
    σ.term i = (V i).dur.term →
    (V i).flight = some (aeFact src i (V i).dur.term prev pt ents lci) →
    aeFact src i (V i).dur.term prev pt ents lci ∈ S.msgs →
    AEok σ (V i).dur.term prev pt ents lci → prevMatch (V i).dur.log prev pt →
    matchedUpTo (V i).dur.log prev ents j → j < ents.length → (V i).dur.log.length = prev + j →
    ∃ S', Takes S (atNode (nameOf i) (evLogStore (prev + j + 1) (ents.drop j))) S' ∧
      Sim cfg S' σ (annV V i (.store (prev + j + 1) (ents.drop j)))

/-- **log.delete, a follower's truncation** (`appendEntries`'s `DeleteRange(prev + 1 + j, |log|)`):
as the follower's append, with a conflict at `prev + 1 + j` (helper sc: with the request's fact in
`msgs`, as there). -/
abbrev sim_logDelete.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i src : SID)
    (prev pt : Nat) (ents : RLog) (lci j : Nat) (commit : Option Nat),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → (V i).ann = none → σ.term i = (V i).dur.term →
    (V i).flight = some (aeFact src i (V i).dur.term prev pt ents lci) →
    aeFact src i (V i).dur.term prev pt ents lci ∈ S.msgs →
    AEok σ (V i).dur.term prev pt ents lci → prevMatch (V i).dur.log prev pt →
    matchedUpTo (V i).dur.log prev ents j → j < ents.length →
    prev + 1 + j ≤ (V i).dur.log.length →
    github_com.hashicorp.raft.proto.termAt (V i).dur.log (prev + 1 + j) ≠ github_com.hashicorp.raft.proto.termAt ents (j + 1) →
    let ev := evLogDelete (prev + 1 + j) (V i).dur.log.length 1
    let ev := match commit with
      | none => ev
      | some c => { ev with has := ev.has ||| fCommit, commit := c }
    ∃ S', Takes S (atNode (nameOf i) ev) S' ∧ Sim cfg S' σ (annV V i (.del (prev + 1 + j) (V i).dur.log.length))

/-- **The write is made** (the store's commit, inside raft's atomic update): `Sim` follows the
protocol's step (the ghost step raft's atomic update fires, `σ'`, whose node `i` now holds the
written log) with the view's stores updated. No report: the checker's state is unchanged.
(2026-11-30, helper sc: with the step's facts, each what raft's ghost step at that commit gives in its
`core/` window: the invariant of the new state (`PInv σ'`, gprot's `Inv`); no leader log moved but the
node's own term's, by its append (`leaderAppend`: `llog T ++ es`; the other steps, `setTerm`,
`newTerm`, `grantVote`, `followerStore`, `truncate`, move none); no other node's vote moved
(`grantVote` is the node's own); and the vote of a `LastVoteTerm` write is recorded, for the
candidate `LastVoteCand` holds.) -/
abbrev sim_made.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ σ' : PState) (V : SID → NodeV) (i : SID) (w : Write),
    Sim cfg S σ V → PInv σ' → i ∈ σ.srvs → (V i).ann = some w → Grows σ σ' →
    σ'.log i = (w.apply (V i).dur).log → (∀ j, j ≠ i → σ'.srv j = σ.srv j) →
    σ'.term i ≤ (w.apply (V i).dur).term → (σ'.srv i).vterm ≤ (w.apply (V i).dur).vterm →
    (∀ T, σ'.llog T = σ.llog T ∨ (σ.leader T = some i ∧ T = (V i).dur.term ∧
      ∃ f es, w = .store f es ∧ σ'.llog T = σ.llog T ++ es)) →
    (∀ j T, j ≠ i → σ.votes j T = none → σ'.votes j T = none) →
    (∀ T, w = .vterm T → ∃ L b, σ'.votes i T = some ((V i).dur.vcand, L, b)) →
    Sim cfg S σ' (madeV V i)

/-- The boot report (`tracer.evBoot`: no snapshot, `snapIndex = snapTerm = 0`). -/
def evBoot (term vterm : Nat) (vfor : Str) (first last lt : Nat) : Event :=
  { has := fE ||| fTerm ||| fVoteTerm ||| fVoteFor ||| fFirstIndex ||| fLastIndex ||| fLastTerm |||
      fSnapIndex ||| fSnapTerm,
    e := go!"boot", term := term, voteTerm := vterm, voteFor := vfor, firstIndex := first,
    lastIndex := last, lastTerm := lt, snapIndex := 0, snapTerm := 0 }

/-- **boot** (the server goroutine, `Tracer.Boot` before `NewRaft`; B 129-144 `Boot`'s first arm,
`n ∉ ready`, with `Recovered` against the model's `Init`): the node, not yet booted, with nothing
announced, reports what its stores hold (`Boot` reads them: its term, vote, the log's first index `1`,
last index and term; on a first start the bootstrapped state, term 1, no vote, the configuration
entry); the node becomes ready. It has no request in flight (`Tracer.flight` starts empty: no
`rpc.recv` before `NewRaft`; `Replied` clears `pending` at a boot, B 596). (2026-11-30, helper sc.) -/
abbrev sim_boot.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i : SID),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∉ S.ready → (V i).dur.log ≠ [] → (V i).flight = none →
    ∃ S', Takes S (atNode (nameOf i) (evBoot (V i).dur.term (V i).dur.vterm (nameOf (V i).dur.vcand) 1
        (V i).dur.log.length (github_com.hashicorp.raft.proto.lastTerm (V i).dur.log))) S' ∧
      Sim cfg S' σ V ∧ nameOf i ∈ S'.ready

/-- **role leader** (`setState(Leader)`, the observer): the node, a reported candidate, leads its
term (raft's `leaderIs`, the observer's argument), with a quorum of grant tokens of that term (the
vote tally's response tokens, design note §2, R-vote) and its own vote recorded. -/
abbrev sim_roleLeader.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i : SID),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → (V i).ann = none → (V i).role = candidate →
    σ.leader (V i).dur.term = some i → σ.llog (V i).dur.term = (V i).dur.log →
    ⟨nameOf i, ((V i).dur.term : Int), nameOf i⟩ ∈ S.votes →
    (∃ Q : List SID, Q.Nodup ∧ (∀ j ∈ Q, j ∈ σ.srvs ∧ j ≠ i ∧
        TokOk S (.fact (grantFactOf j i (V i).dur.term))) ∧ σ.srvs.length < 2 * (Q.length + 1)) →
    ∃ S', Takes S (atNode (nameOf i) (evRole leader)) S' ∧
      Sim cfg S' σ (upd V i { V i with role := leader })

/-- **role follower / candidate** (the observer, or `syncRole`): no guard but, for a candidate the
TimeoutNow's (`tn`, whose fact `Sim` keeps). -/
abbrev sim_roleOther.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i : SID) (r : Str),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → (r = follower ∨ r = candidate) →
    ∃ S', Takes S (atNode (nameOf i) (evRole r)) S' ∧ Sim cfg S' σ (upd V i { V i with role := r })

/-- **rpc.fail, rpc.recv of a TimeoutNow** (no step, B 565), and the TimeoutNow request's token. -/
abbrev sim_noStep.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i : SID) (ev : Event),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs →
    (ev.e = go!"rpc.fail" ∨ (ev.e = go!"rpc.recv" ∧ ev.kind = go!"timeoutnow" ∧
      TokOk S (.fact { type := go!"timeoutnow", src := ev.src, dst := nameOf i }))) →
    ev.has &&& fE ≠ 0 → ev.bad = 0 → ev.has &&& fKind ≠ 0 →
    ∃ S', Takes S (atNode (nameOf i) ev) S' ∧ Sim cfg S' σ V

/-- **rpc.reply, an append's success** (deliverOne or `flushReply`): the reply's request is the one in
flight, raft answered it in the node's term with its log holding the request (raft's `ackIs` and the
response's freshness, design note §2, R-fresh), and the commit reported is within the request's (or
already the node's). The reply's token is the ack fact. -/
abbrev sim_replyAppendOk.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i src : SID)
    (prev pt : Nat) (ents : RLog) (lci c : Nat) (k : Nat),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → (V i).ann = none → S.cfg.server[k]? = some (nameOf i) →
    (V i).flight = some (aeFact src i (V i).dur.term prev pt ents lci) →
    σ.term i = (V i).dur.term → AEok σ (V i).dur.term prev pt ents lci →
    agree (V i).dur.log (σ.llog (V i).dur.term) (prev + ents.length) →
    (c ≤ lci ∧ c ≤ prev + ents.length ∨ (c : Int) ≤ S.commitIndex[k]!) →
    ∃ S', Takes S (atNode (nameOf i)
        (evReply go!"append" (nameOf src) (aeReqOf (V i).dur.term prev pt ents lci)
          (aeRespOf (V i).dur.term true) c)) S' ∧
      Sim cfg S' σ (upd V i { V i with flight := none }) ∧
      TokOk S' (.fact (ackFactOf i src (V i).dur.term (prev + ents.length)))

/-- **rpc.return, a granted vote** (the election goroutine): the voter's grant token, or the node past
the request's term. -/
abbrev sim_returnVote.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i j : SID) (T li lt rt : Nat),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs → j ∈ σ.srvs → TokOk S (.fact (grantFactOf j i T)) →
    ∃ S', Takes S (atNode (nameOf i)
        (evReturn go!"vote" (nameOf j) (rvReqOf T li lt) (rvRespOf rt true))) S' ∧ Sim cfg S' σ V

/-- **rpc.return, an append's success**: the follower's ack token covering the request, and the node
led the request's term (its send was taken, `FromLed`: leaders only grow; needed where `GC` removed
the ack, whose fallback, the node past the term, follows from `Over` of the node's own term). -/
abbrev sim_returnAppend.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i j : SID) (kind : Str)
    (T prev pt : Nat) (ents : RLog) (lci rt : Nat),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs → j ∈ σ.srvs → (kind = go!"append" ∨ kind = go!"heartbeat") →
    TokOk S (.fact (ackFactOf j i T (prev + ents.length))) → ⟨nameOf i, (T : Int)⟩ ∈ S.leaders →
    ∃ S', Takes S (atNode (nameOf i)
        (evReturn kind (nameOf j) (aeReqOf T prev pt ents lci) (aeRespOf rt true))) S' ∧ Sim cfg S' σ V

/-- **rpc.return, unguarded** (B 416-437): a pre-vote's or a TimeoutNow's return (any request and
response the tracer reports), a refused vote, a failed append or heartbeat. No step. -/
abbrev sim_returnFree.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i : SID) (kind peer : Str)
    (req : Req) (resp : Resp),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs →
    (kind = go!"prevote" ∨ kind = go!"timeoutnow" ∨
      (kind = go!"vote" ∧ ∃ rt, resp = rvRespOf rt false) ∨
      ((kind = go!"append" ∨ kind = go!"heartbeat") ∧ ∃ rt, resp = aeRespOf rt false)) →
    ∃ S', Takes S (atNode (nameOf i) (evReturn kind peer req resp)) S' ∧ Sim cfg S' σ V

/-- **rpc.send, a vote request** (B 311, the election goroutine): the request's fact is the node's
reported election (its token, minted at `StartElection`: `sim_stableSetElect`), or its term is over.
No step. -/
abbrev sim_sendVote.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i j : SID) (T li lt : Nat),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → TokOk S (.fact (voteFactOf i T li lt)) →
    ∃ S', Takes S (atNode (nameOf i) (evSend go!"vote" (nameOf j) (rvReqOf T li lt))) S' ∧
      Sim cfg S' σ V

/-- **rpc.send, a pre-vote request** (B 317-321, `preElectSelf`'s goroutines): unguarded with
pre-vote on (raft sends pre-votes only then); the fact is added iff it is the node's current
pre-vote request (a late send of an abandoned round adds none). -/
abbrev sim_sendPrevote.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i j : SID) (T li lt : Nat),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → cfg.preVote = true →
    ∃ S', Takes S (atNode (nameOf i) (evSend go!"prevote" (nameOf j) (rvReqOf T li lt))) S' ∧
      Sim cfg S' σ V

/-- **rpc.send, a TimeoutNow** (B 324, `leadershipTransfer`, run only by a leader): the node has a
reported leadership (`FromLed`'s record; stable, leaders only grow: raft's `leaderIs` with the role
reported, R6), to another server. The token is the TimeoutNow fact (never garbage). -/
abbrev sim_sendTimeoutNow.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i j : SID) (T : Int),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → j ∈ σ.srvs → j ≠ i → ⟨nameOf i, T⟩ ∈ S.leaders →
    ∃ S', Takes S (atNode (nameOf i) (evSend go!"timeoutnow" (nameOf j) {})) S' ∧ Sim cfg S' σ V ∧
      TokOk S' (.fact { type := go!"timeoutnow", src := nameOf i, dst := nameOf j })

/-- **rpc.recv, an append request** (deliverOne, B 590): no step; the request is the node's pending
one (`flight`). (That it is still a fact, while its reply is pending, is the Iris part's copy
token, design note §1.) -/
abbrev sim_recvAppend.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i src : SID)
    (T prev pt : Nat) (ents : RLog) (lci : Nat),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs →
    ∃ S', Takes S (atNode (nameOf i) (evRecv go!"append" (nameOf src) (aeReqOf T prev pt ents lci))) S' ∧
      Sim cfg S' σ (upd V i { V i with flight := some (aeFact src i T prev pt ents lci) })

/-- **rpc.reply, a TimeoutNow** (B 369-371): `TimeoutNow` if the node is in `tn`, which it then is
as a reported candidate (raft's handler makes it a candidate before `Respond`; the observer reports
the change, and with it the `TimeoutNow` step, before the reply: `observe` flushes the reply only
when raft changed role after answering, and then `tn` was cleared by the role report). -/
abbrev sim_replyTimeoutNow.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i : SID) (src : Str),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → (nameOf i ∈ S.tn → (V i).role = candidate) →
    ∃ S', Takes S (atNode (nameOf i) (evReplyTN src)) S' ∧ Sim cfg S' σ V

/-- **rpc.reply, a vote** (B 349-357), the commit not moved (`cm` within the node's reported commit;
the moved case, `LateCommit`, needs the leader's commit provenance, R4: `sim_replyVoteMoved`):
granted, the node's own vote for `c` in `T` is recorded (`SetVoteTerm` was taken before raft
answered: R5's freshness, the stored `LastVoteTerm`/`LastVoteCand`), and the grant fact is minted;
refused, the response's term is the node's (R5). -/
abbrev sim_replyVote.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i c : SID) (T li lt rt cm k : Nat)
    (g : Bool),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → S.cfg.server[k]? = some (nameOf i) →
    (cm : Int) ≤ S.commitIndex[k]! →
    (g = true → ⟨nameOf i, (T : Int), nameOf c⟩ ∈ S.votes ∧ ∃ L b, σ.votes i T = some (c, L, b)) →
    (g = false → (V i).ann = none ∧ rt ≤ (V i).dur.term) →
    ∃ S', Takes S (atNode (nameOf i) (evReply go!"vote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)) S' ∧
      Sim cfg S' σ V ∧ (g = true → TokOk S' (.fact (grantFactOf i c T)))

/-! ### The laws that commit (stated; their proofs need `Track`'s safety argument and more of
`Sim`, see `/shared/tmp/i68h2/sb/SHARED.md`: not proved yet) -/

/-- **A leader's commit, as the binding sees it** (`LedCommit(n, c)`, B 225-228), from the tokens R4
gives (`ledCommit γ rc i T c`: a quorum of the configuration whose members other than the leader
acknowledged `≥ c` in `T`, each with its response annotation, which is the ack fact's token). The
leader counts itself (`Acked` starts with `[i]`). -/
def AckQuorum (S : State) (σ : PState) (i : SID) (T c : Nat) : Prop :=
  ∃ Q : List SID, Q.Nodup ∧
    (∀ j ∈ Q, j ∈ σ.srvs ∧ j ≠ i ∧ ∃ m, c ≤ m ∧ TokOk S (.fact (ackFactOf j i T m))) ∧
    σ.srvs.length < 2 * (Q.length + 1)

/-- **rpc.send, an append or heartbeat** (B 327, `FromLed` + `SendAppendWithCommit`; the replicator
and the heartbeat goroutine): the node leads `T` (reported, and raft's `leaderIs`), the request is a
valid AppendEntries of `T` (`aeValid`, which with `Sim.ledLog` makes it a slice of `ledLog[T]`), and
its `LeaderCommitIndex` is `0`, or already the node's reported commit, or a leader commit of `T`
with a quorum of acks (R4's `cidxProv` of `setupAppendEntries`, leader disjunct). The send's copy
token (the `done` count) is the Iris part's. -/
abbrev sim_sendAppend.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i j : SID) (kind : Str)
    (T prev pt : Nat) (ents : RLog) (lci k : Nat),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → j ∈ σ.srvs → j ≠ i →
    (kind = go!"append" ∨ kind = go!"heartbeat") → S.cfg.server[k]? = some (nameOf i) →
    ⟨nameOf i, (T : Int)⟩ ∈ S.leaders → σ.leader T = some i → AEok σ T prev pt ents lci →
    (lci = 0 ∨ (lci : Int) ≤ S.commitIndex[k]! ∨
      (github_com.hashicorp.raft.proto.termAt (σ.llog T) lci = T ∧ AckQuorum S σ i T lci)) →
    ∃ S', Takes S (atNode (nameOf i) (evSend kind (nameOf j) (aeReqOf T prev pt ents lci))) S' ∧
      Sim cfg S' σ V

/-- **fsm.apply** (B 478, the FSM goroutine): the entry `idx` of the node's log is a command, the
next command after the last one applied (raft's `isFSM.Apply`: `k0 < k`, `noCmdBetween`, `durLb`),
within the commit `c` the tracer reads (`CommitIndex()`, R4's `cidxProv`): `c` is already the
node's reported commit, or a leader commit of the node's term with a quorum of acks, or a follower
commit within the pending request's `LeaderCommitIndex` (`SeeCommit`'s third arm, which also needs
the request's entries in the log: R5's flight identity in the follower disjunct). -/
abbrev sim_fsmApply.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i : SID) (idx c k : Nat) (e : PEntry),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → S.cfg.server[k]? = some (nameOf i) →
    (V i).applied < idx → idx ≤ c → ent (V i).cur.log idx = some e → e.kind = kCommand →
    (∀ q, (V i).applied < q → q < idx → ∀ e', ent (V i).cur.log q = some e' → e'.kind ≠ kCommand) →
    ((c : Int) ≤ S.commitIndex[k]! ∨
      (github_com.hashicorp.raft.proto.termAt (V i).cur.log c = (V i).cur.term ∧
        ⟨nameOf i, ((V i).cur.term : Int)⟩ ∈ S.leaders ∧ AckQuorum S σ i (V i).cur.term c) ∨
      (∃ src T prev pt ents lci, (V i).flight = some (aeFact src i T prev pt ents lci) ∧
        aeFact src i T prev pt ents lci ∈ S.msgs ∧ T = (V i).cur.term ∧ c ≤ lci ∧
        AEok σ T prev pt ents lci ∧ agree (V i).cur.log (σ.llog T) (prev + ents.length))) →
    ∃ S', Takes S (atNode (nameOf i) (evApply idx e c)) S' ∧
      Sim cfg S' σ (upd V i { V i with applied := idx })

/-- **rpc.reply, a vote or pre-vote whose commit moved** (B 353 `LateCommit`): as the unmoved laws,
the reported commit `cm` above the node's, a leader commit of its term (R4: a leader's `cidxProv`). -/
abbrev sim_replyVoteMoved.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i c : SID) (kind : Str)
    (T li lt rt cm k : Nat) (g : Bool),
    Sim cfg S σ V → PInv σ → i ∈ σ.srvs → nameOf i ∈ S.ready → S.cfg.server[k]? = some (nameOf i) →
    (kind = go!"vote" ∨ kind = go!"prevote") →
    (g = true → kind = go!"vote" → ⟨nameOf i, (T : Int), nameOf c⟩ ∈ S.votes) →
    (g = true → kind = go!"prevote" → c ≠ i ∧ (V i).dur.term ≤ T ∧ upToDate li lt (V i).cur.log) →
    (V i).ann = none → rt ≤ (V i).dur.term →
    github_com.hashicorp.raft.proto.termAt (V i).cur.log cm = (V i).cur.term →
    ⟨nameOf i, ((V i).cur.term : Int)⟩ ∈ S.leaders → AckQuorum S σ i (V i).cur.term cm →
    ∃ S', Takes S (atNode (nameOf i) (evReply kind (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)) S' ∧
      Sim cfg S' σ V

/-- **GC keeps `Sim`, and breaks nothing** (B 622-629; `Checker.next`'s `gcLoop`): it forgets only
facts (`msgs`, `done`) and leader logs of terms over; the per-node fields, leaders and votes stay, so
the invariants `violated` tests are unchanged. -/
abbrev sim_gc.law : Prop :=
  ∀ (cfg : Config) (S S' : State) (σ : PState) (V : SID → NodeV),
    Sim cfg S σ V → S.gc = .ok S' → Sim cfg S' σ V ∧ violated S' = violated S

/-! ## GC's frame (proved) -/

/-- `GC` changes only `ledLog`, `msgs` and `done`. -/
theorem gc_frame (S S' : State) (h : S.gc = .ok S') :
    S' = { S with ledLog := S'.ledLog, msgs := S'.msgs, done := S'.done } := by
  unfold State.gc at h
  cases hg : S.garbage with
  | error e => rw [hg] at h; cases h
  | ok g =>
    rw [hg] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases h
    rfl

/-- `GC` keeps the invariants `violated` tests (`ElectionSafety`, `OneVotePerTerm`, `viol`). -/
theorem violated_gc (S S' : State) (h : S.gc = .ok S') : violated S' = violated S := by
  rw [gc_frame S S' h]
  rfl

/-- `GC` keeps the leaders, the votes and every node's fields. -/
theorem gc_keeps (S S' : State) (h : S.gc = .ok S') :
    S'.leaders = S.leaders ∧ S'.votes = S.votes ∧ S'.currentTerm = S.currentTerm ∧
    S'.log = S.log ∧ S'.role = S.role ∧ S'.pending = S.pending ∧ S'.commitIndex = S.commitIndex ∧
    S'.chain = S.chain ∧ S'.viol = S.viol ∧ S'.tn = S.tn ∧ S'.cfg = S.cfg := by
  rw [gc_frame S S' h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `GC` keeps the commit summaries. -/
theorem gc_keeps_termLen (S S' : State) (h : S.gc = .ok S') : S'.termLen = S.termLen := by
  rw [gc_frame S S' h]

/-- `GC`'s leader logs are a sublist of the old ones (it drops the terms that are over). -/
theorem gc_ledLog_sub (S S' : State) (h : S.gc = .ok S') : S'.ledLog ⊆ S.ledLog := by
  unfold State.gc at h
  cases hg : S.garbage with
  | error e => rw [hg] at h; cases h
  | ok g =>
    rw [hg] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases h
    intro p hp
    exact (List.mem_filter.mp hp).1

/-- `GC`'s leader logs are a sublist of the old ones, in order. -/
theorem gc_ledLog_sublist (S S' : State) (h : S.gc = .ok S') : S'.ledLog.Sublist S.ledLog := by
  unfold State.gc at h
  cases hg : S.garbage with
  | error e => rw [hg] at h; cases h
  | ok g =>
    rw [hg] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases h
    exact List.filter_sublist

/-- A point of `f.with t v` is `(t, v)` or one of `f`'s. -/
theorem termFn_with_mem {α : Type} : ∀ (f : TermFn α) (t : Int) (v : α) (p : Int × α),
    p ∈ f.with t v → p = (t, v) ∨ p ∈ f := by
  intro f
  induction f with
  | nil => intro t v p h; simp [TermFn.with] at h; exact Or.inl h
  | cons q qs ih =>
    intro t v p h
    unfold TermFn.with at h
    split at h
    · rcases List.mem_cons.1 h with h | h
      · exact Or.inl h
      · split at h
        · exact Or.inr (List.mem_cons_of_mem _ h)
        · exact Or.inr h
    · rcases List.mem_cons.1 h with h | h
      · exact Or.inr (h ▸ List.mem_cons_self)
      · rcases ih t v p h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (List.mem_cons_of_mem _ h')

/-- `TermFn.with` keeps the terms increasing. -/
theorem termFn_with_sorted {α : Type} : ∀ (f : TermFn α) (t : Int) (v : α),
    f.Pairwise (fun a b => a.1 < b.1) → (f.with t v).Pairwise (fun a b => a.1 < b.1) := by
  intro f
  induction f with
  | nil => intro t v _; simp [TermFn.with]
  | cons q qs ih =>
    intro t v h
    rw [List.pairwise_cons] at h
    unfold TermFn.with
    split
    · rename_i hle
      split
      · rename_i heq
        refine List.pairwise_cons.2 ⟨fun x hx => ?_, h.2⟩
        have := h.1 x hx; omega
      · rename_i hne
        refine List.pairwise_cons.2 ⟨fun x hx => ?_, List.pairwise_cons.2 h⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · have := h.1 x hx; omega
    · rename_i hlt
      refine List.pairwise_cons.2 ⟨fun x hx => ?_, ih t v h.2⟩
      rcases termFn_with_mem qs t v x hx with rfl | hx
      · simp only; omega
      · exact h.1 x hx

/-- In increasing terms, `f.with t v`'s one point at `t` is `(t, v)`. -/
theorem termFn_with_key {α : Type} : ∀ (f : TermFn α) (t : Int) (v : α),
    f.Pairwise (fun a b => a.1 < b.1) → ∀ p ∈ f.with t v, p.1 = t → p = (t, v) := by
  intro f
  induction f with
  | nil => intro t v _ p hp _; simpa [TermFn.with] using hp
  | cons q qs ih =>
    intro t v h p hp hpt
    rw [List.pairwise_cons] at h
    unfold TermFn.with at hp
    split at hp
    · rename_i hle
      rcases List.mem_cons.1 hp with hp | hp
      · exact hp
      · split at hp
        · rename_i heq
          have := h.1 p hp; omega
        · rename_i hne
          rcases List.mem_cons.1 hp with rfl | hp
          · exact absurd hpt hne
          · have := h.1 p hp; omega
    · rename_i hlt
      rcases List.mem_cons.1 hp with rfl | hp
      · omega
      · exact ih t v h.2 p hp hpt

/-- `LogInv` with fewer leader logs. -/
theorem LogInv.ledLog_sub {S S' : State} {σ : PState} {V : SID → NodeV} (h : LogInv S σ V)
    (hs : S'.ledLog.Sublist S.ledLog) : LogInv S' σ V where
  lm := h.lm
  annLead := h.annLead
  ledAnn := fun ℓ hℓ f es ha hl p hp => h.ledAnn ℓ hℓ f es ha hl p (hs.subset hp)
  ledSorted := h.ledSorted.sublist hs

/-- `GC`'s facts are a sublist of the old ones. -/
theorem gc_msgs_sub (S S' : State) (h : S.gc = .ok S') : S'.msgs ⊆ S.msgs := by
  unfold State.gc at h
  cases hg : S.garbage with
  | error e => rw [hg] at h; cases h
  | ok g =>
    rw [hg] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases h
    intro m hm
    exact (List.mem_filter.mp hm).1

/-- An element of `filterM`'s result is in the accumulator or satisfies the filter. -/
theorem foldlM_filter_mem {α : Type} (f : α → EvalM Bool) (y : α) :
    ∀ (xs acc g : List α),
      xs.foldlM (fun out x => do if (← f x) then pure (out ++ [x]) else pure out) acc = .ok g →
      y ∈ g → y ∈ acc ∨ f y = .ok true := by
  intro xs
  induction xs with
  | nil =>
    intro acc g h hy
    simp only [List.foldlM_nil, pure, Except.pure] at h
    cases h
    exact Or.inl hy
  | cons x xs ih =>
    intro acc g h hy
    rw [List.foldlM_cons] at h
    cases hfx : f x with
    | error e =>
      rw [hfx] at h
      cases h
    | ok b =>
      rw [hfx] at h
      cases b with
      | true =>
        rcases ih _ _ h hy with h1 | h1
        · rcases List.mem_append.mp h1 with h2 | h2
          · exact Or.inl h2
          · rw [List.mem_singleton] at h2
            subst h2
            exact Or.inr hfx
        · exact Or.inr h1
      | false =>
        exact ih _ _ h hy

/-- A TimeoutNow fact is never garbage (B 610). -/
theorem isGarbage_timeoutnow (S : State) (m : Fact) (h : m.type = go!"timeoutnow") :
    S.isGarbage m = .ok false := by
  unfold State.isGarbage
  rw [h]
  rfl

/-- Equal facts (`Fact.equal`) have the same type. -/
theorem Fact.equal_type {f g : Fact} (h : f.equal g = true) : f.type = g.type := by
  unfold Fact.equal at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1

/-- `GC` keeps every TimeoutNow fact. -/
theorem gc_keeps_timeoutnow (S S' : State) (h : S.gc = .ok S') (m : Fact) (hm : m ∈ S.msgs)
    (hty : m.type = go!"timeoutnow") : m ∈ S'.msgs := by
  unfold State.gc at h
  cases hg : S.garbage with
  | error e => rw [hg] at h; cases h
  | ok g =>
    rw [hg] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases h
    show m ∈ factsMinus S.msgs g
    unfold factsMinus
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    have hno : factsHas g m = false := by
      unfold factsHas
      rw [List.any_eq_false]
      intro g' hg' heq
      unfold State.garbage filterM at hg
      have hmem := foldlM_filter_mem S.isGarbage g' S.msgs [] g hg hg'
      have hty' : g'.type = go!"timeoutnow" := (Fact.equal_type heq).trans hty
      rw [isGarbage_timeoutnow S g' hty'] at hmem
      simp at hmem
    simp [hno]

/-- **`sim_gc.law` holds.** -/
theorem sim_gc : sim_gc.law := by
  intro cfg S S' σ V hS hgc
  obtain ⟨hL, hV, _hT, _hLog, _hR, _hP, _hC, hCh, hVi, hTn, hCfg⟩ := gc_keeps S S' hgc
  have hTL := gc_keeps_termLen S S' hgc
  refine ⟨?_, violated_gc S S' hgc⟩
  have hfr := gc_frame S S' hgc
  constructor
  · rw [hCfg]; exact hS.cfg
  · intro i hi
    obtain ⟨k, hk⟩ := hS.nodes i hi
    refine ⟨k, ?_⟩
    rw [hfr]
    exact hk
  · exact hS.log
  · exact hS.term
  · intro m hm; exact hS.facts m (gc_msgs_sub S S' hgc hm)
  · rw [hL]; exact hS.leaders
  · rw [hV]; exact hS.votes
  · intro p hp; exact hS.ledLog p (gc_ledLog_sub S S' hgc hp)
  · rw [hCh]; exact hS.chain
  · rw [hTL, hCh]; exact hS.termLen
  · rw [hVi]; exact hS.viol
  · rw [hL]; exact hS.leaderOk
  · have hSL : S'.srvLen = S.srvLen := by rw [hfr]
    rw [hSL, hCfg, hCh]; exact hS.srvLen
  · rw [hV]; exact hS.voteRec
  · intro n hn
    rw [hTn] at hn
    obtain ⟨m, hm, hty, hdst⟩ := hS.tn n hn
    exact ⟨m, gc_keeps_timeoutnow S S' hgc m hm hty, hty, hdst⟩
  · exact hS.logs.ledLog_sub (gc_ledLog_sublist S S' hgc)

end HraftSim
end EtcdGrove
end Perennial
