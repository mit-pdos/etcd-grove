/-
Lean-first (no Rocq counterpart).

# #68 H2: the report protocol in Iris (notes/hraft-antithesis-h2-refinement.md §4)

The bridge between the refinement's pure laws (`Sim/Defs.lean`: `Sim`, `TokOk`, `Takes`, the
`sim_<kind>.law`s) and the Go proofs of the collector (`Collector.Report`, over the abstract
`ReportProto` of `collector/Proto.lean`) and of the tracer (its sink and wrappers).

**The ghost state** (`AntNames`, per deployment `AntCtx`: the names, the checker's configuration and
the servers `ids`, node `k + 1` being `ids[k]`):
- `coll`: the collector's nodes table and the checker's state, one half in the collector's lock (`antG`,
  the protocol's `G`), the other in the invariant;
- `view i`: node `i`'s view (`NodeV`), one half with its tracer (the sink's lock), the other in the
  invariant;
- `slot i`: node `i`'s report slot `(r, w)` (its tracer has registered `r` reports; `w`: the last one's
  answer is not claimed), one half with its tracer;
- `tk i`: the number of node `i`'s reports taken (`mono_nat`, authority in the invariant; `taken` is a
  lower bound);
- `reg i`: node `i`'s registered reports, `s ↦ (ev, v', nt)` (persistent elements: `sent`);
- `tok`: the tokens minted (`Tok`, persistent elements `tokF`), each `TokOk` in the checker's state.
- `cp`: the append requests' copy tickets (`CpT`, exclusive elements `cpTk`), counted against the checker's
  `done` (`CopyOk`; helper cp).
- `app i` (helper fa): node `i`'s FSM position, one half in its report state (`v.applied`), the other in the
  traced FSM's state (`appH`).

**The invariant** `antInv` (namespace `antN`, outside `storeN`, so raft's image law may open it inside a store's
atomic update): some `X : AntSt` (the nodes table, the checker's state `S`, a protocol state `σ`, the
views `V`, the tokens `Tm`) with `Sim cfg S σ V` and `PInv σ`; per node, its slot: idle, a **deposit** (a
registered report not yet taken: the tracer's view half, its token premises, and the report's
acceptance `AccOk`, from the pure laws, with its protocol premise `A σ`, stable under `σ`'s growth), or
an **answer** (taken: the tracer's view half at its new value, the minted tokens).

`σ` is the invariant's own copy of the protocol state: it moves by `ant_sync` (to a later state that
keeps every node's log, own leader logs, and term within its view) and at a write's commit
(`ant_made`, `sim_madeH.law`). Relating it to `gprot`'s authoritative state is raft-side (see
`ant_sync`'s docstring).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.collector.Proto
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Proto.Countable
public import Dsverify.Proof.github_com.hashicorp.raft.iface.Stores
public import Dsverify.Proof.github_com.hashicorp.raft.iface.Hooks
public import Dsverify.Proof.github_com.hashicorp.raft.gprot.Lb

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftAnt

open Iris Iris.BI HraftCheck HraftSim HraftCollect
open github_com.hashicorp.raft github_com.hashicorp.raft.proto

/-! ## Pure: a report's acceptance, the protocol's moves, the extra laws -/

/-- **A report's protocol premise `A` is stable** while node `i` (view `v`) waits: it survives every
move of `σ` that keeps node `i` (`NodeKeeps`). -/
def AStable (i : SID) (v : NodeV) (A : PState → Prop) : Prop :=
  ∀ σ σ', A σ → GrowsH σ σ' → NodeKeeps i v.dur σ σ' → A σ'

/-- **A report's protocol premise `A` is stable from any lower bound** (`AStableT`): it holds of every
later state whose node `i` keeps its term and vote term within its view's stores. What a premise read
from raft's persistent facts satisfies (a leader, a valid request, a server: history), so that the
tracer, holding a lower bound `σ1` with `A σ1` (`gprot.psLb`), registers on the state the invariant
synced to (`ant_register_sync`). -/
def AStableT (i : SID) (v : NodeV) (A : PState → Prop) : Prop :=
  ∀ σ σ', A σ → GrowsH σ σ' → σ'.term i ≤ v.dur.term → (σ'.srv i).vterm ≤ v.dur.vterm → A σ'

theorem AStableT.aStable {i : SID} {v : NodeV} {A : PState → Prop} (h : AStableT i v A) :
    AStable i v A :=
  fun σ σ' hA hg hk => h σ σ' hA hg hk.2.2.1 hk.2.2.2.1

/-- **A report's acceptance** (node `i`, at view `v`, event `ev`): in every checker state `S` related by
`Sim` (with the protocol at `σ`, `PInv σ` and, helper fx, `RunInv σ`, `A σ`, and the views `V` with `V i = v`) in which its token premises
`toks` hold, the checker takes `ev`, to a state related with `i`'s view `v'`, where the tokens `nt` hold.
What a `sim_<kind>.law` gives for each event kind (`accOk_*` below). -/
def AccOk (cfg : Config) (i : SID) (v : NodeV) (ev : Event) (v' : NodeV) (toks nt : List Tok)
    (A : PState → Prop) : Prop :=
  ∀ (S : State) (σ : PState) (V : SID → NodeV), Sim cfg S σ V → PInv σ → RunInv σ → i ∈ σ.srvs → V i = v →
    (∀ t ∈ toks, TokOk S t) → A σ →
    ∃ S', Takes S ev S' ∧ Sim cfg S' σ (upd V i v') ∧ ∀ t ∈ nt, TokOk S' t

/-- **The tokens are stable** (design note §3): a token's meaning holds in every later state, but
across a restart (a `boot` of a ready node, B 110-127: it undoes its announced write's facts and votes,
`factsMinus`, `votesMinus`), which the tracer never reports (H2: no crash; a node's one boot is taken
before `Sim` holds of it). (2026-11-30, helper gl: the `boot` exclusion; as first stated, over every
event, the law was false. Helper bt: a first boot, of a node not ready, keeps them too.) -/
abbrev tok_stable.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (ev : Event) (S' : State) (t : Tok),
    Sim cfg S σ V → PInv σ → (ev.e ≠ go!"boot" ∨ ev.node ∉ S.ready) → Takes S ev S' → TokOk S t → TokOk S' t

/-- (helper bt) **Only the reporting node becomes ready** at a take (but a ready node's boot): what keeps the
invariant's `ReadyOk` (a node is ready only once it has a report taken). -/
abbrev ready_step.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (ev : Event) (S' : State),
    Sim cfg S σ V → PInv σ → (ev.e ≠ go!"boot" ∨ ev.node ∉ S.ready) → Takes S ev S' →
    ∀ x ∈ S'.ready, x ∈ S.ready ∨ x = ev.node

/-- (helper bt) **Node `i`'s boot report** at its view `v` (`sim_boot.law`'s event: what its stores hold, the
log's first index `1`). -/
def bootEv (i : SID) (v : NodeV) : Event :=
  atNode (nameOf i) (evBoot v.dur.term v.dur.vterm (nameOf v.dur.vcand) 1 v.dur.log.length (lastTerm v.dur.log))

/-! ## The copy count (helper sg, 2026-11-30: the interface; helper cp, 2026-11-30: the step law, the Iris part)

An append request's copies in flight are exclusive **tickets** `(j, m, id)` of a ghost map `Cm` in the
collector's invariant: one minted at each taken `rpc.send` of `m` to `j` (returned to the sender with its
answer, to travel with the request: raft's request annotation, `Proto/Hooks.lean`), shown at `j`'s
`rpc.recv` of it (deposited and returned with the answer) and spent at `j`'s `rpc.reply` to it (deposited,
not returned). `CopyOk S Cm`: for every server `j` not past `m`'s term, the tickets of `m` to `j` are at
most `Count(done[j], m)` (every such count is nonnegative: a reply, the only decrement, spends a ticket),
and a ticketed `m` is a fact, an append request to `j`. -/

/-- A ticket: the receiver, the request, an identity. -/
abbrev CpT := SID × Fact × Nat

/-- The number of tickets of `m` to `j`. -/
def cpN (Cm : GMap CpT Unit) (j : SID) (m : Fact) : Nat :=
  (Cm.domList.filter (fun x => decide (x.1 = j ∧ x.2.1 = m))).length

/-- **The copy count's invariant** (helper cp: over every request, not only the ticketed ones, so that a
send's ticket finds its count nonnegative; with the lengths `done` and the terms keep). -/
def CopyOk (S : State) (Cm : GMap CpT Unit) : Prop :=
  S.done.length = S.cfg.server.length ∧ S.currentTerm.length = S.cfg.server.length ∧
  ∀ j m, S.pos (nameOf j) < 0 ∨ S.currentTerm[posN S (nameOf j)]! > m.term ∨
    ((((cpN Cm j m : Nat) : Int) ≤ count (S.done[posN S (nameOf j)]!) m) ∧
      (0 < cpN Cm j m → m ∈ S.msgs ∧ m.type = go!"append" ∧ m.dst = nameOf j))

theorem cpN_pos {Cm : GMap CpT Unit} {j : SID} {m : Fact} {id : Nat}
    (h : Cm.lookup (j, m, id) = some ()) : 0 < cpN Cm j m := by
  unfold cpN
  apply List.length_pos_of_mem (a := (j, m, id))
  rw [List.mem_filter]
  refine ⟨(GMap.mem_dom_list Cm _).mpr (by show (Cm.lookup _).isSome; rw [h]; rfl), by simp⟩

/-- `ev` sends the append request `m` to `j` (a reported `rpc.send` of an append or heartbeat, B 583-588's
`done` bump). -/
def SendsAE (ev : Event) (j : SID) (m : Fact) : Prop :=
  ev.e = go!"rpc.send" ∧ (ev.kind = go!"append" ∨ ev.kind = go!"heartbeat") ∧ ev.peer = nameOf j ∧
    appendFact ev.node ev.peer ev.req = .ok m

/-- `ev` is node `j`'s reply to the append request `m` (B 583-584's `done` decrement). -/
def RepliesAE (ev : Event) (j : SID) (m : Fact) : Prop :=
  ev.e = go!"rpc.reply" ∧ ev.kind = go!"append" ∧ ev.node = nameOf j ∧ appendFact ev.src ev.node ev.req = .ok m

open Classical in
/-- **The copy count's step law** (design note §4's `cp_step`; proved, `Proto/Laws.lean`'s
`cp_step_holds`): a take (no boot, no snapshot) keeps `CopyOk` for tickets that only grow by the send's
one and shrink by the reply's one. What it rests on: `done` is written only by `Replied` (the send's
bump, the reply's decrement) and `GC` (which drops a counted copy only of a term its node has left,
`gc_keeps_counted`), and terms only rise (`StepMono`). -/
abbrev cp_step.law : Prop :=
  ∀ (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (ev : Event) (S' : State)
    (Cm Cm' : GMap CpT Unit),
    Sim cfg S σ V → PInv σ → (ev.e ≠ go!"boot" ∨ ev.node ∉ S.ready) → ev.kind ≠ go!"snapshot" → Takes S ev S' →
    CopyOk S Cm →
    (∀ j m, cpN Cm' j m + (if RepliesAE ev j m then 1 else 0) ≤
      cpN Cm j m + (if SendsAE ev j m then 1 else 0)) →
    (∀ j m, RepliesAE ev j m → 0 < cpN Cm j m) →
    CopyOk S' Cm'

/-- **A report's tickets** `(cin, keep, mint)`: the ticket it deposits (shown at a receive, spent at a
reply), whether the answer gives it back, and the ticket the answer mints (`(j, m)`, of a send). -/
abbrev CpIO := Option CpT × Bool × Option (SID × Fact)

/-- No ticket in, none out. -/
def cpNone : CpIO := (none, true, none)

/-- **A report's tickets fit its event**: no snapshot; a ticket is minted exactly for the send's request;
a reply spends a ticket of its request. -/
def CpOk (ev : Event) (c : CpIO) : Prop :=
  ev.kind ≠ go!"snapshot" ∧ (∀ j m, SendsAE ev j m ↔ c.2.2 = some (j, m)) ∧
    (∀ j m, RepliesAE ev j m → c.2.1 = false ∧ ∃ id, c.1 = some (j, m, id))

/-- No ticket fits a report that is no append request's send or reply (and no snapshot's). -/
theorem cpOk_none {ev : Event} (hk : ev.kind ≠ go!"snapshot") (hs : ev.e ≠ go!"rpc.send")
    (hr : ev.e ≠ go!"rpc.reply") : CpOk ev cpNone :=
  ⟨hk, fun _ _ => ⟨fun h => absurd h.1 hs, fun h => by cases h⟩, fun _ _ h => absurd h.1 hr⟩

/-- **A report's acceptance, with its ticket** (`AccOk` where the copy count holds and the deposited
ticket `cin` is in it: what a receive's acceptance needs, `Proto/Laws.lean`'s `accOkC_recvAppend`). -/
def AccOkC (cfg : Config) (i : SID) (v : NodeV) (ev : Event) (v' : NodeV) (toks nt : List Tok)
    (A : PState → Prop) (cin : Option CpT) : Prop :=
  ∀ (S : State) (σ : PState) (V : SID → NodeV) (Cm : GMap CpT Unit), Sim cfg S σ V → PInv σ →
    RunInv σ → i ∈ σ.srvs → V i = v → (∀ t ∈ toks, TokOk S t) → A σ → CopyOk S Cm →
    (∀ x, cin = some x → Cm.lookup x = some ()) →
    ∃ S', Takes S ev S' ∧ Sim cfg S' σ (upd V i v') ∧ ∀ t ∈ nt, TokOk S' t

theorem AccOk.c {cfg : Config} {i : SID} {v : NodeV} {ev : Event} {v' : NodeV} {toks nt : List Tok}
    {A : PState → Prop} (h : AccOk cfg i v ev v' toks nt A) (cin : Option CpT) :
    AccOkC cfg i v ev v' toks nt A cin :=
  fun S σ V _ hS hP hR hi hV ht hA _ _ => h S σ V hS hP hR hi hV ht hA

/-! ### Counting tickets -/

theorem filter_len_congr {α : Type} (p : α → Bool) {l1 l2 : List α} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (h : ∀ x, x ∈ l1 ↔ x ∈ l2) : (l1.filter p).length = (l2.filter p).length :=
  (((List.perm_ext_iff_of_nodup h1 h2).2 h).filter p).length_eq

theorem cpN_insert (Cm : GMap CpT Unit) (x : CpT) (hx : Cm.lookup x = none) (j : SID) (m : Fact) :
    cpN (Cm.insert x ()) j m = cpN Cm j m + (if x.1 = j ∧ x.2.1 = m then 1 else 0) := by
  unfold cpN
  have hnd : (x :: Cm.domList).Nodup := by
    refine List.nodup_cons.2 ⟨fun h => ?_, GMap.nodup_dom_list Cm⟩
    have h' := (GMap.mem_dom_list Cm x).1 h
    have : (Cm.lookup x).isSome = true := h'
    rw [hx] at this; cases this
  rw [filter_len_congr _ (GMap.nodup_dom_list _) hnd (fun y => by
      rw [GMap.mem_dom_list, List.mem_cons, GMap.mem_dom_list]
      show ((Cm.insert x ()).lookup y).isSome = true ↔ y = x ∨ (Cm.lookup y).isSome = true
      by_cases e : x = y
      · subst e; rw [GMap.lookup_insert]; simp
      · rw [GMap.lookup_insert_ne _ _ e]; simp [Ne.symm e])]
  rw [List.filter_cons]
  by_cases hp : x.1 = j ∧ x.2.1 = m
  · simp [hp]
  · simp [hp]

theorem cpN_delete (Cm : GMap CpT Unit) (x : CpT) (hx : Cm.lookup x = some ()) (j : SID) (m : Fact) :
    cpN (Cm.delete x) j m + (if x.1 = j ∧ x.2.1 = m then 1 else 0) = cpN Cm j m := by
  have hx' : (Cm.delete x).lookup x = none := GMap.lookup_delete Cm x
  have hins : ∀ y, ((Cm.delete x).insert x ()).lookup y = Cm.lookup y := by
    intro y
    by_cases e : x = y
    · subst e; rw [GMap.lookup_insert, hx]
    · rw [GMap.lookup_insert_ne _ _ e, GMap.lookup_delete_ne _ e]
  rw [← cpN_insert _ x hx' j m]
  unfold cpN
  apply filter_len_congr _ (GMap.nodup_dom_list _) (GMap.nodup_dom_list _)
  intro y
  rw [GMap.mem_dom_list, GMap.mem_dom_list]
  show (((Cm.delete x).insert x ()).lookup y).isSome = true ↔ (Cm.lookup y).isSome = true
  rw [hins]

theorem le_sum_of_mem' : ∀ (l : List Nat) (a : Nat), a ∈ l → a ≤ l.sum
  | [], _, h => absurd h List.not_mem_nil
  | b :: l, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := le_sum_of_mem' l a h; simp; omega

/-- A fresh ticket identity. -/
theorem cp_fresh (Cm : GMap CpT Unit) (j : SID) (m : Fact) : ∃ id, Cm.lookup (j, m, id) = none := by
  refine ⟨(Cm.domList.map (fun x => x.2.2)).sum + 1, ?_⟩
  cases h : Cm.lookup (j, m, (Cm.domList.map (fun x => x.2.2)).sum + 1) with
  | none => rfl
  | some u =>
    exfalso
    have hm : (j, m, (Cm.domList.map (fun x => x.2.2)).sum + 1) ∈ Cm.domList :=
      (GMap.mem_dom_list Cm _).2 (by show (Cm.lookup _).isSome; rw [h]; rfl)
    have h' : (Cm.domList.map (fun x => x.2.2)).sum + 1 ≤ (Cm.domList.map (fun x => x.2.2)).sum :=
      le_sum_of_mem' _ _ (List.mem_map_of_mem (f := fun x : CpT => x.2.2) hm)
    omega

open Classical in
/-- **The count a take moves**: the deposited ticket removed unless kept (`Cm1`), the send's ticket added
(`Cm2`), as `cp_step.law` asks. -/
theorem cp_count (Cm Cm1 Cm2 : GMap CpT Unit) (ev : Event) (c : CpIO) (hc : CpOk ev c)
    (hin : ∀ y, c.1 = some y → Cm.lookup y = some ())
    (h1 : ∀ j m, cpN Cm1 j m + (if c.2.1 = false ∧ ∃ id, c.1 = some (j, m, id) then 1 else 0) = cpN Cm j m)
    (h2 : ∀ j m, cpN Cm2 j m = cpN Cm1 j m + (if c.2.2 = some (j, m) then 1 else 0)) :
    (∀ j m, cpN Cm2 j m + (if RepliesAE ev j m then 1 else 0) ≤
      cpN Cm j m + (if SendsAE ev j m then 1 else 0)) ∧
    (∀ j m, RepliesAE ev j m → 0 < cpN Cm j m) := by
  obtain ⟨-, hS, hR⟩ := hc
  refine ⟨fun j m => ?_, fun j m hr => ?_⟩
  · have e1 := h1 j m
    have e2 := h2 j m
    have es : (if SendsAE ev j m then 1 else 0) = (if c.2.2 = some (j, m) then 1 else 0) := by
      by_cases hs : SendsAE ev j m
      · rw [if_pos hs, if_pos ((hS j m).1 hs)]
      · rw [if_neg hs, if_neg (fun h => hs ((hS j m).2 h))]
    rw [es]
    by_cases hr : RepliesAE ev j m
    · rw [if_pos (hR j m hr)] at e1
      rw [if_pos hr]
      omega
    · rw [if_neg hr]
      split at e1 <;> omega
  · have := h1 j m
    rw [if_pos (hR j m hr)] at this
    omega

/-- **The refinement's laws, bundled** (helper se, 2026-11-30: the final set; each field names the theorem
proving it, all in `Sim/`, and `Proto/Laws.lean`'s `simLaws` builds the bundle). -/
structure SimLaws : Prop where
  /-- the tokens' stability (`Sim/Mono.lean`'s `tok_stable_holds`). -/
  tokStable : tok_stable.law
  /-- (helper bt) only the reporting node becomes ready (`Sim/Mono.lean`'s `ready_step_holds`). -/
  readyStep : ready_step.law
  /-- `sim_sync` (`Sim/Sync.lean`). -/
  sync : sim_sync.law
  /-- `sim_madeH` (`Sim/Sync.lean`). -/
  madeH : sim_madeH.law
  /-- `sim_gc` (`Sim/Defs.lean`). -/
  gc : sim_gc.law
  /-- `sim_boot` (`Sim/Logs.lean`). -/
  boot : sim_boot.law
  /-- `sim_stableSetAdopt` (`Sim/Stores.lean`). -/
  stableSetAdopt : sim_stableSetAdopt.law
  /-- `sim_stableSetSame` (`Sim/Stores.lean`). -/
  stableSetSame : sim_stableSetSame.law
  /-- `sim_stableSetElect` (`Sim/Stores.lean`). -/
  stableSetElect : sim_stableSetElect.law
  /-- `sim_stableSetVoteCand` (`Sim/Stores.lean`). -/
  stableSetVoteCand : sim_stableSetVoteCand.law
  /-- `sim_stableSetVoteTerm` (`Sim/Stores.lean`). -/
  stableSetVoteTerm : sim_stableSetVoteTerm.law
  /-- `sim_logStoreLeader` (`Sim/Logs.lean`). -/
  logStoreLeader : sim_logStoreLeader.law
  /-- `sim_logStoreFollower` (`Sim/Logs.lean`). -/
  logStoreFollower : sim_logStoreFollower.law
  /-- `sim_logDelete` (`Sim/Logs.lean`). -/
  logDelete : sim_logDelete.law
  /-- `sim_roleLeader` (`Sim/Role.lean`). -/
  roleLeader : sim_roleLeader.law
  /-- `sim_roleOther` (`Sim/Role.lean`). -/
  roleOther : sim_roleOther.law
  /-- `sim_noStep` (`Sim/Rpc.lean`). -/
  noStep : sim_noStep.law
  /-- `sim_returnVote` (`Sim/Rpc.lean`). -/
  returnVote : sim_returnVote.law
  /-- `sim_returnAppend` (`Sim/Rpc.lean`). -/
  returnAppend : sim_returnAppend.law
  /-- `sim_returnFree` (`Sim/Rpc.lean`). -/
  returnFree : sim_returnFree.law
  /-- `sim_sendVote` (`Sim/Rpc.lean`). -/
  sendVote : sim_sendVote.law
  /-- `sim_sendPrevote` (`Sim/Rpc.lean`). -/
  sendPrevote : sim_sendPrevote.law
  /-- `sim_sendTimeoutNow` (`Sim/Rpc.lean`). -/
  sendTimeoutNow : sim_sendTimeoutNow.law
  /-- `sim_recvAppend` (`Sim/Rpc.lean`). -/
  recvAppend : sim_recvAppend.law
  /-- `sim_replyTimeoutNow` (`Sim/Rpc.lean`). -/
  replyTimeoutNow : sim_replyTimeoutNow.law
  /-- `sim_replyVote` (`Sim/Rpc.lean`). -/
  replyVote : sim_replyVote.law
  /-- `sim_sendAppend` (`Sim/Laws.lean`, from helper sd's `C.sim_sendAppend`). -/
  sendAppend : sim_sendAppend.law
  /-- `sim_replyAppendOk` (`Sim/Laws.lean`). -/
  replyAppendOk : sim_replyAppendOk.law
  /-- `sim_fsmApply` (`Sim/Laws.lean`). -/
  fsmApply : sim_fsmApply.law
  /-- `sim_replyVoteMoved` (`Sim/Laws.lean`). -/
  replyVoteMoved : sim_replyVoteMoved.law
  /-- `sim_replyAppendFail` (`Sim/Laws.lean`). -/
  replyAppendFail : sim_replyAppendFail.law
  /-- `sim_replyPrevote` (`Sim/Laws.lean`). -/
  replyPrevote : sim_replyPrevote.law
  /-- the copy count's step law (`Proto/Laws.lean`'s `cp_step_holds`, helper cp). -/
  cpStep : cp_step.law

/-- `Checker.next` from a checker with no verdict, if it answers one with no verdict, keeps the verdict
field (it changes only the state). -/
theorem next_verdict {c c' : Checker} {ev : Event} (h : c.next ev = .ok c') (hd : c'.done = false) :
    c.done = false ∧ c'.verdict = c.verdict := by
  unfold Checker.next at h
  cases hc : c.done with
  | true =>
    simp only [hc, ite_true, Pure.pure, Except.pure] at h
    cases h
    rw [hc] at hd
    cases hd
  | false =>
    refine ⟨rfl, ?_⟩
    simp only [hc] at h
    simp only [Bool.false_eq_true, ite_false, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i p hp
      obtain ⟨s, v⟩ := p
      simp only at h
      split at h
      · simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
        subst h
        cases hd
      · split at h
        · cases h
        · rename_i r hr
          split at h
          · simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
            subst h
            cases hd
          · rename_i ns notes hns
            split at h
            · simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
              subst h
              cases hd
            · simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
              subst h
              rfl

/-- A checker with no verdict is its state's (`Takes`'s checker). -/
theorem checker_eta {c : Checker} (hd : c.done = false) (hv : c.verdict = {}) :
    c = { state := c.state } := by
  cases c
  simp only at hd hv
  subst hd; subst hv
  rfl

/-- Distinct positions of a list without duplicates hold distinct elements. -/
theorem nodup_ne {l : List SID} (h : l.Nodup) {a b : Nat} {x y : SID} (ha : l[a]? = some x)
    (hb : l[b]? = some y) (hab : a ≠ b) : x ≠ y := by
  intro hxy
  subst hxy
  exact hab (h.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp ha).1 (ha.trans hb.symm))

/-! ## Acceptances from the pure laws (the tracer's report points; a few kinds, the rest alike) -/

theorem upd_self {α : Type} (V : SID → α) (i : SID) : upd V i (V i) = V := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [upd_ne V i j _ h]

/-- A premise that holds of every state (`True`) is stable. -/
theorem aStable_true (i : SID) (v : NodeV) : AStable i v (fun _ => True) :=
  fun _ _ _ _ _ => trivial

/-- `j` is a server: stable (`Grows` keeps the servers). -/
theorem aStable_srv (i j : SID) (v : NodeV) : AStable i v (fun σ => j ∈ σ.srvs) := by
  intro σ σ' h hg _
  show j ∈ σ'.srvs
  rw [hg.1]; exact h

/-- **role follower / candidate** (`sim_roleOther.law`). -/
theorem accOk_roleOther (h : sim_roleOther.law) (cfg : Config) (i : SID) (v : NodeV) (r : Str)
    (hr : r = follower ∨ r = candidate) :
    AccOk cfg i v (atNode (nameOf i) (evRole r)) (roleV v r) [.ready (nameOf i)] []
      (fun _ => True) := by
  intro S σ V hS hP hR hi hV htok _
  obtain ⟨S', hT, hS'⟩ := h cfg S σ V i r hS hP hi (htok _ List.mem_cons_self) hr
  subst hV
  exact ⟨S', hT, hS', by simp⟩

/-- **stable.set CurrentTerm, adopting `t`** (`sim_stableSetAdopt.law`): the premise token is `j`'s
term token (hook R1, `net.term`). -/
theorem accOk_stableSetAdopt (h : sim_stableSetAdopt.law) (cfg : Config) (i j : SID) (v : NodeV)
    (t : Nat) (hann : v.ann = none) (ht : v.dur.term < t) (hji : j ≠ i) (hrole : v.role = follower) :
    AccOk cfg i v (atNode (nameOf i) (evStableSetU go!"CurrentTerm" t))
      { v with ann := some (.term t), xfer := false } [.ready (nameOf i), .term (nameOf j) t] [] (fun σ => j ∈ σ.srvs) := by
  intro S σ V hS hP hR hi hV htok hj
  subst hV
  obtain ⟨S', hT, hS'⟩ :=
    h cfg S σ V i j t hS hP hi (htok _ List.mem_cons_self) hann ht hji hj
      (htok _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))) hrole
  exact ⟨S', hT, hS', by simp⟩

/-- **stable.set LastVoteCand** (`sim_stableSetVoteCand.law`): the premise token is `c`'s vote fact
(hook R1, `net.vote`). -/
theorem accOk_stableSetVoteCand (h : sim_stableSetVoteCand.law) (cfg : Config) (i c : SID) (v : NodeV)
    (li lt : Nat) (hann : v.ann = none) (hvt : v.dur.vterm ≠ v.dur.term)
    (hup : upToDate li lt v.dur.log) :
    AccOk cfg i v (atNode (nameOf i) (evStableSetS go!"LastVoteCand" (nameOf c)))
      { v with ann := some (.vcand c) } [.ready (nameOf i), .fact (voteFactOf c v.dur.term li lt)] []
      (fun _ => True) := by
  intro S σ V hS hP hR hi hV htok _
  subst hV
  obtain ⟨S', hT, hS'⟩ :=
    h cfg S σ V i c li lt hS hP hi (htok _ List.mem_cons_self) hann hvt
      (htok _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))) hup
  exact ⟨S', hT, hS', by simp⟩

/-- **stable.set LastVoteTerm** (`sim_stableSetVoteTerm.law`): the vote recorded is minted as a token
(`Tok.vote`, from `Sim`'s `voteRec` at the new view: the vote term is the node's term). -/
theorem accOk_stableSetVoteTerm (h : sim_stableSetVoteTerm.law) (cfg : Config) (i c : SID)
    (v : NodeV) (li lt : Nat) (hann : v.ann = none) (hvt : v.dur.vterm ≠ v.dur.term)
    (hc : v.dur.vcand = c) (hc0 : c ≠ []) (hup : upToDate li lt v.dur.log) (ht0 : 0 < v.dur.term) :
    AccOk cfg i v (atNode (nameOf i) (evStableSetU go!"LastVoteTerm" v.dur.term))
      { v with ann := some (.vterm v.dur.term) } [.ready (nameOf i), .fact (voteFactOf c v.dur.term li lt)]
      [.vote (nameOf i) v.dur.term (nameOf c)] (fun _ => True) := by
  intro S σ V hS hP hR hi hV htok _
  subst hV
  obtain ⟨S', hT, hS'⟩ :=
    h cfg S σ V i c li lt hS hP hi (htok _ List.mem_cons_self) hann hvt hc hc0
      (htok _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))) hup
  refine ⟨S', hT, hS', ?_⟩
  intro t ht
  rw [List.mem_singleton] at ht
  subst ht
  have hv := (hS'.voteRec i hi)
  unfold annV at hv
  simp only [upd_same] at hv
  have hcur : ({ V i with ann := some (Write.vterm (V i).dur.term) } : NodeV).cur =
      { (V i).dur with vterm := (V i).dur.term } := rfl
  rw [hcur] at hv
  obtain ⟨c', hc', hcc⟩ := hv.2 ht0
  have : c' = c := by rw [hcc rfl, hc]
  subst this
  exact hc'


/-- **log.store, a leader's append** (`sim_logStoreLeader.law`): the protocol premise, raft's
`leaderIs` and the term (stable: leaders only grow, the term is within the view). -/
theorem accOk_logStoreLeader (h : sim_logStoreLeader.law) (cfg : Config) (i : SID) (v : NodeV)
    (es : RLog) (hann : v.ann = none) (hrole : v.role = leader) (hes : es ≠ [])
    (hterm : ∀ e ∈ es, e.term = v.dur.term) :
    AccOk cfg i v (atNode (nameOf i) (evLogStore (v.dur.log.length + 1) es))
      { v with ann := some (.store (v.dur.log.length + 1) es) } [.ready (nameOf i)] []
      (fun σ => σ.leader v.dur.term = some i ∧ σ.term i = v.dur.term ∧ i ∈ σ.srvs) := by
  intro S σ V hS hP hR hi hV htok hA
  subst hV
  obtain ⟨S', hT, hS'⟩ := h cfg S σ V i es hS hP hi (htok _ List.mem_cons_self) hann hrole hA.1 hA.2.1 hes hterm
  exact ⟨S', hT, hS', by simp⟩

theorem aStable_leader (i : SID) (v : NodeV) :
    AStable i v (fun σ => σ.leader v.dur.term = some i ∧ σ.term i = v.dur.term ∧ i ∈ σ.srvs) := by
  intro σ σ' h hg hk
  obtain ⟨hs, _, hl, _, _, _, _, _, _, ht, _⟩ := hg
  refine ⟨hl _ _ h.1, ?_, ?_⟩
  · have h1 := ht i h.2.2
    have h2 := hk.2.2.1
    rw [h.2.1] at h1
    exact Nat.le_antisymm h2 h1
  · rw [hs]; exact h.2.2

/-- **rpc.send, a vote request** (`sim_sendVote.law`): the token is the node's own vote fact (minted at
its election's report). -/
theorem accOk_sendVote (h : sim_sendVote.law) (cfg : Config) (i j : SID) (v : NodeV) (T li lt : Nat) :
    AccOk cfg i v (atNode (nameOf i) (evSend go!"vote" (nameOf j) (rvReqOf T li lt))) v
      [.ready (nameOf i), .fact (voteFactOf i T li lt)] [] (fun _ => True) := by
  intro S σ V hS hP hR hi hV htok _
  subst hV
  obtain ⟨S', hT, hS'⟩ := h cfg S σ V i j T li lt hS hP hi (htok _ List.mem_cons_self)
    (htok _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
  exact ⟨S', hT, by rw [upd_self]; exact hS', by simp⟩

/-- **rpc.send, a pre-vote request** (`sim_sendPrevote.law`). -/
theorem accOk_sendPrevote (h : sim_sendPrevote.law) (cfg : Config) (i j : SID) (v : NodeV)
    (T li lt : Nat) (hpv : cfg.preVote = true) :
    AccOk cfg i v (atNode (nameOf i) (evSend go!"prevote" (nameOf j) (rvReqOf T li lt))) v
      [.ready (nameOf i)] [] (fun _ => True) := by
  intro S σ V hS hP hR hi hV htok _
  subst hV
  obtain ⟨S', hT, hS'⟩ := h cfg S σ V i j T li lt hS hP hi (htok _ List.mem_cons_self) hpv
  exact ⟨S', hT, by rw [upd_self]; exact hS', by simp⟩

/-- **rpc.return, a granted vote** (`sim_returnVote.law`): the token is the voter's grant (hook R2,
`net.resp`). -/
theorem accOk_returnVote (h : sim_returnVote.law) (cfg : Config) (i j : SID) (v : NodeV)
    (T li lt rt : Nat) :
    AccOk cfg i v (atNode (nameOf i) (evReturn go!"vote" (nameOf j) (rvReqOf T li lt) (rvRespOf rt true)))
      v [.fact (grantFactOf j i T)] [] (fun σ => j ∈ σ.srvs) := by
  intro S σ V hS hP hR hi hV htok hj
  subst hV
  obtain ⟨S', hT, hS'⟩ := h cfg S σ V i j T li lt rt hS hP hi hj (htok _ (List.mem_singleton.mpr rfl))
  exact ⟨S', hT, by rw [upd_self]; exact hS', by simp⟩

/-- **rpc.recv, an append request** (`sim_recvAppend.law`): the node's view records the request in
flight. (2026-11-30, helper se) The law needs the request to be a fact with a copy in flight, or of a
term the node left (`hcp`): what the copy count of the collector's invariant gives at the take (design
note §4, not built: `hcp` stands for it here). -/
theorem accOk_recvAppend (h : sim_recvAppend.law) (cfg : Config) (i src : SID) (v : NodeV)
    (T prev pt : Nat) (ents : RLog) (lci : Nat)
    (hcp : ∀ S : State, (T : Int) < v.cur.term ∨ (aeFact src i T prev pt ents lci ∈ S.msgs ∧
      0 < count (S.done[posN S (nameOf i)]!) (aeFact src i T prev pt ents lci))) :
    AccOk cfg i v (atNode (nameOf i) (evRecv go!"append" (nameOf src) (aeReqOf T prev pt ents lci)))
      { v with flight := some (aeFact src i T prev pt ents lci) } [] [] (fun _ => True) := by
  intro S σ V hS hP hR hi hV _ _
  subst hV
  obtain ⟨S', hT, hS'⟩ := h cfg S σ V i src T prev pt ents lci hS hP hi (hcp S)
  exact ⟨S', hT, hS', by simp⟩

/-- **rpc.fail** (`sim_noStep.law`). -/
theorem accOk_fail (h : sim_noStep.law) (cfg : Config) (i : SID) (v : NodeV) (ev : Event)
    (he : ev.e = go!"rpc.fail") (hE : ev.has &&& fE ≠ 0) (hb : ev.bad = 0) (hK : ev.has &&& fKind ≠ 0) :
    AccOk cfg i v (atNode (nameOf i) ev) v [] [] (fun _ => True) := by
  intro S σ V hS hP hR hi hV _ _
  subst hV
  obtain ⟨S', hT, hS'⟩ := h cfg S σ V i ev hS hP hi (Or.inl he) hE hb hK
  rw [if_neg (by rw [he]; decide)] at hS'
  exact ⟨S', hT, by rw [upd_self]; exact hS', by simp⟩

/-- **role leader** (`sim_roleLeader.law`): the premise tokens are the node's own vote (`Tok.vote`,
minted at its `LastVoteTerm` report) and a quorum's grants; the leadership is minted (`Tok.leader`, from
`Sim`'s `leaderOk` at the new view). -/
theorem accOk_roleLeader (h : sim_roleLeader.law) (cfg : Config) (i : SID) (v : NodeV) (Q : List SID)
    (hann : v.ann = none) (hrole : v.role = candidate) (hQ : Q.Nodup) (hQi : ∀ j ∈ Q, j ≠ i) :
    AccOk cfg i v (atNode (nameOf i) (evRole leader)) { v with role := leader, xfer := false }
      (.ready (nameOf i) :: .vote (nameOf i) v.dur.term (nameOf i) ::
        Q.map (fun j => .fact (grantFactOf j i v.dur.term)))
      [.leader (nameOf i) v.dur.term]
      (fun σ => σ.leader v.dur.term = some i ∧ σ.llog v.dur.term = v.dur.log ∧
        (∀ j ∈ Q, j ∈ σ.srvs) ∧ σ.srvs.length < 2 * (Q.length + 1)) := by
  intro S σ V hS hP hR hi hV htok hA
  subst hV
  obtain ⟨hl, hll, hQs, hlen⟩ := hA
  obtain ⟨S', hT, hS'⟩ := h cfg S σ V i hS hP hi (htok _ List.mem_cons_self) hann hrole hl hll
    (htok _ (List.mem_cons_of_mem _ List.mem_cons_self))
    ⟨Q, hQ, fun j hj => ⟨hQs j hj, hQi j hj,
      htok _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, hj, rfl⟩)))⟩, hlen⟩
  refine ⟨S', hT, hS', ?_⟩
  intro t ht
  rw [List.mem_singleton] at ht
  subst ht
  have := (hS'.leaderOk i hi (by rw [upd_same])).1
  rw [upd_same] at this
  have hc : ({ V i with role := leader, xfer := false } : NodeV).cur = (V i).dur := by
    unfold NodeV.cur Dur.after; rw [hann]
  rw [hc] at this
  exact this

theorem aStable_roleLeader (i : SID) (v : NodeV) (Q : List SID) :
    AStable i v (fun σ => σ.leader v.dur.term = some i ∧ σ.llog v.dur.term = v.dur.log ∧
      (∀ j ∈ Q, j ∈ σ.srvs) ∧ σ.srvs.length < 2 * (Q.length + 1)) := by
  intro σ σ' h hg hk
  obtain ⟨hs, _, hl, _⟩ := hg
  refine ⟨hl _ _ h.1, ?_, fun j hj => by rw [hs]; exact h.2.2.1 j hj, by rw [hs]; exact h.2.2.2⟩
  rw [hk.2.1 _ h.1]; exact h.2.1

/-- **rpc.send, a TimeoutNow** (`sim_sendTimeoutNow.law`): the premise token is the node's leadership
(`Tok.leader`). -/
theorem accOk_sendTimeoutNow (h : sim_sendTimeoutNow.law) (cfg : Config) (i j : SID) (v : NodeV)
    (T : Int) (hji : j ≠ i) :
    AccOk cfg i v (atNode (nameOf i) (evSend go!"timeoutnow" (nameOf j) {})) v
      [.ready (nameOf i), .leader (nameOf i) T]
      [.fact { type := go!"timeoutnow", src := nameOf i, dst := nameOf j }] (fun σ => j ∈ σ.srvs) := by
  intro S σ V hS hP hR hi hV htok hj
  subst hV
  obtain ⟨S', hT, hS', ht⟩ := h cfg S σ V i j T hS hP hi (htok _ List.mem_cons_self) hj hji
    (htok _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
  refine ⟨S', hT, by rw [upd_self]; exact hS', ?_⟩
  intro t ht'
  rw [List.mem_singleton] at ht'
  subst ht'
  exact ht

/-- **rpc.return, an append's success** (`sim_returnAppend.law`): the premise tokens are the
responder's ack (hook R2) and the node's leadership of the request's term (`Tok.leader`). -/
theorem accOk_returnAppend (h : sim_returnAppend.law) (cfg : Config) (i j : SID) (v : NodeV) (kind : Str)
    (T prev pt : Nat) (ents : RLog) (lci rt : Nat) (hk : kind = go!"append" ∨ kind = go!"heartbeat") :
    AccOk cfg i v (atNode (nameOf i) (evReturn kind (nameOf j) (aeReqOf T prev pt ents lci) (aeRespOf rt true)))
      v [.fact (ackFactOf j i T (prev + ents.length)), .leader (nameOf i) T] [] (fun σ => j ∈ σ.srvs) := by
  intro S σ V hS hP hR hi hV htok hj
  subst hV
  obtain ⟨S', hT, hS'⟩ := h cfg S σ V i j kind T prev pt ents lci rt hS hP hi hj hk
    (htok _ List.mem_cons_self) (htok _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exact ⟨S', hT, by rw [upd_self]; exact hS', by simp⟩

/-! ## The ghost names and the deployment -/

/-- The protocol's ghost names. -/
structure AntNames where
  coll : GName
  view : SID → GName
  slot : SID → GName
  tk : SID → GName
  reg : SID → GName
  tok : GName
  /-- (helper cp) the copy tickets (`CpT`, exclusive elements `cpTk`). -/
  cp : GName
  /-- (#68 H2b, helper fa) node `i`'s FSM position (`appH`): the index of the last command its tracer reported
  applied, one half in the report state (`antRV`, the view's `applied`), the other in the traced FSM's state. -/
  app : SID → GName
  /-- (#68 H2b, helper fc) node `i`'s deposit slot (`depSlot`, in the σ link `lkC`): the write windows' quarters of
  raft's pending-write record deposited with the client (a ghost map of receipts `antWb`, keys fresh). -/
  dep : SID → GName
  /-- (#68 H2b, helper fd) node `i`'s tie (`dghostVar`, `Option GName`): unset at the draw, set once (persistent) by
  the per-raft-context step to the name of raft's pending-write record `rc.dur.pw` (the hook `tie`), so that the σ link
  `lkC` knows the deposits and the parked halves are of that record. -/
  tie : SID → GName
  /-- (#68 H2b, helper ha) node `i`'s cell (`ghostVar`, `Option SpscNames`): the response channel of its tracer's
  request in flight; one half is the tracer's `cellR`, the other the σ link's (`Link.lean`'s `cellH`). -/
  cell : SID → GName
  /-- (helper ha) node `i`'s idle token (`ghostVar`, `true`): one half is the tracer's `flightR` (exclusive, row A2), the
  other the σ link's (`frH`). -/
  fr : SID → GName
  /-- (helper ha) node `i`'s flight map (`ghostMap`, response channel ↦ (request, stage)): its exclusive elements are
  raft's `chan` (pending), the answer's wand (answered), the σ link's (sent). -/
  fl : SID → GName
  /-- (helper ha) node `i`'s answers' records (`ghostMap`, response channel ↦ (request, success, term, image)): its
  persistent elements are raft's `done`. -/
  fd : SID → GName
  /-- (#68 H2b, helper he: §12.0 D1) node `i`'s flight token (`ghostVar`, `Option NetMsg`): raft's `flight i m` is a half
  at `some m`, minted at the set step, absorbed by raft's response law, given back by an error answer (F1); the other
  half is the σ link's (`Link.lean`'s `ftH`). -/
  ft : SID → GName
  /-- (helper he: §12.0 D2, as a pin) node `i`'s request in flight as its tracer's view has it (`ghostVar`,
  `Option Fact`): one half in the report state (`antRV`, the view's `flight`), the other the delivering goroutine's
  (in its idle token `flightR`, and in the reply's obligation while a request is in flight). -/
  vf : SID → GName
  /-- (helper he: §12.0 D3) node `i`'s closed entries' reports (`ghostMap`, response channel ↦ (commit read, the
  success reply's term)): persistent elements, with the tokens the reply minted in the σ link (`Link.lean`'s `repB`). -/
  rp : SID → GName
  /-- (helper he: FC2) node `i`'s commit tie (`dghostVar`, `Option GName`): unset at the draw, set once (persistent)
  by the per-raft-context step to the name of raft's commit index ghost `rc.dur.ci` (the hook `tieC`). -/
  tci : SID → GName
  /-- (#68 H2b, helper hu: §12.6.2) node `i`'s live pre-election epoch (`ghostVar`, `Option (Nat × Nat × Nat × Nat)`):
  raft's `pvSt` is a half (`mainOwnAt`'s slot), the role invariant's (`roleSI`) and the node's part (`nodeInv`'s `epN`)
  a quarter each. -/
  pv : SID → GName
  /-- (helper hu) node `i`'s closed counter (`monoNat`): every epoch below it is closed (`deadA`). -/
  pcl : SID → GName
  /-- (helper hu) node `i`'s epoch records (`ghostMap`, epoch ↦ (term, last index, last term)), persistent elements
  (raft's `pvRd`, `pvRdA`). -/
  prd : SID → GName
  /-- (helper hu) node `i`'s seen counter (`monoNat`): a sync reported `candidate` within the live epoch (`seenA`). -/
  psn : SID → GName
  /-- (#68 H2b, helper hx: §12.8.d, §12.8.e) node `i`'s TimeoutNow token (`ghostVar`, `Bool`): raft's `tnSt` is a half
  (`mainOwnAt`'s slot), the role invariant's epoch part (`roleSI`'s `pvPart`) the other, with XR: while `true`, the
  mirror is `Candidate` and a sync in its window read `Candidate`. -/
  xf : SID → GName
  /-- (#68 H2b, helper hz: §12.8.f) node `i`'s answered TimeoutNow (`ghostVar`, `Option (Bool × SpscNames)`: `none` none open,
  `some (false, k)` answered, `some (true, k)` sent, on the channel `k`): the σ link's slot half (`slotX`, at the open entry's stage, `taOf`), the role
  invariant's the other (`roleSI`'s `tnPart`, with `TnR`). -/
  ta : SID → GName
  /-- (helper hz; helper ia) node `i`'s sync flush (`ghostVar`, `Nat`: `0` idle, `1` the window's permit out, `2` the
  flusher's token out, `TnFl`: the flush found no TimeoutNow answer to report); the role invariant holds both halves idle. -/
  fls : SID → GName
  /-- (helper hz; helper ia) node `i`'s observer flush (`ghostVar`, `Nat`), as `fls` for the observer (row T-8). -/
  flo : SID → GName
  /-- (helper ia: §12.8.f) node `i`'s answered, not yet sent, TimeoutNow (`ghostVar`, `Option SpscNames`, its channel):
  the role invariant's half, and raft's response law's continuation the other while `some` (the role invariant holds
  both at `none`). -/
  xo : SID → GName
  /-- (#68 H2b, helper ib: §12.8.f XV) node `i`'s mirror of its view's `(xfer, tnIn)` (`ghostVar`, `Bool × Bool`): one half
  in the report state (`antRV`, at the view's), the other the role invariant's (`roleSI`'s `tnPart`, with XV). -/
  xm : SID → GName
  /-- (helper ib: §12.8.h) node `i`'s received TimeoutNow (`ghostVar`, `Option SpscNames`: the channel whose receive was
  reported, its flight not yet ended): the role invariant's half, and the reply's obligation the other while `some`
  (the role invariant holds both at `none`). -/
  rd : SID → GName

/-- (#68 H2b, helper rf) **The deployment's clients' predicate on commands** (raft's `GNames.cp`, chosen at
`alloc_names`): at most 1000 bytes, which the kit's clients meet (`hraftnet.HK.cpLe`, from `Sys.try`'s premise:
Go's `command(c, seq, x)` is a byte, an 8-byte id and, for a put, an 8-byte value), so that every entry a report
carries fits net/rpc's frame (`TracerLaws.lean`'s `repFits` lemmas). -/
def antCp (d : List w8) : Prop := d.length ≤ 1000

/-- One deployment's protocol: the names, the checker's configuration, the servers (node `k + 1` is
`ids[k]`; the tracers' generation is `1`: no restart). -/
structure AntCtx (GF : BundledGFunctors) where
  γ : AntNames
  cfg : Config
  ids : List SID
  /-- (2026-11-30, helper gl) raft's protocol ghost names (`gprot`), of the run's `gprot.Inv`. -/
  γg : github_com.hashicorp.raft.gprot.GNames
  /-- (the σ link, per server) the client's resources tying the invariant's copy `σ` to `gprot`'s
  state, server by server, given the stores' contents `D` (the views' `dur`); held by `antInv`. Its laws,
  `LinkSync`/`LinkMade`, are the raft side's (`notes/hraft-antithesis-h2-refinement.md` §4, "The σ
  link"). -/
  lk : PState → (SID → Dur) → IProp GF
  lk_timeless : ∀ σ D, Timeless (lk σ D)
  /-- the store wrapper's evidence, at a write's commit, that raft's step for the write `w` of node `i`
  has fired (the link's protocol hands it out at the commit, `LinkMade` consumes it) -/
  fired : SID → Write → IProp GF
  /-- the mask the link's laws need (`gprot`'s and the link's own invariants), disjoint from `antN` -/
  linkMask : CoPset
  /-- (helper fx) the run fixes the configuration (the orchestrator and the clients never change
  membership): `gprot`'s invariant keeps `RunInv` (`gprot.GX`), so every synced copy has it. -/
  fixed : γg.cfgFixed = true

/-- The invariant's namespace: outside the stores' (`storeN`), raft's crash state's (`durN`) and `gprot`'s,
so that raft's image law (`iface/Img.lean`, hook R9), which raft opens inside a store's atomic update with
its crash state open, can open it (2026-11-30, helper im: was `storeN.@"coll"`, which no atomic update can
open: the store keeps `storeN` for itself). -/
def antN : Namespace := nroot .@ "hraftant"

/-- The invariant's state. -/
structure AntSt where
  nodes : List (w64 × w64)
  S : State
  σ : PState
  V : SID → NodeV
  Tm : GMap Tok Unit
  /-- (helper cp) the copy tickets. -/
  Cm : GMap CpT Unit

/-- (helper bt) **Only a node with a report taken is ready** (its entry's taken count `x.2`, `nodeInv`'s `n`):
the boot, a node's first taken report, makes it ready, and a take makes only its node ready
(`ready_step.law`). -/
def ReadyOk (ids : List SID) (X : AntSt) : Prop :=
  ∀ (k : Nat) (i : SID) (x : w64 × w64), ids[k]? = some i → X.nodes[k]? = some x → nameOf i ∈ X.S.ready →
    uint.nat x.2 ≠ 0

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-! ## Ghost pieces -/

/-- **A token** (persistent): `t` was minted, so it holds in the checker's state (`TokOk`). -/
def tokF (γ : AntNames) (t : Tok) : IProp GF := t ↪[γ.tok]□ ()

/-- Every token of `ts` (persistent). -/
def tokSet (γ : AntNames) (ts : List Tok) : IProp GF := iprop(□ ∀ t, ⌜t ∈ ts⌝ -∗ tokF γ t)

/-- Every token of the map `Tm` (persistent; the invariant keeps it, to hand out a token minted twice). -/
def tokAll (γ : AntNames) (Tm : GMap Tok Unit) : IProp GF :=
  iprop(□ ∀ t, ⌜Tm.lookup t = some ()⌝ -∗ tokF γ t)

/-- Half of node `i`'s view. -/
def viewH (γ : AntNames) (i : SID) (v : NodeV) : IProp GF := ghostVar (γ.view i) (1 : Qp).half v

/-- (helper fa) **Half of node `i`'s FSM position** (`AntNames.app`): the index of the last command applied (the
report state's half is the view's `applied`, the traced FSM's half its state's). -/
def appH (γ : AntNames) (i : SID) (k : Nat) : IProp GF := ghostVar (γ.app i) (1 : Qp).half k

instance appH_timeless γ i k : Timeless (appH (GF := GF) γ i k) := by unfold appH; infer_instance

/-- Half of node `i`'s slot. -/
def slotH (γ : AntNames) (i : SID) (r : Nat) (w : Bool) : IProp GF :=
  ghostVar (γ.slot i) (1 : Qp).half (r, w)

/-- A registered report: its event, the view it gives, its tokens, its tickets. -/
abbrev RegV := Event × NodeV × List Tok × CpIO

/-- **A copy ticket** (exclusive): one copy in flight of `x.2.1` to `x.1`. -/
def cpTk (γ : AntNames) (x : CpT) : IProp GF := x ↪[γ.cp] ()

/-- The ticket of an `Option`. -/
def cpTkO (γ : AntNames) : Option CpT → IProp GF
  | none => iprop(True)
  | some x => cpTk γ x

/-- **What a report's answer carries of its tickets**: the deposited one if kept, the minted one. -/
def cpOut (γ : AntNames) (c : CpIO) : IProp GF :=
  iprop((if c.2.1 then cpTkO γ c.1 else True) ∗
    (match c.2.2 with
     | some (j, m) => ∃ id, cpTk γ (j, m, id)
     | none => True))

/-- Node `i`'s report `r` was registered: its event, the view it gives, its tokens, its tickets
(persistent). -/
def regF (γ : AntNames) (i : SID) (r : Nat) (x : RegV) : IProp GF :=
  r ↪[γ.reg i]□ x

instance tokF_persistent γ t : Persistent (tokF (GF := GF) γ t) := by unfold tokF; infer_instance
instance tokSet_persistent γ ts : Persistent (tokSet (GF := GF) γ ts) := by
  unfold tokSet; infer_instance
instance tokAll_persistent γ Tm : Persistent (tokAll (GF := GF) γ Tm) := by
  unfold tokAll; infer_instance
instance regF_persistent γ i r x : Persistent (regF (GF := GF) γ i r x) := by
  unfold regF; infer_instance

/-! ## The invariant -/

/-- **A deposit**: node `i`'s registered report `r`, not taken: the tracer's view half (at `v`), its
token premises, and the report's acceptance with its protocol premise (true of `σ`, stable). -/
def pendDep (ac : AntCtx GF) (i : SID) (r : Nat) (v : NodeV) (σ : PState) : IProp GF :=
  iprop(∃ (ev : Event) (v' : NodeV) (nt toks : List Tok) (A : PState → Prop) (c : CpIO),
    regF ac.γ i r (ev, v', nt, c) ∗ viewH ac.γ i v ∗ tokSet ac.γ toks ∗ cpTkO ac.γ c.1 ∗
    tokF ac.γ (.ready (nameOf i)) ∗
    ⌜AccOkC ac.cfg i v ev v' toks nt A c.1 ∧ AStable i v A ∧ A σ ∧ ev.e ≠ go!"boot" ∧ v'.dur = v.dur ∧
      CpOk ev c ∧ ev.node = nameOf i⌝)

/-- (helper bt) **The boot's deposit**: node `i`'s report `r` (its first) is its boot (`bootEv`), its view
kept, minting its readiness; the boot ticket (the taken counter's other half, which only an unbooted node's
part lacks) deposited. -/
def bootDep (ac : AntCtx GF) (i : SID) (r : Nat) (v : NodeV) : IProp GF :=
  iprop(regF ac.γ i r (bootEv i v, v, [Tok.ready (nameOf i)], cpNone) ∗ viewH ac.γ i v ∗
    monoNatAuthOwn (ac.γ.tk i) (1 : Qp).half 0 ∗ ⌜v.dur.log ≠ [] ∧ v.flight = none ∧ v.tnIn = false⌝)

/-- (helper bt) **Node `i`'s taken counter's authority** at `n`: whole, or before the boot (`n = 0`) half (the
boot ticket, the other half, is the server's until its boot's deposit). -/
def tkA (γ : AntNames) (i : SID) (n : Nat) : IProp GF :=
  iprop((⌜n = 0⌝ ∗ monoNatAuthOwn (γ.tk i) (1 : Qp).half 0) ∨ monoNatAuthOwn (γ.tk i) 1 n)

/-- **An answer**: node `i`'s report `r` was taken: the tracer's view half at its new value `v`, and the
tokens minted, for the tracer to claim. -/
def ansDep (ac : AntCtx GF) (i : SID) (r : Nat) (v : NodeV) : IProp GF :=
  iprop(∃ (ev : Event) (nt : List Tok) (c : CpIO), regF ac.γ i r (ev, v, nt, c) ∗ viewH ac.γ i v ∗
    tokSet ac.γ nt ∗ cpOut ac.γ c)

/-- (#68 H2b, helper hu: §12.6.2) **The live epoch against the stores** `d` (the view's `dur`): a live epoch of the
request of term `T` with last entry `(li, lt)` has `T` reached, or is the next term with `d`'s last entry. -/
def EpOk (o : Option (Nat × Nat × Nat × Nat)) (d : Dur) : Prop :=
  ∀ e T li lt, o = some (e, T, li, lt) → T ≤ d.term ∨ (T = d.term + 1 ∧ li = d.log.length ∧ lt = lastTerm d.log)

theorem epOk_none (d : Dur) : EpOk none d := fun _ _ _ _ h => (nomatch h)

/-- (helper hu) **Node `i`'s quarter of its live epoch**, `EpOk` against the stores `d` (`nodeInv`'s). -/
def epN (γ : AntNames) (i : SID) (d : Dur) : IProp GF :=
  iprop(∃ o : Option (Nat × Nat × Nat × Nat), ghostVar (γ.pv i) (1 : Qp).half.half o ∗ ⌜EpOk o d⌝)

instance epN_timeless γ i d : Timeless (epN (GF := GF) γ i d) := by unfold epN; infer_instance

/-- (helper hu) **Epoch `e` of node `i` is closed** (persistent): the closed counter is past it. -/
def deadA (γ : AntNames) (i : SID) (e : Nat) : IProp GF := monoNatLbOwn (γ.pcl i) (e + 1)

/-- (helper hu) **A sync reported `candidate` within node `i`'s epoch `e`** (persistent). -/
def seenA (γ : AntNames) (i : SID) (e : Nat) : IProp GF := monoNatLbOwn (γ.psn i) (e + 1)

/-- (helper hu) **Node `i`'s epoch `e` was opened for the request `(T, li, lt)`** (persistent; raft's `pvRd`). -/
def pvRdA (γ : AntNames) (i : SID) (e T li lt : Nat) : IProp GF := e ↪[γ.prd i]□ ((T, li, lt) : Nat × Nat × Nat)

/-- (#68 H2b, helper hx: §12.8.d) **Raft's half of node `i`'s TimeoutNow token** (raft's `tnSt`). -/
def xfStA (γ : AntNames) (i : SID) (b : Bool) : IProp GF := ghostVar (γ.xf i) (1 : Qp).half b

instance xfStA_timeless γ i b : Timeless (xfStA (GF := GF) γ i b) := by unfold xfStA; infer_instance

/-- (#68 H2b, helper ib: §12.8.f XV) **Half of node `i`'s mirror of its view's `(xfer, tnIn)`** (`AntNames.xm`). -/
def xvH (γ : AntNames) (i : SID) (b : Bool × Bool) : IProp GF := ghostVar (γ.xm i) (1 : Qp).half b

instance xvH_timeless γ i b : Timeless (xvH (GF := GF) γ i b) := by unfold xvH; infer_instance

/-- (helper hu) **Raft's half of node `i`'s live epoch** (raft's `pvSt`). -/
def pvStA (γ : AntNames) (i : SID) (o : Option (Nat × Nat × Nat × Nat)) : IProp GF := ghostVar (γ.pv i) (1 : Qp).half o

instance deadA_persistent γ i e : Persistent (deadA (GF := GF) γ i e) := by unfold deadA; infer_instance
instance seenA_persistent γ i e : Persistent (seenA (GF := GF) γ i e) := by unfold seenA; infer_instance
instance pvRdA_persistent γ i e T li lt : Persistent (pvRdA (GF := GF) γ i e T li lt) := by unfold pvRdA; infer_instance
instance deadA_timeless γ i e : Timeless (deadA (GF := GF) γ i e) := by unfold deadA; infer_instance
instance seenA_timeless γ i e : Timeless (seenA (GF := GF) γ i e) := by unfold seenA; infer_instance
instance pvRdA_timeless γ i e T li lt : Timeless (pvRdA (GF := GF) γ i e T li lt) := by unfold pvRdA; infer_instance

/-- **Node `i`'s part**, at the collector's entry `x` (its generation and last sequence number), its
view `v` and the protocol state `σ`: `n` reports taken, `r` registered (each registration numbered
`1..r`), the slot idle (`r = n`), with a deposit (`r = n + 1`), or with an answer (`r = n`). -/
def nodeInv (ac : AntCtx GF) (i : SID) (x : w64 × w64) (v : NodeV) (σ : PState) : IProp GF :=
  iprop(∃ (n r : Nat) (w : Bool) (Rm : GMap Nat (RegV)),
    slotH ac.γ i r w ∗ tkA ac.γ i n ∗ ghostMapAuth (ac.γ.reg i) 1 Rm ∗
    viewH ac.γ i v ∗ epN ac.γ i v.dur ∗
    ⌜(∀ s y, Rm.lookup s = some y → 1 ≤ s ∧ s ≤ r) ∧ uint.nat x.2 = n ∧
      (n = 0 → x.1 = W64 0) ∧ (n ≠ 0 → x.1 = W64 1) ∧ (n = 0 → v = bootV ac.γg.g)⌝ ∗
    (⌜w = false ∧ r = n⌝ ∨
      ⌜w = true⌝ ∗ ((⌜r = n + 1⌝ ∗ (pendDep ac i r v σ ∨ bootDep ac i r v)) ∨ (⌜r = n⌝ ∗ ansDep ac i r v))))

/-- Node `k`'s part in the state `X`. -/
def nodeAt (ac : AntCtx GF) (X : AntSt) (k : Nat) (i : SID) : IProp GF :=
  iprop(∃ x, ⌜X.nodes[k]? = some x⌝ ∗ nodeInv ac i x (X.V i) X.σ)

/-- The pure part of the invariant at `X`. -/
def antPure (ac : AntCtx GF) (X : AntSt) : Prop :=
  Sim ac.cfg X.S X.σ X.V ∧ PInv X.σ ∧ X.σ.srvs = ac.ids ∧ ac.ids.Nodup ∧
    X.nodes.length = ac.ids.length ∧ (∀ t u, X.Tm.lookup t = some u → TokOk X.S t) ∧ CopyOk X.S X.Cm ∧
    RunInv X.σ ∧ ReadyOk ac.ids X

/-- (helper fx) A state of `gprot`'s invariant has `RunInv` (the run fixes the configuration). -/
theorem runInv_of_ginv (ac : AntCtx GF) {σ : PState} (h : github_com.hashicorp.raft.gprot.GInv ac.γg σ) :
    RunInv σ :=
  ⟨h.2.2.2.2.2.2.1 ac.fixed, h.2.2.2.2.2.2.2⟩

/-- The stores' contents of the views. -/
def durs (V : SID → NodeV) : SID → Dur := fun j => (V j).dur

theorem durs_upd (V : SID → NodeV) (i : SID) (v : NodeV) (h : v.dur = (V i).dur) :
    durs (upd V i v) = durs V := by
  funext j
  unfold durs
  by_cases e : j = i
  · subst e; rw [upd_same]; exact h
  · rw [upd_ne V i j v e]

/-- **The σ link at `X`**: a persistent lower bound of the copy `σ` (the history part, `gprot.psLb`: so
`σ` is no later than raft's state) and the per-server link (`ac.lk`). -/
def antLk (ac : AntCtx GF) (X : AntSt) : IProp GF :=
  iprop(github_com.hashicorp.raft.gprot.psLb ac.γg X.σ ∗ ac.lk X.σ (durs X.V))

/-- **The invariant at `X`.** -/
def antAt (ac : AntCtx GF) (X : AntSt) : IProp GF :=
  iprop(ghostVar ac.γ.coll (1 : Qp).half (X.nodes, X.S) ∗ ghostMapAuth ac.γ.tok 1 X.Tm ∗
    ghostMapAuth ac.γ.cp 1 X.Cm ∗ tokAll ac.γ X.Tm ∗ ⌜antPure ac X⌝ ∗ antLk ac X ∗
    [∗list] k ↦ i ∈ ac.ids, nodeAt ac X k i)

def antBody (ac : AntCtx GF) : IProp GF := iprop(∃ X, antAt ac X)

/-- **The report protocol's invariant.** -/
def antInv (ac : AntCtx GF) : IProp GF := inv antN (antBody ac)

instance antInv_persistent ac : Persistent (antInv (GF := GF) ac) := by
  unfold antInv; infer_instance

instance tokF_timeless γ t : Timeless (tokF (GF := GF) γ t) := by unfold tokF; infer_instance
instance tokSet_timeless γ ts : Timeless (tokSet (GF := GF) γ ts) := by unfold tokSet; infer_instance
instance tokAll_timeless γ Tm : Timeless (tokAll (GF := GF) γ Tm) := by unfold tokAll; infer_instance
instance regF_timeless γ i r x : Timeless (regF (GF := GF) γ i r x) := by unfold regF; infer_instance
instance cpTk_timeless γ x : Timeless (cpTk (GF := GF) γ x) := by unfold cpTk; infer_instance
instance cpTkO_timeless γ o : Timeless (cpTkO (GF := GF) γ o) := by
  cases o <;> (unfold cpTkO; infer_instance)
instance cpOut_timeless γ c : Timeless (cpOut (GF := GF) γ c) := by
  obtain ⟨cin, keep, mint⟩ := c
  unfold cpOut
  cases keep <;> rcases mint with _ | ⟨j, m⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    infer_instance
instance viewH_timeless γ i v : Timeless (viewH (GF := GF) γ i v) := by unfold viewH; infer_instance
instance slotH_timeless γ i r w : Timeless (slotH (GF := GF) γ i r w) := by unfold slotH; infer_instance
instance pendDep_timeless ac i r v σ : Timeless (pendDep (GF := GF) ac i r v σ) := by
  unfold pendDep; infer_instance
instance bootDep_timeless ac i r v : Timeless (bootDep (GF := GF) ac i r v) := by
  unfold bootDep; infer_instance
instance tkA_timeless γ i n : Timeless (tkA (GF := GF) γ i n) := by
  unfold tkA; infer_instance
instance ansDep_timeless ac i r v : Timeless (ansDep (GF := GF) ac i r v) := by
  unfold ansDep; infer_instance
instance nodeInv_timeless ac i x v σ : Timeless (nodeInv (GF := GF) ac i x v σ) := by
  unfold nodeInv; infer_instance
instance nodeAt_timeless ac X k i : Timeless (nodeAt (GF := GF) ac X k i) := by
  unfold nodeAt; infer_instance
instance antLk_timeless ac X : Timeless (antLk (GF := GF) ac X) := by
  unfold antLk
  have := ac.lk_timeless X.σ (durs X.V)
  have : Timeless (github_com.hashicorp.raft.gprot.psLb (GF := GF) ac.γg X.σ) := by
    unfold github_com.hashicorp.raft.gprot.psLb github_com.hashicorp.raft.gprot.GLb
      github_com.hashicorp.raft.gprot.srvLbs github_com.hashicorp.raft.gprot.termLb
      github_com.hashicorp.raft.gprot.durLb
    infer_instance
  infer_instance
instance antAt_timeless ac X : Timeless (antAt (GF := GF) ac X) := by
  unfold antAt
  have : Timeless ([∗list] k ↦ i ∈ ac.ids, nodeAt (GF := GF) ac X k i) :=
    BigSepL.bigSepL_timeless (fun _ => inferInstance)
  infer_instance
instance antBody_timeless ac : Timeless (antBody (GF := GF) ac) := by
  unfold antBody; infer_instance

/-! ## The taken counter's authority (helper bt) -/

theorem monoNat_split_half (γ : GName) (n : Nat) :
    monoNatAuthOwn (GF := GF) γ 1 n ⊣⊢ monoNatAuthOwn γ (1 : Qp).half n ∗ monoNatAuthOwn γ (1 : Qp).half n := by
  conv => lhs; rw [← Qp.half_add_half 1]
  exact (monoNatAuthOwn_fractional γ n).fractional _ _

theorem tkA_lb (γ : AntNames) (i : SID) (n : Nat) :
    tkA (GF := GF) γ i n ⊢ monoNatLbOwn (γ.tk i) n ∗ tkA γ i n := by
  unfold tkA
  iintro (⟨%h, H⟩ | H)
  · subst h
    ihave #Hl := monoNatLbOwn_get _ _ _ $$ H
    iframe Hl
    ileft; iframe H; ipureintro; rfl
  · ihave #Hl := monoNatLbOwn_get _ _ _ $$ H
    iframe Hl
    iright; iexact H

theorem tkA_valid (γ : AntNames) (i : SID) (n m : Nat) :
    tkA (GF := GF) γ i n ∗ monoNatLbOwn (γ.tk i) m ⊢ ⌜m ≤ n⌝ ∗ tkA γ i n := by
  unfold tkA
  iintro ⟨(⟨%h, H⟩ | H), #Hl⟩
  · subst h
    ihave %hv := monoNatLbOwn_valid _ _ _ _ $$ H Hl
    isplitr; · ipureintro; exact hv.2
    ileft; iframe H; ipureintro; rfl
  · ihave %hv := monoNatLbOwn_valid _ _ _ _ $$ H Hl
    isplitr; · ipureintro; exact hv.2
    iright; iexact H

theorem tkA_full (γ : AntNames) (i : SID) (n : Nat) (h : n ≠ 0) :
    tkA (GF := GF) γ i n ⊢ monoNatAuthOwn (γ.tk i) 1 n := by
  unfold tkA
  iintro (⟨%h0, -⟩ | H)
  · exact absurd h0 h
  · iexact H

/-- **The boot ticket** (the taken counter's other half) finds the node unbooted, and makes the authority
whole. -/
theorem tkA_ticket (γ : AntNames) (i : SID) (n : Nat) :
    tkA (GF := GF) γ i n ∗ monoNatAuthOwn (γ.tk i) (1 : Qp).half 0 ⊢
      ⌜n = 0⌝ ∗ monoNatAuthOwn (γ.tk i) 1 0 := by
  unfold tkA
  iintro ⟨(⟨%h0, H⟩ | H), Ht⟩
  · subst h0
    isplitr; · ipureintro; rfl
    iapply (monoNat_split_half _ 0).2
    iframe H Ht
  · ihave %hv := monoNatAuthOwn_agree _ _ _ _ _ $$ H Ht
    exfalso
    have h := hv.1
    simp only [Qp.le_iff, Qp.val_add, Qp.val_one, Qp.val_half] at h
    grind

/-! ## The tracer's resources -/

/-- **Node `i` idle** (the tracer, in its sink's lock): `r` reports registered, all claimed, its view
`v`. -/
def idleTok (ac : AntCtx GF) (i : SID) (r : Nat) (v : NodeV) : IProp GF :=
  iprop(slotH ac.γ i r false ∗ viewH ac.γ i v)

/-- **Node `i` waiting** for the answer to its report `r` (event `ev`, to give view `v'`, tokens `nt` and
the tickets of `c`). -/
def waitTokC (ac : AntCtx GF) (i : SID) (r : Nat) (ev : Event) (v' : NodeV) (nt : List Tok) (c : CpIO) :
    IProp GF :=
  iprop(slotH ac.γ i r true ∗ regF ac.γ i r (ev, v', nt, c) ∗ ⌜r < 2 ^ 64⌝)

/-- **Node `i` waiting**, its report carrying no ticket. -/
def waitTok (ac : AntCtx GF) (i : SID) (r : Nat) (ev : Event) (v' : NodeV) (nt : List Tok) : IProp GF :=
  waitTokC ac i r ev v' nt cpNone

/-! ## The `ReportProto` instance -/

/-- The collector's ghost (`G`): its half of the nodes table and the checker's state, the checker with
no verdict field set, and the invariant. -/
def antG (ac : AntCtx GF) (nodes : List (w64 × w64)) (c : Checker) : IProp GF :=
  iprop(ghostVar ac.γ.coll (1 : Qp).half (nodes, c.state) ∗ ⌜c.verdict = {}⌝ ∗ antInv ac)

/-- `sent n g s ev`: node `n`'s report `s` of generation `1` is registered, with event `ev`. -/
def antSent (ac : AntCtx GF) (n : Nat) (g s : w64) (ev : Event) : IProp GF :=
  iprop(∃ i, ⌜ac.ids[n - 1]? = some i ∧ 1 ≤ n ∧ g = W64 1⌝ ∗
    ∃ x : RegV, regF ac.γ i (uint.nat s) x ∗ ⌜x.1 = ev⌝)

/-- `taken n g s`: the collector took node `n`'s reports up to `s`, of generation `1`. -/
def antTaken (ac : AntCtx GF) (n : Nat) (g s : w64) : IProp GF :=
  iprop(∃ i, ⌜ac.ids[n - 1]? = some i ∧ g = W64 1⌝ ∗ monoNatLbOwn (ac.γ.tk i) (uint.nat s))

/-- `stale n g`: generation `g` is older than every one a tracer reports in (`0`). -/
def antStale (_ac : AntCtx GF) (_n : Nat) (g : w64) : IProp GF := iprop(⌜uint.nat g = 0⌝)

/-- **The report protocol of the traced deployment.** -/
def antProto (ac : AntCtx GF) : ReportProto GF where
  G := antG ac
  sent := antSent ac
  taken := antTaken ac
  stale := antStale ac
  sent_pers := fun _ _ _ _ => by unfold antSent; infer_instance
  taken_pers := fun _ _ _ => by unfold antTaken; infer_instance
  stale_pers := fun _ _ => by unfold antStale; infer_instance

/-! ## Tokens -/

theorem tokSet_nil (γ : AntNames) : ⊢ tokSet (GF := GF) γ [] := by
  unfold tokSet
  iintro !> %t %ht
  simp at ht

theorem tokSet_cons (γ : AntNames) (t : Tok) (ts : List Tok) :
    tokF (GF := GF) γ t ∗ tokSet γ ts ⊢ tokSet γ (t :: ts) := by
  unfold tokSet
  iintro ⟨#Ht, #Hs⟩ !> %u %hu
  rcases List.mem_cons.mp hu with h | h
  · subst h; iexact Ht
  · iapply Hs; ipureintro; exact h

theorem tokSet_elem (γ : AntNames) (t : Tok) (ts : List Tok) (h : t ∈ ts) :
    tokSet (GF := GF) γ ts ⊢ tokF γ t := by
  unfold tokSet
  iintro #Hs
  iapply Hs; ipureintro; exact h

/-- The tokens of `ts` are in the map. -/
theorem tokSet_lookup (γ : AntNames) (Tm : GMap Tok Unit) :
    ∀ ts : List Tok, tokSet (GF := GF) γ ts ∗ ghostMapAuth γ.tok 1 Tm ⊢
      ghostMapAuth γ.tok 1 Tm ∗ ⌜∀ t ∈ ts, Tm.lookup t = some ()⌝
  | [] => by
    iintro ⟨-, Ha⟩
    iframe Ha
    ipureintro; simp
  | t :: ts => by
    iintro ⟨#Hs, Ha⟩
    ihave #Ht := tokSet_elem γ t (t :: ts) (List.mem_cons_self) $$ Hs
    ihave #Hs' : tokSet γ ts $$ []
    · unfold tokSet
      iintro !> %u %hu
      iapply Hs; ipureintro; exact List.mem_cons_of_mem t hu
    unfold tokF
    ihave %h1 := ghost_map_lookup $$ Ha Ht
    ihave ⟨Ha, %h2⟩ := tokSet_lookup γ Tm ts $$ [Hs' Ha]
    · iframe Hs' Ha
    iframe Ha
    ipureintro
    intro u hu
    rcases List.mem_cons.mp hu with h | h
    · subst h; exact h1
    · exact h2 u h

/-- **Minting** the tokens `nt` (persistent elements of the map; one minted before is handed out
again). -/
theorem toks_mint (γ : AntNames) :
    ∀ (nt : List Tok) (Tm : GMap Tok Unit), ghostMapAuth (GF := GF) γ.tok 1 Tm ∗ tokAll γ Tm ⊢
      |==> ∃ Tm' : GMap Tok Unit, ghostMapAuth γ.tok 1 Tm' ∗ tokAll γ Tm' ∗ tokSet γ nt ∗
        ⌜∀ t u, Tm'.lookup t = some u → Tm.lookup t = some u ∨ t ∈ nt⌝
  | [], Tm => by
    iintro ⟨Ha, #Hall⟩
    imodintro
    iexists Tm
    iframe Ha Hall
    isplitr
    · iapply tokSet_nil
    · ipureintro; intro t u h; exact Or.inl h
  | t :: nt, Tm => by
    iintro ⟨Ha, #Hall⟩
    -- mint `t` first
    ihave Hm : |==> ∃ Tm1 : GMap Tok Unit, ghostMapAuth γ.tok 1 Tm1 ∗
        tokAll γ Tm1 ∗ tokF γ t ∗ ⌜∀ t' u, Tm1.lookup t' = some u → Tm.lookup t' = some u ∨ t' = t⌝ $$ [Ha]
    · cases hl : Tm.lookup t with
      | some u =>
        cases u
        imodintro
        iexists Tm
        iframe Ha Hall
        isplitr
        · unfold tokAll
          iapply Hall; ipureintro; exact hl
        · ipureintro; intro t' u h; exact Or.inl h
      | none =>
        unfold tokF
        imod ghost_map_insert_persist t () hl $$ Ha with ⟨Ha, #Ht⟩
        imodintro
        iexists Tm.insert t ()
        iframe Ha Ht
        isplitr
        · unfold tokAll
          iintro !> %t' %ht'
          by_cases he : t = t'
          · subst he; unfold tokF; iexact Ht
          · rw [GMap.lookup_insert_ne _ _ he] at ht'
            iapply Hall; ipureintro; exact ht'
        · ipureintro
          intro t' u h
          by_cases he : t = t'
          · exact Or.inr he.symm
          · rw [GMap.lookup_insert_ne _ _ he] at h; exact Or.inl h
    imod Hm with ⟨%Tm1, Ha, #Hall1, #Ht, %h1⟩
    imod toks_mint γ nt Tm1 $$ [Ha] with ⟨%Tm', Ha, #Hall', #Hs, %h2⟩
    · iframe Ha Hall1
    imodintro
    iexists Tm'
    iframe Ha Hall'
    isplitr
    · iapply tokSet_cons; iframe Ht Hs
    · ipureintro
      intro t' u h
      rcases h2 t' u h with h | h
      · rcases h1 t' u h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons.mpr (Or.inl h))
      · exact Or.inr (List.mem_cons_of_mem t h)

/-! ## Opening the invariant -/

/-- **A step of the invariant**: from its state `X` and `P`, a ghost update to some state and `Q`. -/
theorem antInv_acc (ac : AntCtx GF) (E : CoPset) (hE : ↑antN ⊆ E) (P Q : IProp GF)
    (h : ∀ X, antAt ac X ∗ P ⊢ |==> ((∃ X', antAt ac X') ∗ Q)) :
    antInv ac ∗ P ⊢ |={E}=> Q := by
  unfold antInv
  iintro ⟨#Hinv, HP⟩
  imod inv_acc_timeless hE $$ Hinv with ⟨Hi, Hcl⟩
  unfold antBody
  icases Hi with ⟨%X, Hi⟩
  imod h X $$ [Hi HP] with ⟨Hi, HQ⟩
  · iframe Hi HP
  imod Hcl $$ Hi with -
  imodintro
  iexact HQ

/-- **A step of the invariant with a fancy update** at the mask left inside (`gprot`'s and the link's
invariants opened: `sync_step`, `made_step`). -/
theorem antInv_accF (ac : AntCtx GF) (E : CoPset) (hE : ↑antN ⊆ E) (P Q : IProp GF)
    (h : ∀ X, antAt ac X ∗ P ⊢ |={E \ ↑antN}=> ((∃ X', antAt ac X') ∗ Q)) :
    antInv ac ∗ P ⊢ |={E}=> Q := by
  unfold antInv
  iintro ⟨#Hinv, HP⟩
  imod inv_acc_timeless hE $$ Hinv with ⟨Hi, Hcl⟩
  unfold antBody
  icases Hi with ⟨%X, Hi⟩
  imod h X $$ [Hi HP] with ⟨Hi, HQ⟩
  · iframe Hi HP
  imod Hcl $$ Hi with -
  imodintro
  iexact HQ

/-- The other nodes' parts carry over to `X'` when their entries, views and `σ` are unchanged. -/
theorem nodes_frame (ac : AntCtx GF) (X X' : AntSt) (k : Nat) (i : SID) (hk : ac.ids[k]? = some i)
    (hnd : ac.ids.Nodup) (hn : ∀ k', k' ≠ k → X'.nodes[k']? = X.nodes[k']?)
    (hV : ∀ j, j ≠ i → X'.V j = X.V j) (hσ : X'.σ = X.σ) :
    ⊢ □ (∀ k' y, ⌜ac.ids[k']? = some y⌝ → ⌜k' ≠ k⌝ → nodeAt (GF := GF) ac X k' y -∗ nodeAt ac X' k' y) := by
  iintro !> %k' %y %hy %hne H
  have hyi : y ≠ i := nodup_ne hnd hy hk hne
  unfold nodeAt
  rw [hn k' hne, hV y hyi, hσ]
  iexact H

/-- A node's part survives a move of `σ` that keeps it. -/
theorem nodeInv_move (ac : AntCtx GF) (i : SID) (x : w64 × w64) (v : NodeV) (σ σ' : PState)
    (hg : GrowsH σ σ') (hk : NodeKeeps i v.dur σ σ') :
    nodeInv (GF := GF) ac i x v σ ⊢ nodeInv ac i x v σ' := by
  unfold nodeInv
  iintro ⟨%n, %r, %w, %Rm, Hs, Ht, Hr, Hv, Hep, %hp, Hc⟩
  iexists n, r, w, Rm
  iframe Hs Ht Hr Hv Hep
  isplitr
  · ipureintro; exact hp
  icases Hc with (%h | ⟨%hw, (⟨%hr, (Hd | Hb)⟩ | ⟨%hr, Ha⟩)⟩)
  · ileft; ipureintro; exact h
  · iright
    isplitr; · ipureintro; exact hw
    ileft
    isplitr; · ipureintro; exact hr
    ileft
    unfold pendDep
    icases Hd with ⟨%ev, %v', %nt, %toks, %A, %c, Hreg, Hvw, Hts, Hcin, Htr, %hd⟩
    iexists ev, v', nt, toks, A, c
    iframe Hreg Hvw Hts Hcin Htr
    ipureintro
    exact ⟨hd.1, hd.2.1, hd.2.1 σ σ' hd.2.2.1 hg hk, hd.2.2.2⟩
  · iright
    isplitr; · ipureintro; exact hw
    ileft
    isplitr; · ipureintro; exact hr
    iright
    iexact Hb
  · iright
    isplitr; · ipureintro; exact hw
    iright
    iframe Ha
    ipureintro; exact hr

/-- The other nodes' parts carry over to `X'` (same entries and views) when `σ` moves keeping each of
them. -/
theorem nodes_frame_move (ac : AntCtx GF) (X X' : AntSt) (k : Nat) (i : SID) (hk : ac.ids[k]? = some i)
    (hnd : ac.ids.Nodup) (hn : X'.nodes = X.nodes) (hV : ∀ j, j ≠ i → X'.V j = X.V j)
    (hmv : ∀ j, j ∈ ac.ids → j ≠ i → GrowsH X.σ X'.σ ∧ NodeKeeps j (X.V j).dur X.σ X'.σ) :
    ⊢ □ (∀ k' y, ⌜ac.ids[k']? = some y⌝ → ⌜k' ≠ k⌝ → nodeAt (GF := GF) ac X k' y -∗ nodeAt ac X' k' y) := by
  iintro !> %k' %y %hy %hne H
  have hyi : y ≠ i := nodup_ne hnd hy hk hne
  obtain ⟨hg, hkp⟩ := hmv y (List.mem_of_getElem? hy) hyi
  unfold nodeAt
  rw [hn, hV y hyi]
  icases H with ⟨%x, %hx, H⟩
  iexists x
  isplitr
  · ipureintro; exact hx
  · iapply nodeInv_move ac y x (X.V y) X.σ X'.σ hg hkp $$ H

theorem nodeAt_open (ac : AntCtx GF) (X : AntSt) (k : Nat) (i : SID) :
    nodeAt (GF := GF) ac X k i ⊢ ∃ x, ⌜X.nodes[k]? = some x⌝ ∗ nodeInv ac i x (X.V i) X.σ := by
  unfold nodeAt
  iintro H
  iexact H

theorem nodeAt_mk (ac : AntCtx GF) (X : AntSt) (k : Nat) (i : SID) (x : w64 × w64) (v : NodeV)
    (σ : PState) (hx : X.nodes[k]? = some x) (hv : X.V i = v) (hσ : X.σ = σ) :
    nodeInv (GF := GF) ac i x v σ ⊢ nodeAt ac X k i := by
  unfold nodeAt
  rw [hv, hσ]
  iintro H
  iexists x
  isplitr
  · ipureintro; exact hx
  · iexact H

theorem antAt_open (ac : AntCtx GF) (X : AntSt) :
    antAt (GF := GF) ac X ⊢ ghostVar ac.γ.coll (1 : Qp).half (X.nodes, X.S) ∗ ghostMapAuth ac.γ.tok 1 X.Tm ∗
      ghostMapAuth ac.γ.cp 1 X.Cm ∗ tokAll ac.γ X.Tm ∗ ⌜antPure ac X⌝ ∗ antLk ac X ∗
      ([∗list] k ↦ i ∈ ac.ids, nodeAt ac X k i) := by
  unfold antAt
  iintro H
  iexact H

theorem antAt_intro (ac : AntCtx GF) (X : AntSt) (h : antPure ac X) :
    ghostVar (GF := GF) ac.γ.coll (1 : Qp).half (X.nodes, X.S) ∗ ghostMapAuth ac.γ.tok 1 X.Tm ∗
      ghostMapAuth ac.γ.cp 1 X.Cm ∗ tokAll ac.γ X.Tm ∗ antLk ac X ∗
      ([∗list] k ↦ i ∈ ac.ids, nodeAt ac X k i) ⊢ antAt ac X := by
  unfold antAt
  iintro ⟨H1, H2, H6, H3, H5, H4⟩
  iframe H1 H2 H6 H3 H5 H4
  ipureintro; exact h

/-! ## The collector's side: taking a report -/

/-- `inSeq` at generation `1` on a node's entry: the report is the one after its `n` taken. -/
theorem inSeq_next (x : w64 × w64) (s : w64) (n : Nat) (hseq : inSeq x (W64 1) s)
    (hn : uint.nat x.2 = n) (hn1 : n ≠ 0 → x.1 = W64 1) :
    uint.nat s = n + 1 := by
  rcases hseq with ⟨_, h2⟩ | ⟨h1, h2⟩
  · omega
  · by_cases h : n = 0
    · omega
    · rw [hn1 h] at h1; exact absurd h1 (Nat.lt_irrefl _)

/-- The deposited ticket is in the map. -/
theorem cpTkO_lookup (γ : AntNames) (Cm : GMap CpT Unit) (o : Option CpT) :
    ghostMapAuth (GF := GF) γ.cp 1 Cm ∗ cpTkO γ o ⊢
      ghostMapAuth γ.cp 1 Cm ∗ cpTkO γ o ∗ ⌜∀ y, o = some y → Cm.lookup y = some ()⌝ := by
  cases o with
  | none =>
    iintro ⟨Ha, Ht⟩
    iframe Ha Ht
    ipureintro; intro y h; cases h
  | some x =>
    simp only [cpTkO, cpTk]
    iintro ⟨Ha, Ht⟩
    ihave %h := ghost_map_lookup $$ Ha Ht
    iframe Ha Ht
    ipureintro; intro y hy; cases hy; exact h

open Classical in
/-- **A take's tickets**: the deposited ticket spent unless kept, the send's ticket minted (fresh), the
answer's tickets (`cpOut`) handed out; the counts move as `cp_step.law` asks (`cp_count`). -/
theorem cp_take (γ : AntNames) (Cm : GMap CpT Unit) (ev : Event) (c : CpIO) (hc : CpOk ev c)
    (hin : ∀ y, c.1 = some y → Cm.lookup y = some ()) :
    ghostMapAuth (GF := GF) γ.cp 1 Cm ∗ cpTkO γ c.1 ⊢ |==> ∃ Cm' : GMap CpT Unit,
      ghostMapAuth γ.cp 1 Cm' ∗ cpOut γ c ∗
      ⌜(∀ j m, cpN Cm' j m + (if RepliesAE ev j m then 1 else 0) ≤
          cpN Cm j m + (if SendsAE ev j m then 1 else 0)) ∧
        (∀ j m, RepliesAE ev j m → 0 < cpN Cm j m)⌝ := by
  obtain ⟨cin, keep, mint⟩ := c
  iintro ⟨Ha, Ht⟩
  ihave Hm1 : |==> ∃ Cm1 : GMap CpT Unit, ghostMapAuth γ.cp 1 Cm1 ∗
      (if keep then cpTkO γ cin else iprop(True)) ∗
      ⌜∀ j m, cpN Cm1 j m + (if keep = false ∧ ∃ id, cin = some (j, m, id) then 1 else 0) =
        cpN Cm j m⌝ $$ [Ha Ht]
  · cases keep with
    | true =>
      imodintro
      iexists Cm
      iframe Ha
      isplitl [Ht]
      · simp only [if_true]; iexact Ht
      · ipureintro; intro j m; simp
    | false =>
      cases cin with
      | none =>
        imodintro
        iexists Cm
        iframe Ha
        isplitl []
        · simp only [Bool.false_eq_true, if_false]; itrivial
        · ipureintro; intro j m; simp
      | some x =>
        simp only [cpTkO, cpTk]
        imod ghost_map_delete $$ Ha Ht with Ha
        imodintro
        iexists Cm.delete x
        iframe Ha
        isplitl []
        · simp only [Bool.false_eq_true, if_false]; itrivial
        · ipureintro
          intro j m
          obtain ⟨xj, xm, xid⟩ := x
          have hd := cpN_delete Cm (xj, xm, xid) (hin _ rfl) j m
          by_cases hx : xj = j ∧ xm = m
          · obtain ⟨rfl, rfl⟩ := hx
            rw [if_pos (⟨rfl, rfl⟩ : (xj, xm, xid).1 = xj ∧ (xj, xm, xid).2.1 = xm)] at hd
            rw [if_pos (by first | exact ⟨rfl, xid, rfl⟩ | exact ⟨trivial, xid, rfl⟩)]
            exact hd
          · rw [if_neg (show ¬ ((xj, xm, xid).1 = j ∧ (xj, xm, xid).2.1 = m) from hx)] at hd
            rw [if_neg (fun ⟨_, id, h⟩ => hx (by cases h; exact ⟨rfl, rfl⟩))]
            exact hd
  imod Hm1 with ⟨%Cm1, Ha, Hk, %h1⟩
  cases mint with
  | none =>
    imodintro
    iexists Cm1
    iframe Ha
    isplitl [Hk]
    · unfold cpOut
      simp only
      iframe Hk
    · ipureintro
      exact cp_count Cm Cm1 Cm1 ev (cin, keep, none) hc hin h1 (fun j m => by simp)
  | some jm =>
    obtain ⟨j0, m0⟩ := jm
    obtain ⟨id, hid⟩ := cp_fresh Cm1 j0 m0
    imod ghost_map_insert (j0, m0, id) () hid $$ Ha with ⟨Ha, Hn⟩
    imodintro
    iexists Cm1.insert (j0, m0, id) ()
    iframe Ha
    isplitl [Hk Hn]
    · unfold cpOut
      simp only
      iframe Hk
      iexists id
      unfold cpTk
      iexact Hn
    · ipureintro
      refine cp_count Cm Cm1 _ ev (cin, keep, some (j0, m0)) hc hin h1 (fun j m => ?_)
      rw [cpN_insert Cm1 _ hid j m]
      by_cases e : j0 = j ∧ m0 = m
      · obtain ⟨rfl, rfl⟩ := e
        simp
      · rw [if_neg (show ¬ ((j0, m0, id).1 = j ∧ (j0, m0, id).2.1 = m) from e)]
        rw [if_neg (fun h => e (by simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h))]

/-- **Node `i` takes its report** (the pending deposit at `uint.nat s`): the deposit's acceptance gives
the checker's next state, `i`'s view moves to the report's, its answer is left for the tracer (with the
tickets it carries), the tokens are minted, the copy count kept (`cp_step.law`), and `taken` holds of
`s`. (Helper bt: a boot's deposit is accepted by `sim_boot.law`, the node not ready (`hrd`: no report of it
taken); only node `i` becomes ready.) -/
theorem node_take (ac : AntCtx GF) (hL : tok_stable.law) (hC : cp_step.law) (hB : sim_boot.law)
    (hRs : ready_step.law) (i : SID) (x : w64 × w64)
    (σ : PState) (S : State) (V : SID → NodeV) (Tm : GMap Tok Unit) (Cm : GMap CpT Unit) (s : w64)
    (x0 : RegV) (hsim : Sim ac.cfg S σ V) (hP : PInv σ) (hR : RunInv σ) (hi : i ∈ σ.srvs)
    (htm : ∀ t u, Tm.lookup t = some u → TokOk S t) (hcm : CopyOk S Cm) (hseq : inSeq x (W64 1) s)
    (hrd : nameOf i ∈ S.ready → uint.nat x.2 ≠ 0) :
    nodeInv (GF := GF) ac i x (V i) σ ∗ regF ac.γ i (uint.nat s) x0 ∗ ghostMapAuth ac.γ.tok 1 Tm ∗
      tokAll ac.γ Tm ∗ ghostMapAuth ac.γ.cp 1 Cm ⊢
    |==> ∃ (S' : State) (v' : NodeV) (Tm' : GMap Tok Unit) (Cm' : GMap CpT Unit),
      ⌜Takes S x0.1 S' ∧ Sim ac.cfg S' σ (upd V i v') ∧ (∀ t u, Tm'.lookup t = some u → TokOk S' t) ∧
        v'.dur = (V i).dur ∧ CopyOk S' Cm' ∧ (∀ y ∈ S'.ready, y ∈ S.ready ∨ y = nameOf i) ∧ uint.nat s ≠ 0⌝ ∗
      nodeInv ac i (W64 1, s) v' σ ∗ ghostMapAuth ac.γ.tok 1 Tm' ∗ tokAll ac.γ Tm' ∗
      ghostMapAuth ac.γ.cp 1 Cm' ∗ monoNatLbOwn (ac.γ.tk i) (uint.nat s) := by
  unfold nodeInv pendDep bootDep ansDep viewH regF tokF
  iintro ⟨⟨%n, %r, %w, %Rm, Hslot, Htk, Hrm, Hview, Hep, %hp, Hc⟩, #Hreg, Htok, #Hall, Hcp⟩
  obtain ⟨hRm, hn, hn0, hn1, hnv⟩ := hp
  ihave %hl := ghost_map_lookup $$ Hrm Hreg
  have hsr := hRm _ _ hl
  have hs : uint.nat s = n + 1 := inSeq_next x s n hseq hn hn1
  icases Hc with (%hw | ⟨%hw, (⟨%hr, (Hd | Hb)⟩ | ⟨%hr, Ha⟩)⟩)
  · iexfalso; ipureintro; omega
  · icases Hd with ⟨%ev', %v', %nt, %toks, %A, %c, #Hreg', Hview', #Hts, Hcin, #Hrdy, %hd⟩
    obtain ⟨hacc, _hst, hA, hboot, hvd, hcpok, hnode⟩ := hd
    subst hw
    have hrs : r = uint.nat s := by omega
    subst hrs
    ihave %hx := ghostMapElem_agree _ _ _ _ _ _ $$ Hreg Hreg'
    subst hx
    -- the node is ready (its readiness token), so a report of it was taken
    ihave %hlr := ghost_map_lookup $$ Htok Hrdy
    have hnz : n ≠ 0 := by
      have := hrd (htm _ _ hlr); omega
    ihave Htk := tkA_full ac.γ i n hnz $$ Htk
    ihave ⟨Htok, %htoks⟩ := tokSet_lookup ac.γ Tm toks $$ [Hts Htok]
    · iframe Hts Htok
    ihave ⟨Hcp, Hcin, %hin⟩ := cpTkO_lookup ac.γ Cm c.1 $$ [Hcp Hcin]
    · iframe Hcp Hcin
    obtain ⟨S', hT, hsim', hnt⟩ :=
      hacc S σ V Cm hsim hP hR hi rfl (fun t ht => htm t () (htoks t ht)) hA hcm hin
    imod cp_take ac.γ Cm ev' c hcpok hin $$ [Hcp Hcin] with ⟨%Cm', Hcp, Hout, %hcnt⟩
    · iframe Hcp Hcin
    imod ghostVar_update_halves v' _ _ _ $$ Hview Hview' with ⟨Hview, Hview'⟩
    imod mono_nat_own_update (uint.nat s) (by omega) $$ Htk with ⟨Htk, #Hlb⟩
    imod toks_mint ac.γ nt Tm $$ [Htok] with ⟨%Tm', Htok, #Hall', #Hnt, %hTm'⟩
    · iframe Htok Hall
    imodintro
    iexists S', v', Tm', Cm'
    isplitr
    · ipureintro
      refine ⟨hT, hsim', ?_, hvd, hC _ S σ V _ S' Cm Cm' hsim hP (Or.inl hboot) hcpok.1 hT hcm hcnt.1 hcnt.2,
        fun y hy => by rw [← hnode]; exact hRs _ S σ V _ S' hsim hP (Or.inl hboot) hT y hy, by omega⟩
      intro t u h
      rcases hTm' t u h with h | h
      · exact hL _ S σ V _ S' t hsim hP (Or.inl hboot) hT (htm t u h)
      · exact hnt t h
    iframe Htok Hall' Hcp Hlb
    iexists (uint.nat s), (uint.nat s), true, Rm
    iframe Hslot Hrm Hview
    isplitl [Htk]
    · unfold tkA; iright; iexact Htk
    isplitl [Hep]
    · rw [hvd]; iexact Hep
    isplitr
    · ipureintro
      refine ⟨hRm, rfl, fun h => by omega, fun _ => rfl, fun h => by omega⟩
    iright
    isplitr; · ipureintro; rfl
    iright
    isplitr; · ipureintro; rfl
    iexists ev', nt, c
    iframe Hreg' Hview' Hnt Hout
  · -- the boot: the node unbooted (the ticket), not ready, at its bootstrapped view
    icases Hb with ⟨#Hreg', Hview', Hbt, %hb⟩
    obtain ⟨hlog, hfl, htn⟩ := hb
    subst hw
    ihave ⟨%hn0', Htk⟩ := tkA_ticket ac.γ i n $$ [Htk Hbt]
    · iframe Htk Hbt
    subst hn0'
    have hrs : r = uint.nat s := by omega
    subst hrs
    ihave %hx := ghostMapElem_agree _ _ _ _ _ _ $$ Hreg Hreg'
    subst hx
    have hnr : nameOf i ∉ S.ready := fun h => hrd h (by omega)
    obtain ⟨S', hT, hsim', hrd'⟩ := hB ac.cfg S σ V i hsim hP hi hnr hlog hfl htn
    have hT' : Takes S (bootEv i (V i)) S' := hT
    have hbn : (bootEv i (V i)).node = nameOf i := rfl
    have hbo : (bootEv i (V i)).node ∉ S.ready := by rw [hbn]; exact hnr
    have hnrep : ∀ j m, ¬ RepliesAE (bootEv i (V i)) j m :=
      fun j m h => absurd h.1 (by show go!"boot" ≠ go!"rpc.reply"; decide)
    imod mono_nat_own_update (uint.nat s) (by omega) $$ Htk with ⟨Htk, #Hlb⟩
    imod toks_mint ac.γ [Tok.ready (nameOf i)] Tm $$ [Htok] with ⟨%Tm', Htok, #Hall', #Hnt, %hTm'⟩
    · iframe Htok Hall
    imodintro
    iexists S', V i, Tm', Cm
    isplitr
    · ipureintro
      refine ⟨hT', by rw [upd_self]; exact hsim', ?_, rfl,
        hC _ S σ V _ S' Cm Cm hsim hP (Or.inr hbo) (by show ([] : Str) ≠ go!"snapshot"; decide) hT' hcm
          (fun j m => by rw [if_neg (hnrep j m)]; omega) (fun j m h => absurd h (hnrep j m)),
        fun y hy => by rw [← hbn]; exact hRs _ S σ V _ S' hsim hP (Or.inr hbo) hT' y hy, by omega⟩
      intro t u h
      rcases hTm' t u h with h | h
      · exact hL _ S σ V _ S' t hsim hP (Or.inr hbo) hT' (htm t u h)
      · rw [List.mem_singleton] at h; subst h; exact hrd'
    iframe Htok Hall' Hcp Hlb
    iexists (uint.nat s), (uint.nat s), true, Rm
    iframe Hslot Hrm Hview Hep
    isplitl [Htk]
    · unfold tkA; iright; iexact Htk
    isplitr
    · ipureintro
      refine ⟨hRm, rfl, fun h => by omega, fun _ => rfl, fun h => by omega⟩
    iright
    isplitr; · ipureintro; rfl
    iright
    isplitr; · ipureintro; rfl
    iexists bootEv i (V i), [Tok.ready (nameOf i)], cpNone
    iframe Hreg' Hview' Hnt
    unfold cpOut cpNone cpTkO
    simp only [if_true]
    isplitr <;> itrivial
  · iexfalso; ipureintro; omega

/-- **A take, on the invariant's state.** -/
theorem take_step (ac : AntCtx GF) (hL : tok_stable.law) (hC : cp_step.law) (hB : sim_boot.law)
    (hRs : ready_step.law) (X : AntSt) (nodes : List (w64 × w64))
    (c : Checker) (k : Nat) (i : SID) (s : w64) (ev : Event) (x : w64 × w64)
    (x0 : RegV) (hik : ac.ids[k]? = some i) (hdone : c.done = false)
    (hverd : c.verdict = {}) (hx : nodes[k]? = some x) (hseq : inSeq x (W64 1) s) (hx0 : x0.1 = ev) :
    antAt (GF := GF) ac X ∗ (regF ac.γ i (uint.nat s) x0 ∗ ghostVar ac.γ.coll (1 : Qp).half (nodes, c.state)) ⊢
    |==> ((∃ X', antAt ac X') ∗ (∃ c' : Checker, ⌜c.next ev = .ok c' ∧ c'.done = false ∧ c'.verdict = {}⌝ ∗
      ghostVar ac.γ.coll (1 : Qp).half (nodes.set k (W64 1, s), c'.state) ∗
      monoNatLbOwn (ac.γ.tk i) (uint.nat s))) := by
  iintro ⟨HX, #Hreg, Hc⟩
  ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, Hlk, Hnodes⟩ := antAt_open ac X $$ HX
  ihave %he := ghostVar_agree _ _ _ _ _ $$ Hc Hcoll
  obtain ⟨hsim, hP, hsrvs, hnd, hlen, htm, hcm, hR, hRd⟩ := hp
  simp only [Prod.mk.injEq] at he
  obtain ⟨hn, hS⟩ := he
  subst hn
  ihave ⟨Hk, Hrest⟩ := BigSepL.bigSepL_lookup_acc_impl (Φ := nodeAt (GF := GF) ac X) hik $$ Hnodes
  ihave ⟨%x', %hx', Hk⟩ := nodeAt_open ac X k i $$ Hk
  rw [hx] at hx'
  cases hx'
  have hi : i ∈ X.σ.srvs := by rw [hsrvs]; exact List.mem_of_getElem? hik
  imod node_take ac hL hC hB hRs i x X.σ X.S X.V X.Tm X.Cm s x0 hsim hP hR hi htm hcm hseq
    (hRd k i x hik hx) $$ [Hk Hreg Htok Hall Hcp]
    with ⟨%S', %v', %Tm', %Cm', %hq, Hk, Htok, #Hall', Hcp, #Hlb⟩
  · iframe Hk Hreg Htok Hall Hcp
  obtain ⟨hT, hsim', htm', hvd, hcm', hrn, hs0⟩ := hq
  rw [hx0] at hT
  obtain ⟨c', hnext, hd', hst'⟩ := hT
  have hc : c = { state := c.state } := checker_eta hdone hverd
  have hnext' : c.next ev = .ok c' := by rw [hc, hS]; exact hnext
  have hv' : c'.verdict = {} := by rw [(next_verdict hnext' hd').2, hverd]
  imod ghostVar_update_halves (X.nodes.set k (W64 1, s), S') _ _ _ $$ Hc Hcoll with ⟨Hc, Hcoll⟩
  have hk_lt : k < X.nodes.length := (List.getElem?_eq_some_iff.mp hx).1
  have hRd' : ReadyOk ac.ids ⟨X.nodes.set k (W64 1, s), S', X.σ, upd X.V i v', Tm', Cm'⟩ := by
    intro k' y x' hy hx' hyr
    by_cases hkk : k' = k
    · subst hkk
      simp only [List.getElem?_set_self hk_lt] at hx'
      cases hx'
      exact hs0
    · simp only [List.getElem?_set_ne (Ne.symm hkk)] at hx'
      have hyi : y ≠ i := nodup_ne hnd hy hik hkk
      rcases hrn (nameOf y) hyr with h | h
      · exact hRd k' y x' hy hx' h
      · exact absurd (nameOf_inj h) hyi
  ihave Hk' := nodeAt_mk ac ⟨X.nodes.set k (W64 1, s), S', X.σ, upd X.V i v', Tm', Cm'⟩ k i (W64 1, s) v' X.σ
    (by simp [List.getElem?_set_self hk_lt]) (by simp) rfl $$ Hk
  ihave #Hf := nodes_frame (GF := GF) ac X ⟨X.nodes.set k (W64 1, s), S', X.σ, upd X.V i v', Tm', Cm'⟩ k i hik hnd
    (fun k' hk' => List.getElem?_set_ne (Ne.symm hk')) (fun j hj => upd_ne X.V i j v' hj) rfl
  ihave Hl := Hrest $$ %(nodeAt (GF := GF) ac ⟨X.nodes.set k (W64 1, s), S', X.σ, upd X.V i v', Tm', Cm'⟩) Hf Hk'
  ihave Hlk : antLk ac ⟨X.nodes.set k (W64 1, s), S', X.σ, upd X.V i v', Tm', Cm'⟩ $$ [Hlk]
  · unfold antLk
    have hd : durs (upd X.V i v') = durs X.V := durs_upd X.V i v' hvd
    simp only
    rw [hd]
    iexact Hlk
  imodintro
  isplitl [Hcoll Htok Hcp Hall' Hlk Hl]
  · iexists ⟨X.nodes.set k (W64 1, s), S', X.σ, upd X.V i v', Tm', Cm'⟩
    iapply antAt_intro ac ⟨X.nodes.set k (W64 1, s), S', X.σ, upd X.V i v', Tm', Cm'⟩
      ⟨hsim', hP, hsrvs, hnd, by simp [hlen], htm', hcm', hR, hRd'⟩
    iframe Hcoll Htok Hcp Hall' Hlk Hl
  · iexists c'
    rw [hst']
    iframe Hc Hlb
    ipureintro
    exact ⟨hnext', hd', hv'⟩

/-- **A resend or a stale report, on the invariant's state**: the node's entry, read. -/
theorem read_step (ac : AntCtx GF) (X : AntSt) (nodes : List (w64 × w64)) (c : Checker) (k : Nat)
    (i : SID) (x : w64 × w64) (hik : ac.ids[k]? = some i) (hx : nodes[k]? = some x) :
    antAt (GF := GF) ac X ∗ ghostVar ac.γ.coll (1 : Qp).half (nodes, c.state) ⊢
    |==> ((∃ X', antAt ac X') ∗ (ghostVar ac.γ.coll (1 : Qp).half (nodes, c.state) ∗
      monoNatLbOwn (ac.γ.tk i) (uint.nat x.2) ∗
      ⌜(uint.nat x.2 = 0 → x.1 = W64 0) ∧ (uint.nat x.2 ≠ 0 → x.1 = W64 1)⌝)) := by
  iintro ⟨HX, Hc⟩
  ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, Hlk, Hnodes⟩ := antAt_open ac X $$ HX
  ihave %he := ghostVar_agree _ _ _ _ _ $$ Hc Hcoll
  simp only [Prod.mk.injEq] at he
  obtain ⟨hn, hS⟩ := he
  subst hn
  ihave ⟨Hk, Hrest⟩ := BigSepL.bigSepL_lookup_acc_impl (Φ := nodeAt (GF := GF) ac X) hik $$ Hnodes
  ihave ⟨%x', %hx', Hk⟩ := nodeAt_open ac X k i $$ Hk
  rw [hx] at hx'
  cases hx'
  unfold nodeInv
  icases Hk with ⟨%n, %r, %w, %Rm, Hslot, Htk, Hrm, Hview, Hep, %hq, Hcase⟩
  obtain ⟨hRm, hn, hn0, hn1, hnv⟩ := hq
  ihave ⟨#Hlb, Htk⟩ := tkA_lb ac.γ i n $$ Htk
  ihave Hk : nodeInv ac i x (X.V i) X.σ $$ [Hslot Htk Hrm Hview Hep Hcase]
  · unfold nodeInv
    iexists n, r, w, Rm
    iframe Hslot Htk Hrm Hview Hep Hcase
    ipureintro; exact ⟨hRm, hn, hn0, hn1, hnv⟩
  ihave Hk := nodeAt_mk ac X k i x (X.V i) X.σ hx rfl rfl $$ Hk
  ihave Hl := Hrest $$ %(nodeAt (GF := GF) ac X) [] Hk
  · iintro !> %k' %y %_ %_ H
    iexact H
  imodintro
  isplitl [Hcoll Htok Hcp Hlk Hl]
  · iexists X
    iapply antAt_intro ac X hp
    iframe Hcoll Htok Hcp Hall Hlk Hl
  · iframe Hc
    rw [hn]
    iframe Hlb
    ipureintro
    exact ⟨hn0, hn1⟩

/-- The stale law's step: a node's entry has generation `0` or `1`. -/
theorem stale_step (ac : AntCtx GF) (X : AntSt) (nodes : List (w64 × w64)) (c : Checker) (k : Nat)
    (g : w64) (x : w64 × w64) (hx : nodes[k]? = some x) (hg : uint.nat g < uint.nat x.1) :
    antAt (GF := GF) ac X ∗ ghostVar ac.γ.coll (1 : Qp).half (nodes, c.state) ⊢
    |==> ((∃ X', antAt ac X') ∗ (ghostVar ac.γ.coll (1 : Qp).half (nodes, c.state) ∗ ⌜uint.nat g = 0⌝)) := by
  iintro ⟨HX, Hc⟩
  ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, Hlk, Hnodes⟩ := antAt_open ac X $$ HX
  ihave %he := ghostVar_agree _ _ _ _ _ $$ Hc Hcoll
  simp only [Prod.mk.injEq] at he
  obtain ⟨hn, hS⟩ := he
  subst hn
  have hlen := hp.2.2.2.2.1
  have hk : k < ac.ids.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨i, hik⟩ : ∃ i, ac.ids[k]? = some i := ⟨ac.ids[k], List.getElem?_eq_getElem hk⟩
  imod read_step ac X X.nodes c k i x hik hx $$ [Hcoll Htok Hcp Hall Hlk Hnodes Hc] with ⟨HX, Hc, -, %hq⟩
  · iframe Hc
    iapply antAt_intro ac X hp
    iframe Hcoll Htok Hcp Hall Hlk Hnodes
  imodintro
  iframe HX Hc
  ipureintro
  obtain ⟨hq0, hq1⟩ := hq
  by_cases h0 : uint.nat x.2 = 0
  · rw [hq0 h0] at hg; simp at hg
  · rw [hq1 h0] at hg; simp at hg; omega

/-! ## The tracer's side -/

/-- `stale` is never an answer to a tracer's report (generation `1`). -/
theorem antStale_one (ac : AntCtx GF) (n : Nat) : antStale (GF := GF) ac n (W64 1) ⊢ False := by
  unfold antStale
  iintro %h
  simp at h

/-- **Registering a report** (the tracer, holding its sink's lock): node `i`'s next report, its event
`ev`, deposited with the tracer's view half, its token premises and its ticket (`c`), and its
acceptance. -/
theorem node_register (ac : AntCtx GF) (i : SID) (x : w64 × w64) (vi : NodeV) (σ : PState) (r : Nat)
    (v : NodeV) (ev : Event) (v' : NodeV) (toks nt : List Tok) (A : PState → Prop) (c : CpIO)
    (hacc : AccOkC ac.cfg i v ev v' toks nt A c.1) (hst : AStable i v A) (hA : vi = v → A σ)
    (hboot : ev.e ≠ go!"boot") (hvd : v'.dur = v.dur) (hcp : CpOk ev c) (hnode : ev.node = nameOf i) :
    nodeInv (GF := GF) ac i x vi σ ∗ idleTok ac i r v ∗ tokSet ac.γ toks ∗ cpTkO ac.γ c.1 ∗
      tokF ac.γ (.ready (nameOf i)) ⊢
    |==> (nodeInv ac i x vi σ ∗ slotH ac.γ i (r + 1) true ∗ regF ac.γ i (r + 1) (ev, v', nt, c)) := by
  unfold nodeInv pendDep idleTok viewH slotH regF
  iintro ⟨⟨%n, %r0, %w, %Rm, Hslot, Htk, Hrm, Hview, Hep, %hp, Hc⟩, ⟨Hslot', Hview'⟩, #Hts, Hcin, #Hrdy⟩
  obtain ⟨hRm, hn, hn0, hn1, hnv⟩ := hp
  ihave %hsl := ghostVar_agree _ _ _ _ _ $$ Hslot Hslot'
  ihave %hvw := ghostVar_agree _ _ _ _ _ $$ Hview Hview'
  simp only [Prod.mk.injEq] at hsl
  obtain ⟨h1, h2⟩ := hsl
  subst h1; subst h2; subst hvw
  icases Hc with (%hw | ⟨%hw, -⟩)
  · obtain ⟨-, hr⟩ := hw
    have hfresh : Rm.lookup (r0 + 1) = none := by
      cases h : Rm.lookup (r0 + 1) with
      | none => rfl
      | some y => have := hRm _ _ h; omega
    imod ghost_map_insert_persist (r0 + 1) (ev, v', nt, c) hfresh $$ Hrm with ⟨Hrm, #Hreg⟩
    imod ghostVar_update_halves (r0 + 1, true) _ _ _ $$ Hslot Hslot' with ⟨Hslot, Hslot'⟩
    imodintro
    isplitr [Hslot']
    rotate_left
    · iframe Hslot' Hreg
    iexists n, (r0 + 1), true, Rm.insert (r0 + 1) (ev, v', nt, c)
    iframe Hslot Htk Hrm Hview Hep
    isplitr
    · ipureintro
      refine ⟨?_, hn, hn0, hn1, hnv⟩
      intro s y h
      by_cases he : r0 + 1 = s
      · omega
      · rw [GMap.lookup_insert_ne _ _ he] at h
        have := hRm _ _ h; omega
    iright
    isplitr; · ipureintro; rfl
    ileft
    isplitr; · ipureintro; omega
    ileft
    iexists ev, v', nt, toks, A, c
    iframe Hreg Hview' Hts Hcin Hrdy
    ipureintro
    exact ⟨hacc, hst, hA rfl, hboot, hvd, hcp, hnode⟩
  · simp at hw

theorem register_step (ac : AntCtx GF) (X : AntSt) (k : Nat) (i : SID) (r : Nat)
    (v : NodeV) (ev : Event) (v' : NodeV) (toks nt : List Tok) (A : PState → Prop) (c : CpIO)
    (hik : ac.ids[k]? = some i) (hacc : AccOkC ac.cfg i v ev v' toks nt A c.1) (hst : AStable i v A)
    (hboot : ev.e ≠ go!"boot") (hvd : v'.dur = v.dur) (hcp : CpOk ev c) (hnode : ev.node = nameOf i)
    (hA : ∀ (S : State) (σ : PState) (V : SID → NodeV), Sim ac.cfg S σ V → PInv σ → σ.srvs = ac.ids →
      V i = v → A σ) :
    antAt (GF := GF) ac X ∗ (idleTok ac i r v ∗ tokSet ac.γ toks ∗ cpTkO ac.γ c.1 ∗ tokF ac.γ (.ready (nameOf i))) ⊢
    |==> ((∃ X', antAt ac X') ∗ (slotH ac.γ i (r + 1) true ∗ regF ac.γ i (r + 1) (ev, v', nt, c))) := by
  iintro ⟨HX, Hidle, #Hts, Hcin, #Hrdy⟩
  ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, Hlk, Hnodes⟩ := antAt_open ac X $$ HX
  obtain ⟨hsim, hP, hsrvs, hnd, hlen, htm, hcm, hR⟩ := hp
  ihave ⟨Hk, Hrest⟩ := BigSepL.bigSepL_lookup_acc_impl (Φ := nodeAt (GF := GF) ac X) hik $$ Hnodes
  ihave ⟨%x, %hx, Hk⟩ := nodeAt_open ac X k i $$ Hk
  imod node_register ac i x (X.V i) X.σ r v ev v' toks nt A c hacc hst
    (fun h => hA X.S X.σ X.V hsim hP hsrvs h) hboot hvd hcp hnode $$ [Hk Hidle Hts Hcin Hrdy] with ⟨Hk, Hslot, #Hreg⟩
  · iframe Hk Hidle Hts Hcin Hrdy
  ihave Hk := nodeAt_mk ac X k i x (X.V i) X.σ hx rfl rfl $$ Hk
  ihave Hl := Hrest $$ %(nodeAt (GF := GF) ac X) [] Hk
  · iintro !> %k' %y %_ %_ H
    iexact H
  imodintro
  iframe Hslot Hreg
  iexists X
  iapply antAt_intro ac X ⟨hsim, hP, hsrvs, hnd, hlen, htm, hcm, hR⟩
  iframe Hcoll Htok Hcp Hall Hlk Hl

/-- (helper bt) **Registering the boot** (the tracer, its boot ticket in hand): the ticket finds the node
unbooted, so idle at `0` at its bootstrapped view; the boot's deposit made (`bootDep`, the ticket in it). -/
theorem node_registerBoot (ac : AntCtx GF) (i : SID) (x : w64 × w64) (vi : NodeV) (σ : PState) (r : Nat)
    (v : NodeV) :
    nodeInv (GF := GF) ac i x vi σ ∗ idleTok ac i r v ∗ monoNatAuthOwn (ac.γ.tk i) (1 : Qp).half 0 ⊢
    |==> (⌜r = 0 ∧ v = bootV ac.γg.g⌝ ∗ nodeInv ac i x vi σ ∗ slotH ac.γ i 1 true ∗
      regF ac.γ i 1 (bootEv i v, v, [Tok.ready (nameOf i)], cpNone)) := by
  unfold nodeInv idleTok viewH slotH
  iintro ⟨⟨%n, %r0, %w, %Rm, Hslot, Htk, Hrm, Hview, Hep, %hp, Hc⟩, ⟨Hslot', Hview'⟩, Hbt⟩
  obtain ⟨hRm, hn, hn0, hn1, hnv⟩ := hp
  ihave %hsl := ghostVar_agree _ _ _ _ _ $$ Hslot Hslot'
  ihave %hvw := ghostVar_agree _ _ _ _ _ $$ Hview Hview'
  simp only [Prod.mk.injEq] at hsl
  obtain ⟨h1, h2⟩ := hsl
  subst h1; subst h2; subst hvw
  ihave ⟨%hn0', Htk⟩ := tkA_ticket ac.γ i n $$ [Htk Hbt]
  · iframe Htk Hbt
  subst hn0'
  ihave ⟨Htk, Hbt⟩ := (monoNat_split_half (GF := GF) (ac.γ.tk i) 0).1 $$ Htk
  have hv : vi = bootV ac.γg.g := hnv rfl
  icases Hc with (%hw | ⟨%hw, -⟩)
  · obtain ⟨-, hr⟩ := hw
    subst hr
    have hfresh : Rm.lookup 1 = none := by
      cases h : Rm.lookup 1 with
      | none => rfl
      | some y => have := hRm _ _ h; omega
    imod ghost_map_insert_persist 1 ((bootEv i vi, vi, [Tok.ready (nameOf i)], cpNone) : RegV) hfresh $$ Hrm
      with ⟨Hrm, #Hreg⟩
    imod ghostVar_update_halves ((1 : Nat), true) _ _ _ $$ Hslot Hslot' with ⟨Hslot, Hslot'⟩
    imodintro
    isplitr
    · ipureintro; exact ⟨rfl, hv⟩
    isplitr [Hslot']
    rotate_left
    · unfold regF; iframe Hslot' Hreg
    iexists 0, 1, true, Rm.insert 1 ((bootEv i vi, vi, [Tok.ready (nameOf i)], cpNone) : RegV)
    iframe Hslot Hrm Hview Hep
    isplitl [Htk]
    · unfold tkA; ileft; iframe Htk; ipureintro; rfl
    isplitr
    · ipureintro
      refine ⟨?_, hn, hn0, hn1, hnv⟩
      intro s y h
      by_cases he : 1 = s
      · omega
      · rw [GMap.lookup_insert_ne _ _ he] at h
        have := hRm _ _ h; omega
    iright
    isplitr; · ipureintro; rfl
    ileft
    isplitr; · ipureintro; rfl
    iright
    unfold bootDep regF viewH
    iframe Hreg Hview' Hbt
    ipureintro
    subst hv
    simp [bootV]
  · simp at hw

theorem register_stepBoot (ac : AntCtx GF) (X : AntSt) (k : Nat) (i : SID) (r : Nat) (v : NodeV)
    (hik : ac.ids[k]? = some i) :
    antAt (GF := GF) ac X ∗ (idleTok ac i r v ∗ monoNatAuthOwn (ac.γ.tk i) (1 : Qp).half 0) ⊢
    |==> ((∃ X', antAt ac X') ∗ (⌜r = 0 ∧ v = bootV ac.γg.g⌝ ∗ slotH ac.γ i 1 true ∗
      regF ac.γ i 1 (bootEv i v, v, [Tok.ready (nameOf i)], cpNone))) := by
  iintro ⟨HX, Hidle, Hbt⟩
  ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, Hlk, Hnodes⟩ := antAt_open ac X $$ HX
  ihave ⟨Hk, Hrest⟩ := BigSepL.bigSepL_lookup_acc_impl (Φ := nodeAt (GF := GF) ac X) hik $$ Hnodes
  ihave ⟨%x, %hx, Hk⟩ := nodeAt_open ac X k i $$ Hk
  imod node_registerBoot ac i x (X.V i) X.σ r v $$ [Hk Hidle Hbt] with ⟨%hrv, Hk, Hslot, #Hreg⟩
  · iframe Hk Hidle Hbt
  ihave Hk := nodeAt_mk ac X k i x (X.V i) X.σ hx rfl rfl $$ Hk
  ihave Hl := Hrest $$ %(nodeAt (GF := GF) ac X) [] Hk
  · iintro !> %k' %y %_ %_ H
    iexact H
  imodintro
  iframe Hslot Hreg
  isplitl [Hcoll Htok Hcp Hall Hlk Hl]
  · iexists X
    iapply antAt_intro ac X hp
    iframe Hcoll Htok Hcp Hall Hlk Hl
  · ipureintro; exact hrv

/-- (helper bt) **Registering the boot**, on the invariant: the report `1` of node `k + 1` (generation `1`). -/
theorem ant_registerBoot (ac : AntCtx GF) (E : CoPset) (hE : ↑antN ⊆ E) (k : Nat) (i : SID) (r : Nat)
    (v : NodeV) (hik : ac.ids[k]? = some i) :
    antInv (GF := GF) ac ∗ idleTok ac i r v ∗ monoNatAuthOwn (ac.γ.tk i) (1 : Qp).half 0 ⊢
    |={E}=> (⌜r = 0 ∧ v = bootV ac.γg.g⌝ ∗
      waitTokC ac i 1 (bootEv i v) v [Tok.ready (nameOf i)] cpNone ∗
      antSent ac (k + 1) (W64 1) (W64 1) (bootEv i v)) := by
  iintro ⟨#Hinv, Hidle, Hbt⟩
  imod antInv_acc ac E hE _ _ (fun X => register_stepBoot ac X k i r v hik) $$ [Hinv Hidle Hbt]
    with ⟨%hrv, Hslot, #Hreg⟩
  · iframe Hinv Hidle Hbt
  imodintro
  isplitr
  · ipureintro; exact hrv
  unfold waitTokC antSent
  iframe Hslot Hreg
  isplitr
  · ipureintro; decide
  iexists i
  isplitr
  · ipureintro; exact ⟨by simpa using hik, by omega, rfl⟩
  iexists ((bootEv i v, v, [Tok.ready (nameOf i)], cpNone) : RegV)
  rw [show uint.nat (W64 1) = 1 from rfl]
  iframe Hreg
  ipureintro; rfl

/-- **Registering a report with its tickets** (`c`: the ticket deposited, kept or spent, and the one to
mint). -/
theorem ant_registerC (ac : AntCtx GF) (E : CoPset) (hE : ↑antN ⊆ E) (k : Nat) (i : SID) (r : Nat)
    (v : NodeV) (ev : Event) (v' : NodeV) (toks nt : List Tok) (A : PState → Prop) (c : CpIO)
    (hik : ac.ids[k]? = some i) (hr : r + 1 < 2 ^ 64) (hacc : AccOkC ac.cfg i v ev v' toks nt A c.1)
    (hst : AStable i v A) (hboot : ev.e ≠ go!"boot") (hvd : v'.dur = v.dur) (hcp : CpOk ev c)
    (hnode : ev.node = nameOf i)
    (hA : ∀ (S : State) (σ : PState) (V : SID → NodeV), Sim ac.cfg S σ V → PInv σ → σ.srvs = ac.ids →
      V i = v → A σ) :
    antInv (GF := GF) ac ∗ idleTok ac i r v ∗ tokSet ac.γ toks ∗ cpTkO ac.γ c.1 ∗ tokF ac.γ (.ready (nameOf i)) ⊢
    |={E}=> (waitTokC ac i (r + 1) ev v' nt c ∗ antSent ac (k + 1) (W64 1) (W64 (r + 1)) ev) := by
  iintro ⟨#Hinv, Hidle, #Hts, Hcin, #Hrdy⟩
  imod antInv_acc ac E hE _ _
    (fun X => register_step ac X k i r v ev v' toks nt A c hik hacc hst hboot hvd hcp hnode hA) $$ [Hinv Hidle Hcin]
    with ⟨Hslot, #Hreg⟩
  · iframe Hinv Hidle Hts Hcin Hrdy
  imodintro
  have hw : uint.nat (W64 (r + 1)) = r + 1 := by word
  unfold waitTokC antSent
  iframe Hslot Hreg
  isplitr
  · ipureintro; exact hr
  iexists i
  isplitr
  · ipureintro; exact ⟨by simpa using hik, by omega, rfl⟩
  iexists (ev, v', nt, c)
  rw [hw]
  iframe Hreg
  ipureintro; rfl

/-- **Registering a report** with no ticket (`CpOk ev cpNone`: no append request's send or reply). -/
theorem ant_register (ac : AntCtx GF) (E : CoPset) (hE : ↑antN ⊆ E) (k : Nat) (i : SID) (r : Nat)
    (v : NodeV) (ev : Event) (v' : NodeV) (toks nt : List Tok) (A : PState → Prop)
    (hik : ac.ids[k]? = some i) (hr : r + 1 < 2 ^ 64) (hacc : AccOk ac.cfg i v ev v' toks nt A)
    (hst : AStable i v A) (hboot : ev.e ≠ go!"boot") (hvd : v'.dur = v.dur) (hcp : CpOk ev cpNone)
    (hnode : ev.node = nameOf i)
    (hA : ∀ (S : State) (σ : PState) (V : SID → NodeV), Sim ac.cfg S σ V → PInv σ → σ.srvs = ac.ids →
      V i = v → A σ) :
    antInv (GF := GF) ac ∗ idleTok ac i r v ∗ tokSet ac.γ toks ∗ tokF ac.γ (.ready (nameOf i)) ⊢
    |={E}=> (waitTok ac i (r + 1) ev v' nt ∗ antSent ac (k + 1) (W64 1) (W64 (r + 1)) ev) := by
  iintro ⟨#Hinv, Hidle, #Hts, #Hrdy⟩
  unfold waitTok
  iapply ant_registerC ac E hE k i r v ev v' toks nt A cpNone hik hr (hacc.c _) hst hboot hvd hcp hnode hA
  iframe Hinv Hidle Hts Hrdy
  simp only [cpNone, cpTkO]
  itrivial

/-- **Claiming the answer** (the tracer, once `taken`): its view half back, at the report's view, and
the tokens minted, the tickets the answer carries (`cpOut`). -/
theorem node_claim (ac : AntCtx GF) (i : SID) (x : w64 × w64) (vi : NodeV) (σ : PState) (r : Nat)
    (ev : Event) (v' : NodeV) (nt : List Tok) (c : CpIO) :
    nodeInv (GF := GF) ac i x vi σ ∗ slotH ac.γ i r true ∗ regF ac.γ i r (ev, v', nt, c) ∗
      monoNatLbOwn (ac.γ.tk i) r ⊢
    |==> (nodeInv ac i x vi σ ∗ idleTok ac i r v' ∗ tokSet ac.γ nt ∗ cpOut ac.γ c) := by
  unfold nodeInv ansDep idleTok viewH slotH regF
  iintro ⟨⟨%n, %r0, %w, %Rm, Hslot, Htk, Hrm, Hview, Hep, %hp, Hc⟩, Hslot', #Hreg, #Hlb⟩
  obtain ⟨hRm, hn, hn0, hn1, hnv⟩ := hp
  ihave %hsl := ghostVar_agree _ _ _ _ _ $$ Hslot Hslot'
  ihave ⟨%hle, Htk⟩ := tkA_valid ac.γ i n r $$ [Htk Hlb]
  · iframe Htk Hlb
  simp only [Prod.mk.injEq] at hsl
  obtain ⟨h1, h2⟩ := hsl
  subst h1; subst h2
  icases Hc with (%hw | ⟨%hw, (⟨%hr, -⟩ | ⟨%hr, Ha⟩)⟩)
  · simp at hw
  · iexfalso; ipureintro; omega
  · icases Ha with ⟨%ev2, %nt2, %c2, #Hreg2, Hvw, #Hnt, Hout⟩
    ihave %hx := ghostMapElem_agree _ _ _ _ _ _ $$ Hreg Hreg2
    simp only [Prod.mk.injEq] at hx
    obtain ⟨-, hv, hntq, hcq⟩ := hx
    subst hv; subst hntq; subst hcq
    imod ghostVar_update_halves (r0, false) _ _ _ $$ Hslot Hslot' with ⟨Hslot, Hslot'⟩
    imodintro
    isplitr [Hslot' Hvw Hout]
    rotate_left
    · iframe Hslot' Hvw Hnt Hout
    iexists n, r0, false, Rm
    iframe Hslot Htk Hrm Hview Hep
    isplitr
    · ipureintro; exact ⟨hRm, hn, hn0, hn1, hnv⟩
    ileft
    ipureintro; exact ⟨rfl, hr⟩

theorem claim_step (ac : AntCtx GF) (X : AntSt) (k : Nat) (i : SID) (r : Nat)
    (ev : Event) (v' : NodeV) (nt : List Tok) (c : CpIO) (hik : ac.ids[k]? = some i) :
    antAt (GF := GF) ac X ∗ (slotH ac.γ i r true ∗ regF ac.γ i r (ev, v', nt, c) ∗ monoNatLbOwn (ac.γ.tk i) r) ⊢
    |==> ((∃ X', antAt ac X') ∗ (idleTok ac i r v' ∗ tokSet ac.γ nt ∗ cpOut ac.γ c)) := by
  iintro ⟨HX, Hslot, #Hreg, #Hlb⟩
  ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, Hlk, Hnodes⟩ := antAt_open ac X $$ HX
  ihave ⟨Hk, Hrest⟩ := BigSepL.bigSepL_lookup_acc_impl (Φ := nodeAt (GF := GF) ac X) hik $$ Hnodes
  ihave ⟨%x, %hx, Hk⟩ := nodeAt_open ac X k i $$ Hk
  imod node_claim ac i x (X.V i) X.σ r ev v' nt c $$ [Hk Hslot Hreg Hlb] with ⟨Hk, Hidle, #Hnt, Hout⟩
  · iframe Hk Hslot Hreg Hlb
  ihave Hk := nodeAt_mk ac X k i x (X.V i) X.σ hx rfl rfl $$ Hk
  ihave Hl := Hrest $$ %(nodeAt (GF := GF) ac X) [] Hk
  · iintro !> %k' %y %_ %_ H
    iexact H
  imodintro
  iframe Hidle Hnt Hout
  iexists X
  iapply antAt_intro ac X hp
  iframe Hcoll Htok Hcp Hall Hlk Hl

/-- **Claiming the answer with its tickets** (`cpOut ac.γ c`: the deposited ticket if kept, the one
minted for a send). -/
theorem ant_claimC (ac : AntCtx GF) (E : CoPset) (hE : ↑antN ⊆ E) (k : Nat) (i : SID) (r : Nat)
    (ev : Event) (v' : NodeV) (nt : List Tok) (c : CpIO) (hik : ac.ids[k]? = some i) :
    antInv (GF := GF) ac ∗ waitTokC ac i r ev v' nt c ∗ antTaken ac (k + 1) (W64 1) (W64 r) ⊢
    |={E}=> (idleTok ac i r v' ∗ tokSet ac.γ nt ∗ cpOut ac.γ c) := by
  unfold waitTokC antTaken
  iintro ⟨#Hinv, ⟨Hslot, #Hreg, %hr⟩, ⟨%i', %hi', #Hlb⟩⟩
  obtain ⟨hik', -⟩ := hi'
  simp only [Nat.add_sub_cancel] at hik'
  rw [hik] at hik'
  cases hik'
  have hw : uint.nat (W64 r) = r := by word
  rw [hw]
  iapply antInv_acc ac E hE _ _ (fun X => claim_step ac X k i r ev v' nt c hik) $$ [Hinv Hslot Hreg Hlb]
  iframe Hinv Hslot Hreg Hlb

theorem ant_claim (ac : AntCtx GF) (E : CoPset) (hE : ↑antN ⊆ E) (k : Nat) (i : SID) (r : Nat)
    (ev : Event) (v' : NodeV) (nt : List Tok) (hik : ac.ids[k]? = some i) :
    antInv (GF := GF) ac ∗ waitTok ac i r ev v' nt ∗ antTaken ac (k + 1) (W64 1) (W64 r) ⊢
    |={E}=> (idleTok ac i r v' ∗ tokSet ac.γ nt) := by
  iintro ⟨#Hinv, Hw, Ht⟩
  unfold waitTok
  imod ant_claimC ac E hE k i r ev v' nt cpNone hik $$ [Hinv Hw Ht] with ⟨Hi, Hn, -⟩
  · iframe Hinv Hw Ht
  imodintro
  iframe Hi Hn

/-- The view after the announced write `w` is made (`madeV`'s). -/
def madeOf (v : NodeV) : NodeV := { v with dur := v.cur, ann := none }

/-! ## The σ link (`notes/hraft-antithesis-h2-refinement.md` §4, "The σ link")

The invariant's copy `σ` is moved by two laws of the per-server link `ac.lk` (the raft side's: a client
fraction of each server's protocol image, `img`, which raft's steps of that server update through a
hook; not built yet), each over `gprot`'s invariant and the copy's lower bound `psLb` (built,
`gprot.psLb_now`). -/

/-- **The link's sync law**: from the copy `σ` (its lower bound and link) and any lower bound `σ1` the
caller holds, a current state `σ'` of `gprot` (its `GInv`) later than both, keeping every server (its log,
vote term and own leader logs; its term within its stores', `D`). -/
def LinkSync (ac : AntCtx GF) : Prop :=
  ∀ (E : CoPset) (σ σ1 : PState) (D : SID → Dur), ac.linkMask ⊆ E →
    github_com.hashicorp.raft.gprot.Inv ac.γg ∗ github_com.hashicorp.raft.gprot.psLb ac.γg σ ∗
      github_com.hashicorp.raft.gprot.psLb ac.γg σ1 ∗ ac.lk σ D ⊢ |={E}=>
      ∃ σ', ⌜github_com.hashicorp.raft.gprot.GInv ac.γg σ' ∧ GrowsH σ σ' ∧ GrowsH σ1 σ' ∧
          ∀ j ∈ σ.srvs, NodeKeeps j (D j) σ σ'⌝ ∗
        github_com.hashicorp.raft.gprot.psLb ac.γg σ' ∗ ac.lk σ' D

/-- **The link's made law**: at node `i`'s commit of its write `w` (the wrapper's evidence `fired i w`),
a current state `σ'` later than the copy, raft's step for `w` made (`MadeOk`), every other server kept;
the link follows `i`'s stores to the write's contents. -/
def LinkMade (ac : AntCtx GF) : Prop :=
  ∀ (E : CoPset) (σ : PState) (D : SID → Dur) (i : SID) (w : Write), ac.linkMask ⊆ E → i ∈ σ.srvs →
    github_com.hashicorp.raft.gprot.Inv ac.γg ∗ github_com.hashicorp.raft.gprot.psLb ac.γg σ ∗
      ac.lk σ D ∗ ac.fired i w ⊢ |={E}=>
      ∃ σ', ⌜github_com.hashicorp.raft.gprot.GInv ac.γg σ' ∧ GrowsH σ σ' ∧ MadeOk σ σ' i w (D i) ∧
          ∀ j ∈ σ.srvs, j ≠ i → NodeKeeps j (D j) σ σ'⌝ ∗
        github_com.hashicorp.raft.gprot.psLb ac.γg σ' ∗ ac.lk σ' (upd D i (w.apply (D i)))

theorem durs_made (V : SID → NodeV) (i : SID) (v : NodeV) (w : Write) (hv : V i = v)
    (hann : v.ann = some w) :
    durs (upd V i (madeOf v)) = upd (durs V) i (w.apply ((durs V) i)) := by
  funext j
  unfold durs
  by_cases e : j = i
  · subst e
    rw [upd_same, upd_same, hv]
    unfold madeOf NodeV.cur Dur.after
    rw [hann]
  · rw [upd_ne V i j _ e, upd_ne _ i j _ e]

/-- **A sync**, on the invariant's state: the copy moves to a current state `σ'` of raft, later than the
caller's lower bound `σ1` (`sim_sync.law`); every node kept. -/
theorem sync_step (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac) (X : AntSt) (σ1 : PState)
    (E : CoPset) (hE : ac.linkMask ⊆ E) :
    antAt (GF := GF) ac X ∗ (github_com.hashicorp.raft.gprot.Inv ac.γg ∗
      github_com.hashicorp.raft.gprot.psLb ac.γg σ1) ⊢
      |={E}=> ∃ σ', ⌜GrowsH X.σ σ' ∧ GrowsH σ1 σ' ∧ ∀ j ∈ X.σ.srvs, NodeKeeps j (X.V j).dur X.σ σ'⌝ ∗
        antAt ac ⟨X.nodes, X.S, σ', X.V, X.Tm, X.Cm⟩ := by
  iintro ⟨HX, #Hg, #H1⟩
  ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, Hlk, Hnodes⟩ := antAt_open ac X $$ HX
  obtain ⟨hsim, hP, hsrvs, hnd, hlen, htm, hcm, hR⟩ := hp
  unfold antLk
  icases Hlk with ⟨#Hlb, Hl⟩
  imod hL E X.σ σ1 (durs X.V) hE $$ [Hg Hlb H1 Hl] with ⟨%σ', %hσ', #Hlb', Hl'⟩
  · iframe Hg Hlb H1 Hl
  obtain ⟨hgi, hg, hg1, hkp⟩ := hσ'
  have hsim' := hs ac.cfg X.S X.σ σ' X.V hsim hgi.1 hg hkp
  ihave Hn : [∗list] k ↦ i ∈ ac.ids, nodeAt ac ⟨X.nodes, X.S, σ', X.V, X.Tm, X.Cm⟩ k i $$ [Hnodes]
  · iapply BigSepL.bigSepL_mono ?_ $$ Hnodes
    intro k y hy
    iintro H
    unfold nodeAt
    icases H with ⟨%x, %hx, H⟩
    iexists x
    isplitr
    · ipureintro; exact hx
    · iapply nodeInv_move ac y x (X.V y) X.σ σ' hg
        (hkp y (by rw [hsrvs]; exact List.mem_of_getElem? hy)) $$ H
  imodintro
  iexists σ'
  isplitr
  · ipureintro; exact ⟨hg, hg1, hkp⟩
  iapply antAt_intro ac ⟨X.nodes, X.S, σ', X.V, X.Tm, X.Cm⟩
    ⟨hsim', hgi.1, by rw [hg.1, hsrvs], hnd, hlen, htm, hcm, runInv_of_ginv ac hgi, fun k i x hk hx hr => hR.2 k i x hk hx hr⟩
  unfold antLk
  iframe Hcoll Htok Hcp Hall Hlb' Hl' Hn

/-- **The invariant's `σ` follows the protocol** (`sim_sync.law`, the link's `LinkSync`): the collector's
`Report` (or a tracer) refreshes the copy before applying a law. -/
theorem ant_sync (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac) (E : CoPset) (hE : ↑antN ⊆ E)
    (hE' : ac.linkMask ⊆ E \ ↑antN) (σ1 : PState) :
    antInv (GF := GF) ac ∗ (github_com.hashicorp.raft.gprot.Inv ac.γg ∗
      github_com.hashicorp.raft.gprot.psLb ac.γg σ1) ⊢ |={E}=> True := by
  apply antInv_accF ac E hE _ _
  intro X
  iintro H
  imod sync_step ac hs hL X σ1 (E \ ↑antN) hE' $$ H with ⟨%σ', -, HX⟩
  imodintro
  isplitl [HX]
  · iexists _; iexact HX
  · itrivial

/-- **Registering a report on a synced state**: the tracer holds a lower bound `σ1` of raft's state
with the report's premise `A σ1` (read from raft's persistent facts: `gprot.psLb_get` after them, or
`psLb_now`), `A` stable from lower bounds (`AStableT`); the invariant syncs its copy past `σ1`, where
`A` then holds, and takes the deposit. (Replaces `ant_register`'s premise `hA`, over every state.) -/
theorem ant_register_syncC (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac) (E : CoPset)
    (hE : ↑antN ⊆ E) (hE' : ac.linkMask ⊆ E \ ↑antN) (k : Nat) (i : SID) (r : Nat)
    (v : NodeV) (ev : Event) (v' : NodeV) (toks nt : List Tok) (A : PState → Prop) (c : CpIO) (σ1 : PState)
    (hik : ac.ids[k]? = some i) (hr : r + 1 < 2 ^ 64) (hacc : AccOkC ac.cfg i v ev v' toks nt A c.1)
    (hst : AStableT i v A) (hboot : ev.e ≠ go!"boot") (hvd : v'.dur = v.dur) (hcp : CpOk ev c)
    (hnode : ev.node = nameOf i) (hA1 : A σ1) :
    antInv (GF := GF) ac ∗ idleTok ac i r v ∗ tokSet ac.γ toks ∗ cpTkO ac.γ c.1 ∗
      (github_com.hashicorp.raft.gprot.Inv ac.γg ∗ github_com.hashicorp.raft.gprot.psLb ac.γg σ1) ∗
      tokF ac.γ (.ready (nameOf i)) ⊢
    |={E}=> (waitTokC ac i (r + 1) ev v' nt c ∗ antSent ac (k + 1) (W64 1) (W64 (r + 1)) ev) := by
  iintro ⟨#Hinv, Hidle, #Hts, Hcin, Hgs, #Hrdy⟩
  imod antInv_accF ac E hE
    (iprop(idleTok ac i r v ∗ tokSet ac.γ toks ∗ cpTkO ac.γ c.1 ∗ (github_com.hashicorp.raft.gprot.Inv ac.γg ∗
      github_com.hashicorp.raft.gprot.psLb ac.γg σ1) ∗ tokF ac.γ (.ready (nameOf i))))
    (iprop(slotH ac.γ i (r + 1) true ∗ regF ac.γ i (r + 1) (ev, v', nt, c)))
    (fun X => by
      iintro ⟨HX, Hidle, #Hts, Hcin, Hgs, #Hrdy⟩
      imod sync_step ac hs hL X σ1 (E \ ↑antN) hE' $$ [HX Hgs] with ⟨%σ', %hσ', HX⟩
      · iframe HX Hgs
      obtain ⟨hg, hg1, hkp⟩ := hσ'
      ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, Hlk, Hnodes⟩ := antAt_open ac ⟨X.nodes, X.S, σ', X.V, X.Tm, X.Cm⟩ $$ HX
      obtain ⟨hsim, hP, hsrvs, hnd, hlen, htm, hcm, hR⟩ := hp
      ihave ⟨Hk, Hrest⟩ := BigSepL.bigSepL_lookup_acc_impl
        (Φ := nodeAt (GF := GF) ac ⟨X.nodes, X.S, σ', X.V, X.Tm, X.Cm⟩) hik $$ Hnodes
      ihave ⟨%x, %hx, Hk⟩ := nodeAt_open ac ⟨X.nodes, X.S, σ', X.V, X.Tm, X.Cm⟩ k i $$ Hk
      have hi : i ∈ X.σ.srvs := by rw [← hg.1, hsrvs]; exact List.mem_of_getElem? hik
      imod node_register ac i x (X.V i) σ' r v ev v' toks nt A c hacc hst.aStable
        (fun h => by
          obtain ⟨_, _, ht, hvt, _⟩ := hkp i hi
          subst h
          exact hst σ1 σ' hA1 hg1 ht hvt) hboot hvd hcp hnode $$ [Hk Hidle Hts Hcin] with ⟨Hk, Hslot, #Hreg⟩
      · iframe Hk Hidle Hts Hcin Hrdy
      ihave Hk := nodeAt_mk ac ⟨X.nodes, X.S, σ', X.V, X.Tm, X.Cm⟩ k i x (X.V i) σ' hx rfl rfl $$ Hk
      ihave Hl := Hrest $$ %(nodeAt (GF := GF) ac ⟨X.nodes, X.S, σ', X.V, X.Tm, X.Cm⟩) [] Hk
      · iintro !> %k' %y %_ %_ H
        iexact H
      imodintro
      iframe Hslot Hreg
      iexists ⟨X.nodes, X.S, σ', X.V, X.Tm, X.Cm⟩
      iapply antAt_intro ac ⟨X.nodes, X.S, σ', X.V, X.Tm, X.Cm⟩ ⟨hsim, hP, hsrvs, hnd, hlen, htm, hcm, hR⟩
      iframe Hcoll Htok Hcp Hall Hlk Hl) $$ [Hinv Hidle Hcin Hgs] with ⟨Hslot, #Hreg⟩
  · iframe Hinv Hidle Hts Hcin Hgs Hrdy
  imodintro
  have hw : uint.nat (W64 (r + 1)) = r + 1 := by word
  unfold waitTokC antSent
  iframe Hslot Hreg
  isplitr
  · ipureintro; exact hr
  iexists i
  isplitr
  · ipureintro; exact ⟨by simpa using hik, by omega, rfl⟩
  iexists (ev, v', nt, c)
  rw [hw]
  iframe Hreg
  ipureintro; rfl

/-- **Registering a report on a synced state**, with no ticket (`CpOk ev cpNone`). -/
theorem ant_register_sync (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac) (E : CoPset)
    (hE : ↑antN ⊆ E) (hE' : ac.linkMask ⊆ E \ ↑antN) (k : Nat) (i : SID) (r : Nat)
    (v : NodeV) (ev : Event) (v' : NodeV) (toks nt : List Tok) (A : PState → Prop) (σ1 : PState)
    (hik : ac.ids[k]? = some i) (hr : r + 1 < 2 ^ 64) (hacc : AccOk ac.cfg i v ev v' toks nt A)
    (hst : AStableT i v A) (hboot : ev.e ≠ go!"boot") (hvd : v'.dur = v.dur) (hcp : CpOk ev cpNone)
    (hnode : ev.node = nameOf i) (hA1 : A σ1) :
    antInv (GF := GF) ac ∗ idleTok ac i r v ∗ tokSet ac.γ toks ∗
      (github_com.hashicorp.raft.gprot.Inv ac.γg ∗ github_com.hashicorp.raft.gprot.psLb ac.γg σ1) ∗
      tokF ac.γ (.ready (nameOf i)) ⊢
    |={E}=> (waitTok ac i (r + 1) ev v' nt ∗ antSent ac (k + 1) (W64 1) (W64 (r + 1)) ev) := by
  iintro ⟨#Hinv, Hidle, #Hts, Hgs, #Hrdy⟩
  unfold waitTok
  iapply ant_register_syncC ac hs hL E hE hE' k i r v ev v' toks nt A cpNone σ1 hik hr (hacc.c _) hst hboot
    hvd hcp hnode hA1
  iframe Hinv Hidle Hts Hgs Hrdy
  simp only [cpNone, cpTkO]
  itrivial

end defs

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.collector.Assumptions]

theorem antProto_accept (ac : AntCtx GF) (hL : tok_stable.law) (hC : cp_step.law) (hB : sim_boot.law)
    (hRs : ready_step.law) :
    (antProto (GF := GF) ac).AcceptLaw := by
  intro nodes c k g s ev x hdone hx hseq _hb
  show antSent ac (k + 1) g s ev ∗ antG ac nodes c ⊢ |={⊤}=> ∃ c', ⌜c.next ev = .ok c' ∧ c'.done = false⌝ ∗
    antG ac (nodes.set k (g, s)) c' ∗ antTaken ac (k + 1) g s
  unfold antSent antG antTaken
  iintro ⟨⟨%i, %hi, %x0, #Hreg, %hx0⟩, Hc, %hverd, #Hinv⟩
  obtain ⟨hik, -, hg⟩ := hi
  simp only [Nat.add_sub_cancel] at hik
  subst hg
  imod antInv_acc ac ⊤ CoPset.subseteq_top _ _
    (fun X => take_step ac hL hC hB hRs X nodes c k i s ev x x0 hik hdone hverd hx hseq hx0) $$ [Hinv Hreg Hc]
    with ⟨%c', %hc', Hc, #Hlb⟩
  · iframe Hinv Hreg Hc
  imodintro
  iexists c'
  iframe Hc Hinv
  isplitr
  · ipureintro; exact ⟨hc'.1, hc'.2.1⟩
  isplitr
  · ipureintro; exact hc'.2.2
  iexists i
  iframe Hlb
  ipureintro
  exact ⟨by simpa using hik, rfl⟩

theorem antProto_dup (ac : AntCtx GF) : (antProto (GF := GF) ac).DupLaw := by
  intro nodes c k g s ev x hx hg hs
  show antSent ac (k + 1) g s ev ∗ antG ac nodes c ⊢ |={⊤}=> antG ac nodes c ∗ antTaken ac (k + 1) g s
  unfold antSent antG antTaken
  iintro ⟨⟨%i, %hi, %x0, #Hreg, %hx0⟩, Hc, %hverd, #Hinv⟩
  obtain ⟨hik, -, hg1⟩ := hi
  simp only [Nat.add_sub_cancel] at hik
  imod antInv_acc ac ⊤ CoPset.subseteq_top _ _
    (fun X => read_step ac X nodes c k i x hik hx) $$ [Hinv Hc]
    with ⟨Hc, #Hlb, %_⟩
  · iframe Hinv Hc
  imodintro
  iframe Hc Hinv
  isplitr
  · ipureintro; exact hverd
  iexists i
  isplitr
  · ipureintro; exact ⟨by simpa using hik, hg1⟩
  iapply monoNatLbOwn_le (uint.nat s) hs $$ Hlb

theorem antProto_stale (ac : AntCtx GF) : (antProto (GF := GF) ac).StaleLaw := by
  intro nodes c k g x hx hg
  show antG ac nodes c ⊢ |={⊤}=> antG ac nodes c ∗ antStale ac (k + 1) g
  unfold antG antStale
  iintro ⟨Hc, %hverd, #Hinv⟩
  imod antInv_acc ac ⊤ CoPset.subseteq_top _ _
    (fun X => stale_step ac X nodes c k g x hx hg) $$ [Hinv Hc] with ⟨Hc, %hg0⟩
  · iframe Hinv Hc
  imodintro
  iframe Hc Hinv
  ipureintro; exact ⟨hverd, hg0⟩

/-- **The protocol's laws** (what `Collector.Report`'s spec takes), from the tokens' stability and the
copy count's step law. -/
theorem antProto_laws (ac : AntCtx GF) (hL : tok_stable.law) (hC : cp_step.law) (hB : sim_boot.law)
    (hRs : ready_step.law) : (antProto (GF := GF) ac).Laws :=
  ⟨antProto_accept ac hL hC hB hRs, antProto_dup ac, antProto_stale ac⟩

theorem antProto_laws_of (ac : AntCtx GF) (hL : SimLaws) : (antProto (GF := GF) ac).Laws :=
  antProto_laws ac hL.1 hL.cpStep hL.boot hL.readyStep

end laws

end HraftAnt
end EtcdGrove
end Perennial
