/-
Lean-first (no Rocq counterpart).

# etcdapi: rounds and the witness (2026-12-05, W2 of `notes/bbolt-etcdapi-proof.md`, §C)

**What a round starts from** (`roundInv ρ r`, the checker's, between rounds; `ρ` rounds done):
- `r.start` holds the state `stEnd es_a` the last audit read, with the log prefix `es_a` up to that
  read durable (`evDur es_a`); its commits, `nCommits es_a`, are the audit's index `a` of the note;
- `r.pending` holds the pending transactions `ps`: writable ones that commit, each asked to commit
  (`askedCommit`) or decided never to (`noCommit`), and with its `recTok` (the next round records it, at call `0`);
- the rounds' names `0 .. ρ` (round `0` an empty one, allocated with the ghost state), each closed: the
  whole map of its issued tokens, each **settled** (`tokSettled`): pending, or never asking to commit,
  or committed at an index at most `a` (durably);
- half of the clock's current value, `(ρ, c)` (the other in `clkInv`): the checker moves it to
  `(ρ+1, 0)` at the next round's start.

It starts at `ρ = 0`, `es_a = []` (the empty database), no pending transaction.

**The witness** (`RoundFacts`, `roundWitness.law`): the pure facts the round's proof collects at
`CheckOperations`, from the records `abs` of the closed history (`histA abs`, porcupine's abstract
history), the log `evs` read once just before, the previous audit's prefix `es_a`, and two functions the
ghost state's agreements give (`callOf`, each token's call time; `decided`, each token's commit
decision); then the abstract history is linearizable from `stEnd es_a`. The witness log `L` is, in log
order, the commits after `es_a` and the read events of the known operations that do not commit, each at
`τ̂ τ` (`tauHat`: a time of an earlier round is `0`, before every call of this round), with each
known operation that has no event (a defragmentation) at its call; its fields are the note's §C.
`roundWitness.law` is the statement the proof stage proves (no proof here yet).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Proto

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProofMode
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory
open bbolt (Data BktData BoltEnt bktEnts)

/-! ## The witness (pure) -/

section pure
variable [GooseExts]

/-- The abstract history of the records `abs` (porcupine's `Theory.Op`). -/
def histA (abs : List Rec) : List (Op (TxnA × OutA)) :=
  abs.map fun r => ⟨(r.t, r.out), (r.call : Int), (r.ret : Int)⟩

/-- A time as a position in round `ρ`'s history: a time of an earlier round is `0`. -/
def tauHat (ρ : Nat) (τ : Clk) : Int := if τ.1 < ρ then 0 else (τ.2 : Int)

/-- **The pure facts of round `ρ` at `CheckOperations`** (see the file header). -/
structure RoundFacts (ρ : Nat) (abs : List Rec) (evs es_a : List Ev) (callOf : Tok → Clk)
    (decided : Tok → Option TxnA) : Prop where
  /-- the records' tokens are distinct (`recTok`) -/
  toks_nodup : (abs.map Rec.tok).Nodup
  /-- the log is well formed (`logInv`) -/
  wf : ∃ δ, LogWf evs δ
  /-- the last audit's prefix is a prefix of the log (`evDur es_a`) -/
  pre : es_a <+: evs
  /-- the last audit's events are of earlier rounds -/
  old : ∀ e ∈ es_a, (evClk e).1 < ρ
  /-- no event is of a later round -/
  now : ∀ e ∈ evs, (evClk e).1 ≤ ρ
  /-- each event's token was called no later (`evOk`) -/
  ev_call : ∀ e ∈ evs, clkLe (callOf (evTok e)) (evClk e)
  /-- a commit event's transaction is its token's decision (`askedCommit`) -/
  ev_dec : ∀ tok t τ, Ev.commit tok t τ ∈ evs → decided tok = some t
  /-- every commit after the last audit is of a recorded token (`roundInv`, the round's issued set) -/
  window : ∀ tok t τ, Ev.commit tok t τ ∈ evs.drop es_a.length → tok ∈ abs.map Rec.tok
  /-- a record was called in the round, or is an earlier round's pending transaction (`recOk`) -/
  rec_call : ∀ r ∈ abs, (r.call = 0 ∧ r.out.known = false) ∨ callOf r.tok = (ρ, r.call)
  /-- a record commits what it asked to, or never asks (`recOk`) -/
  rec_dec : ∀ r ∈ abs,
    (r.t.writable = true ∧ r.t.commit = true ∧ decided r.tok = some r.t) ∨ decided r.tok = none
  /-- a known record has its event, before its return, or is a read-only transaction with no
  operation, called before it returns (`recOut`) -/
  rec_known : ∀ r ∈ abs, r.out.known = true →
    (∃ es τ, es <+: evs ∧ knownEvP r.tok r.t r.out.results es τ ∧ clkLt τ (ρ, r.ret)) ∨
      (r.t.writable = false ∧ r.t.ops = [] ∧ r.out.results = [] ∧ r.call < r.ret)
  /-- an unknown record returns at `never` (`recOut`) -/
  rec_unknown : ∀ r ∈ abs, r.out.known = false → r.ret = neverN
  /-- every call is before `never` (the clock's receipts) -/
  rec_bound : ∀ r ∈ abs, r.call < neverN

/-- **The witness's statement**: a round's facts make its abstract history linearizable from the
state the last audit read. Proved at the proof stage (W2f), from `LinWitness.linearizable`
(`bboltM'_linearizable`). -/
def roundWitness.law : Prop :=
  ∀ (ρ : Nat) (abs : List Rec) (evs es_a : List Ev) (callOf : Tok → Clk) (decided : Tok → Option TxnA),
    RoundFacts ρ abs evs es_a callOf decided → Linearizable (bboltM' (stEnd es_a)) (histA abs)

end pure

/-! ## The round's invariant -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [eg : EtcdapiGS]

/-- Go's `etcdapi.round`. -/
abbrev ERound := github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.round

/-- `tok`'s commit is durable at an index at most `a` (persistent). -/
def commitDurLe (tok : Tok) (a : Nat) : IProp GF :=
  iprop(∃ (es : List Ev) (t : TxnA) (τ : Clk), evDur es ∗ ⌜Ev.commit tok t τ ∈ es ∧ nCommits es ≤ a⌝)

/-- **A token of a closed round is settled**: pending (`ps`), never asking to commit, or committed
durably at an index at most `a` (persistent). -/
def tokSettled (ps : List (Tok × TxnA)) (a : Nat) (tok : Tok) : IProp GF :=
  iprop(⌜tok ∈ ps.map Prod.fst⌝ ∨ noCommit tok ∨ commitDurLe tok a)

/-- **The pending transactions** `sl` holds `ps`: read-only `Txn`s, each a writable transaction that
commits, asked to (or whose token decided never to commit: `history.add`'s `recOk` admits such a record
of an unknown outcome, and a transaction that never commits is harmless as pending), with its `recTok`. -/
def pendRep (sl : GoSlice) (ps : List (Tok × TxnA)) : IProp GF :=
  iprop(∃ xs : List ETxn, sl ↦*□ xs ∗ [∗list] x;p ∈ xs;ps,
    txnOwn DFrac.discard x p.2 ∗ ⌜p.2.writable = true ∧ p.2.commit = true⌝ ∗
    (askedCommit p.1 p.2 ∨ noCommit p.1) ∗ recTok p.1)

/-- A closed round `γr`: the whole map of its issued tokens, each settled. -/
def roundClosed (ps : List (Tok × TxnA)) (a : Nat) (γr : RoundNames) : IProp GF :=
  iprop(∃ I : GMap Tok Unit, ghostMapAuth γr.iss 1 I ∗ [∗map] tok ↦ _u ∈ I, tokSettled ps a tok)

/-- **What round `ρ + 1` starts from** (see the file header). -/
def roundInv (ρ : Nat) (r : ERound) : IProp GF :=
  iprop(∃ (es_a : List Ev) (ps : List (Tok × TxnA)) (rounds : List RoundNames) (c : Nat),
    stateRep r.start' (stEnd es_a) ∗ evDur es_a ∗ ⌜∀ e ∈ es_a, (evClk e).1 ≤ ρ⌝ ∗
    pendRep r.pending' ps ∗
    monoListAuthOwn eg.rounds 1 rounds ∗ ⌜rounds.length = ρ + 1⌝ ∗
    ([∗list] γr ∈ rounds, roundClosed ps (nCommits es_a) γr) ∗
    ghostVar eg.cur (1 : Qp).half ((ρ, c) : Clk))

/-- **The checker's start**: round `0`'s names (an empty round, closed), half of the clock at
`(0, 0)`; with an empty log prefix and no pending transaction, `roundInv 0` of `Check`'s first round. -/
def chkStart : IProp GF :=
  iprop(∃ γ0 : RoundNames, monoListAuthOwn eg.rounds 1 [γ0] ∗ roundClosed [] 0 γ0 ∗
    ghostVar eg.cur (1 : Qp).half ((0, 0) : Clk))

instance commitDurLe_persistent tok a : Persistent (commitDurLe (GF := GF) tok a) := by
  unfold commitDurLe; infer_instance
instance tokSettled_persistent ps a tok : Persistent (tokSettled (GF := GF) ps a tok) := by
  unfold tokSettled; infer_instance

end defs

end bbolt_etcdapi
end EtcdGrove
end Perennial
