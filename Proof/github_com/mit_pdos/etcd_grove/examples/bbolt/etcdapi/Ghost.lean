/-
Lean-first (no Rocq counterpart).

# etcdapi: the global ghost state (2026-12-05, W2 of `notes/bbolt-etcdapi-proof.md`, §A)

The workload's ghost state, allocated once at the start (`EtcdapiGS`, the global names) and kept in
plain invariants, so that every generation of the server, the crash update and the checker open the
same ones. Definitions only; the laws (allocation, the clock's bump, an event's append, the
truncation at a crash, the round's close) are the proof stage's (W2a), listed in the note.

## The event log (`logInv`, §A.1)

- `Clk := Nat × Nat`, a logical time (round, reading), ordered lexicographically (`clkLe`, `clkLt`).
- `Ev`: a commit `commit tok t τ` (the transaction `t` committed, at the time `τ`) or a read
  `read tok τ` (a transaction of the token `tok` read the state then). An event's **index** is the
  number of commits up to it; `stOf es k` is the state after the first `k` commits of `es` (from `∅`,
  the first boot's empty database), `stEnd es` after all of them: a commit's state is not stored, it is
  `runTxnA`'s (a deviation from the note's `commit tok t D τ`: `D` would only repeat `stOf`).
- `logInv`: the log `evs` of the current generation `g` (a monotone list of generation `g`'s own
  name, `gs[g]`), the durable prefix `durPre evs δ` (a monotone list for good: `evDur`), the
  triple `(g, evs, δ)` (half; the server's `srvInv` the other, `SrvInv.lean`: W3a widened it from `g`
  alone, so that the server's phase names the log it is tied to), `LogWf evs δ`, each event's persistent
  facts (`evOk`: its time was a clock reading, its token was called no later, a commit's token asked
  to commit) and the token it spent (`evSpent`: `lpR` or `lpC`). A crash truncates `evs` to
  `durPre evs j'` with `j' ≥ δ` and moves to a fresh generation (§B): `durPre` is unchanged, so every
  `evDur` stays true, while the generation's lower bounds (`evLbG`) are of the old name.

## Tokens (§A.1)

One `Tok` per recorded operation, allocated between its call reading and its first request: fresh
ghost names. `tokCall tok τ` (persistent: its call time, a clock reading, and the round's issued
set holds it), `lpR tok`/`lpC tok` (exclusive: spent by its read and commit events), `askedCommit`/
`noCommit` (persistent, exclusive of each other: a decision `tok.a`, `tokUndecided` before it; the
decision to commit names the transaction, `askedCommit tok t`, so that a commit event's transaction is
the one its client records),
`recTok tok` (exclusive: the history records a token once).

## The clock (`clkInv`, §A.2)

Every reading of the clock, in order (a monotone list, strictly increasing), and its current value
(`ghostVar`, half; the other half in the current round's `histInv`). `clkLb τ`: `τ` was a reading.

## The round's history (§A.3)

`history`'s lock guards `histR` (half of `clock` and `ops`, the spare capacity, the time receipts that
bound both, half of the abstract records); `histInv ρ h γr` holds the other halves while the round is
open, with each record's facts (`opRec`, `recOk ρ`), the records' `recTok`, the round's issued tokens
(`γr.iss`, a map whose keys are persistent) and the tokens issued but not yet recorded (`γr.un`, each
with the fraction of the round's permission `γr.w` its client parked there); or the whole permission
once closed. A client holds `histOwn h ρ q` (a fraction `q` of the permission); the checker, with the
whole permission back (`wg.Wait`), closes `histInv`: no token is issued and unrecorded (a parked
fraction with the whole would exceed `1`), so the issued set is the recorded one, and it reads
`h.ops` without the lock.

The handle `histOwn h ρ q` is two rights (2026-12-06, #88 7454098821): `histView h ρ q` (the fraction `q`
of `γr.w`: to record transactions that never commit; a view's token is decided `noCommit` at its issue,
`tok_issue_view_avoid`) and `histCommit h ρ q` (the fraction `q` of the commit permission `γr.cw`: a token
that may commit is issued only with a share of it, `tok_issue_avoid`). After `wg.Wait` the checker, with
the whole of both, seals the round's commits (`histSeal`, `Round.hist_seal`): the commit permission goes
into the invariant, so the audit, which holds only `histView`, adds no record that may commit.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelDefs
public import Perennial.Ghost.MonoList
public import Perennial.Ghost.GhostMap
public import Perennial.Ghost.GhostVar
public import Perennial.Ghost.Token

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProofMode
open github_com.anishathalye.porcupine
open bbolt (Data BktData BoltEnt bktEnts)

/-! ## Countable instances of the model's types (for the ghost state) -/

instance ResA.countable : Pos.Countable ResA :=
  .ofInjective (fun r => Pos.Countable.encode (r.code, r.found, r.val, r.pairs, r.dump))
    (fun a b h => by
      have h := Pos.encode_inj h
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      subst h1 h2 h3 h4 h5; rfl)

instance OutA.countable : Pos.Countable OutA :=
  .ofInjective (fun o => Pos.Countable.encode (o.known, o.results))
    (fun a b h => by
      have h := Pos.encode_inj h
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1 h2; rfl)

section countable
variable [GooseExts]

instance EOp.countable : Pos.Countable EOp :=
  .ofInjective (fun o => Pos.Countable.encode (o.Kind', o.Bucket', o.Key', o.Val', o.End', o.Limit'))
    (fun a b h => by
      have h := Pos.encode_inj h
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      subst h1 h2 h3 h4 h5 h6; rfl)

instance TxnA.countable : Pos.Countable TxnA :=
  .ofInjective (fun t => Pos.Countable.encode (t.writable, t.ops, t.commit))
    (fun a b h => by
      have h := Pos.encode_inj h
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      subst h1 h2 h3; rfl)

end countable

/-! ## Time -/

/-- A logical time: the round, then the reading of the history's clock in it. -/
abbrev Clk := Nat × Nat

/-- The lexicographic order of times. -/
def clkLe (a b : Clk) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)
/-- The strict lexicographic order of times. -/
def clkLt (a b : Clk) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

instance : DecidableRel clkLe := fun a b => by unfold clkLe; infer_instance
instance : DecidableRel clkLt := fun a b => by unfold clkLt; infer_instance

theorem clkLt_trans {a b c : Clk} (h1 : clkLt a b) (h2 : clkLt b c) : clkLt a c := by
  unfold clkLt at *; omega

/-- A reading of a clock whose readings are increasing and end at `cur` is `cur` or before it. -/
theorem clk_le_last {L : List Clk} {cur τ : Clk} (hl : L.getLast? = some cur)
    (hp : L.Pairwise clkLt) (hτ : τ ∈ L) : τ = cur ∨ clkLt τ cur := by
  obtain ⟨L0, rfl⟩ : ∃ L0, L = L0 ++ [cur] := by
    rcases List.eq_nil_or_concat L with h | ⟨L0, b, h⟩
    · subst h; cases hl
    · subst h; rw [List.concat_eq_append, List.getLast?_concat] at hl; cases hl
      exact ⟨L0, List.concat_eq_append ..⟩
  rw [List.mem_append, List.mem_singleton] at hτ
  rcases hτ with hτ | hτ
  · right
    exact (List.pairwise_append.1 hp).2.2 τ hτ cur (List.mem_singleton_self _)
  · left; exact hτ

/-- `never` (`1<<63 - 1`), the return time of an operation whose outcome is unknown. -/
def neverN : Nat := 2 ^ 63 - 1

/-- Go's `never` is `neverN`. -/
theorem sint_never : sint.Z (W64 9223372036854775807) = ((neverN : Nat) : Int) := by
  unfold neverN; rfl

/-- A non-negative `int64` is its `Nat`. -/
theorem sint_eq_toNat (w : w64) (h : 0 ≤ sint.Z w) : sint.Z w = ((w.toNat : Nat) : Int) := by
  word

/-! ## Tokens and events -/

/-- A recorded operation's token: fresh ghost names, allocated between its call reading and its
first request. -/
structure Tok where
  /-- its call time (a one-element monotone list) -/
  c : GName
  /-- `lpR`: spent by its read event -/
  r : GName
  /-- `lpC`: spent by its commit event -/
  m : GName
  /-- the commit decision (`askedCommit`/`noCommit`: a monotone list, empty then one `Option TxnA`) -/
  a : GName
  /-- `recTok`: the history records it once -/
  h : GName
deriving DecidableEq

instance Tok.countable : Pos.Countable Tok :=
  .ofInjective (fun t => Pos.Countable.encode (t.c, t.r, t.m, t.a, t.h))
    (fun a b h => by
      have h := Pos.encode_inj h
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      subst h1 h2 h3 h4 h5; rfl)

section events
variable [GooseExts]

/-- An event of the log: a commit of the transaction `t` at `τ`, or a read at `τ`, each of the
operation of the token `tok`. -/
inductive Ev where
  | commit (tok : Tok) (t : TxnA) (τ : Clk)
  | read (tok : Tok) (τ : Clk)

/-- An event as a sum (for the countable instance). -/
def Ev.toSum : Ev → (Tok × TxnA × Clk) ⊕ (Tok × Clk)
  | .commit tok t τ => .inl (tok, t, τ)
  | .read tok τ => .inr (tok, τ)

instance Ev.countable : Pos.Countable Ev :=
  .ofInjective (fun e => Pos.Countable.encode e.toSum)
    (fun a b h => by
      have h := Pos.encode_inj h
      cases a <;> cases b <;> simp_all [Ev.toSum])

/-- An event's token. -/
def evTok : Ev → Tok
  | .commit tok _ _ => tok
  | .read tok _ => tok

/-- An event's time. -/
def evClk : Ev → Clk
  | .commit _ _ τ => τ
  | .read _ τ => τ

/-- The transactions of the commits of `es`, in order. -/
def commitsOf : List Ev → List TxnA
  | [] => []
  | .commit _ t _ :: es => t :: commitsOf es
  | .read _ _ :: es => commitsOf es

/-- The tokens of the reads of `es`, in order. -/
def readToks : List Ev → List Tok
  | [] => []
  | .commit _ _ _ :: es => readToks es
  | .read tok _ :: es => tok :: readToks es

/-- The tokens of the commits of `es`, in order. -/
def commitToks : List Ev → List Tok
  | [] => []
  | .commit tok _ _ :: es => tok :: commitToks es
  | .read _ _ :: es => commitToks es

/-- The number of commits of `es` (the index of an event appended to it). -/
def nCommits (es : List Ev) : Nat := (commitsOf es).length

/-- The state after the transactions `ts`, from the empty database. -/
def stAfter (ts : List TxnA) : Data := ts.foldl (fun D t => (runTxnA D t).1) ∅

/-- The state after the first `k` commits of `es`. -/
def stOf (es : List Ev) (k : Nat) : Data := stAfter ((commitsOf es).take k)

/-- The state after every commit of `es` (what an event appended to `es` reads). -/
def stEnd (es : List Ev) : Data := stAfter (commitsOf es)

/-- No value of `D` is empty (`Bucket.Get` reads an empty value back as nil: the server would answer
it as absent). -/
def valsNE (D : Data) : Prop :=
  ∀ (n : GoString) (b : BktData) (k v : GoString), D !! n = some b → b !! k = some v → v ≠ []

/-- **Every name and key of `D` within bbolt's limits** (R5 of the defrag spec): what copying `D` into a
fresh database needs (`defragdb`: `Tx.CreateBucketIfNotExists.spec`'s premise and its non-error case,
`Bucket.Put.spec`'s non-error case): every bucket name and key non-empty and at most `MaxKeySize` bytes,
every entry (key and value) at most `bboltEntryMax`. -/
def dataFits (D : Data) : Prop :=
  ∀ (n : GoString) (b : BktData), D !! n = some b →
    0 < n.length ∧ n.length ≤ bbolt.maxKeySize ∧
    ∀ (k v : GoString), b !! k = some v →
      0 < k.length ∧ k.length ≤ bbolt.maxKeySize ∧ k.length + v.length ≤ bbolt.bboltEntryMax

/-- **The transaction `t` keeps `dataFits`**: run on a state within bbolt's limits, it leaves one (a
transaction of `opOk` operations does, `txnKeepsFits_of_opOk`; what `askedCommit` records of `t`). -/
def txnKeepsFits (t : TxnA) : Prop := ∀ D, dataFits D → dataFits (runTxnA D t).1

/-- The longest prefix of `es` whose events have indices at most `δ`: every event before the
`δ+1`-th commit. -/
def durPre : List Ev → Nat → List Ev
  | [], _ => []
  | .read tok τ :: es, δ => .read tok τ :: durPre es δ
  | .commit tok t τ :: es, δ => if δ = 0 then [] else .commit tok t τ :: durPre es (δ - 1)

/-- **The log's pure invariant**, of the log `evs` with `δ` commits durable. -/
structure LogWf (evs : List Ev) (δ : Nat) : Prop where
  /-- at most every commit is durable -/
  dur_le : δ ≤ nCommits evs
  /-- a commit is of a writable transaction that commits -/
  commit_wc : ∀ tok t τ, Ev.commit tok t τ ∈ evs → t.writable = true ∧ t.commit = true
  /-- no state holds an empty value -/
  vals : ∀ k, k ≤ nCommits evs → valsNE (stOf evs k)
  /-- a token reads at most once -/
  reads_nodup : (readToks evs).Nodup
  /-- a token commits at most once -/
  commits_nodup : (commitToks evs).Nodup
  /-- the times do not decrease -/
  sorted : (evs.map evClk).Pairwise clkLe
  /-- every state's names and keys within bbolt's limits (R5 of the defrag spec: what `defragdb` copies) -/
  fits : ∀ k, k ≤ nCommits evs → dataFits (stOf evs k)

/-- **A known outcome's event** in the log prefix `es`: `es` ends with the event of `tok` at `τ` (a
commit of `t` if `t` is writable and commits, else a read), and the results `rs` are `t`'s run on the
state before it. -/
def knownEvP (tok : Tok) (t : TxnA) (rs : List ResA) (es : List Ev) (τ : Clk) : Prop :=
  ∃ es0, rs = (runTxnA (stEnd es0) t).2 ∧
    es = es0 ++ [if t.writable && t.commit then Ev.commit tok t τ else Ev.read tok τ]

/-- The commits of `es ++ es'`. -/
theorem commitsOf_append (es es' : List Ev) : commitsOf (es ++ es') = commitsOf es ++ commitsOf es' := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [commitsOf, ih]

theorem nCommits_append (es es' : List Ev) : nCommits (es ++ es') = nCommits es + nCommits es' := by
  unfold nCommits; rw [commitsOf_append, List.length_append]

theorem commitToks_append (es es' : List Ev) :
    commitToks (es ++ es') = commitToks es ++ commitToks es' := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [commitToks, ih]

/-- The durable prefix is a prefix of the log. -/
theorem durPre_prefix : ∀ (evs : List Ev) (δ : Nat), durPre evs δ <+: evs
  | [], _ => List.prefix_refl _
  | .read tok τ :: es, δ => by
    simp only [durPre]; exact List.prefix_cons_inj _ |>.2 (durPre_prefix es δ)
  | .commit tok t τ :: es, δ => by
    simp only [durPre]
    split
    · exact List.nil_prefix
    · exact List.prefix_cons_inj _ |>.2 (durPre_prefix es (δ - 1))

/-- A read appended changes no state. -/
theorem stEnd_snoc_read (es : List Ev) (tok : Tok) (τ : Clk) :
    stEnd (es ++ [.read tok τ]) = stEnd es := by
  unfold stEnd
  rw [commitsOf_append]
  simp [commitsOf]

end events

/-! ## The round's records -/

/-- A round's ghost names. -/
structure RoundNames where
  /-- the tokens issued in the round (a map, its keys persistent) -/
  iss : GName
  /-- the tokens issued and not yet recorded, each with its parked fraction -/
  un : GName
  /-- the round's permission (`ghostVar _ q ()`) -/
  w : GName
  /-- the abstract records (`ghostVar`, halves) -/
  abs : GName
  /-- the lend of the history's fields (`ghostVar` of `Option (Qp × Nat × GoSlice)`, halves: `histR`,
  `histOpen`): `some (q, c, sl)` while the lock's holder borrows `histOpen`'s halves of `h.clock`
  (at `c`) and `h.ops` (at `sl`), parking `q` of the round's permission -/
  lend : GName
  /-- the round's commit permission (`ghostVar _ q ()`): a token that may commit is issued only with
  a share of it (`histCommit`) -/
  cw : GName
  /-- the seal (`ghostVar` of `Option (List Rec)`, halves: the checker's, `histOpen`'s): `some pre`
  once the checker, with the whole permission (`wg.Wait`), has put the whole commit permission in the
  invariant, the records then being `pre`: no token that may commit is issued after it -/
  cseal : GName
deriving DecidableEq

instance RoundNames.countable : Pos.Countable RoundNames :=
  .ofInjective (fun t => Pos.Countable.encode (t.iss, t.un, t.w, t.abs, t.lend, t.cw, t.cseal))
    (fun a b h => by
      have h := Pos.encode_inj h
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      subst h1 h2 h3 h4 h5 h6 h7; rfl)

section recs
variable [GooseExts]

/-- An abstract record of the history: the token, the transaction, its call time (a reading of the
round; `0` for an earlier round's pending transaction), its outcome and its return time (`neverN`
if unknown). -/
structure Rec where
  tok : Tok
  t : TxnA
  call : Nat
  out : OutA
  ret : Nat

instance Rec.countable : Pos.Countable Rec :=
  .ofInjective (fun r => Pos.Countable.encode (r.tok, r.t, r.call, r.out, r.ret))
    (fun a b h => by
      have h := Pos.encode_inj h
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      subst h1 h2 h3 h4 h5; rfl)

end recs

/-! ## The ghost vocabulary -/

/-- The workload's global ghost names (allocated once at the start). -/
class EtcdapiGS where
  /-- the clock's readings (a monotone list) -/
  clk : GName
  /-- the clock's current value (`ghostVar`, halves: `clkInv`, the round's `histInv`) -/
  cur : GName
  /-- each generation's log name (a monotone list) -/
  gens : GName
  /-- the current generation, with its log and its durable count (`ghostVar` of `(g, evs, δ)`,
  halves: `logInv`, the server's `srvInv`, so that the server's phase is tied to the log; W3a) -/
  gen : GName
  /-- the durable log (a monotone list) -/
  dur : GName
  /-- each round's names (a monotone list) -/
  rounds : GName

/-- The workload's namespace. -/
def etcdapiN : Namespace := nroot.@"etcdapi"
/-- The event log's invariant. -/
def logN : Namespace := etcdapiN.@"log"
/-- The clock's invariant. -/
def clkN : Namespace := etcdapiN.@"clk"
/-- A round's history's invariant. -/
def histN : Namespace := etcdapiN.@"hist"

section addrs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- `h.mu`. -/
abbrev hMu (h : Loc) : Loc :=
  structFieldRef github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.history go!"mu" h
/-- `h.clock`. -/
abbrev hClock (h : Loc) : Loc :=
  structFieldRef github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.history go!"clock" h
/-- `h.ops`. -/
abbrev hOps (h : Loc) : Loc :=
  structFieldRef github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.history go!"ops" h

end addrs

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [eg : EtcdapiGS]

/-! ### The clock -/

/-- `τ` was a reading of the clock (persistent). -/
def clkLb (τ : Clk) : IProp GF := iprop(∃ L : List Clk, monoListLbOwn eg.clk L ∗ ⌜τ ∈ L⌝)

/-- **The clock's invariant**: its readings, strictly increasing, and (half of) the last. -/
def clkInv : IProp GF :=
  iprop(∃ (L : List Clk) (cur : Clk), monoListAuthOwn eg.clk 1 L ∗ ghostVar eg.cur (1 : Qp).half cur ∗
    ⌜L.getLast? = some cur ∧ L.Pairwise clkLt⌝)

/-- The clock's invariant (persistent). -/
def clkCtx : IProp GF := inv clkN (clkInv (GF := GF))

/-! ### Rounds and tokens -/

/-- Round `ρ`'s names are `γr` (persistent). -/
def roundIs (ρ : Nat) (γr : RoundNames) : IProp GF := monoListIdxOwn eg.rounds ρ γr

/-- `tok` was issued in round `ρ` (persistent). -/
def issuedIn (tok : Tok) (ρ : Nat) : IProp GF :=
  iprop(∃ γr, roundIs ρ γr ∗ ghostMapElem γr.iss tok DFrac.discard ())

/-- **`tok`'s call was at `τ`** (persistent): a reading of the clock, in whose round `tok` was
issued. -/
def tokCall (tok : Tok) (τ : Clk) : IProp GF :=
  iprop(monoListIdxOwn tok.c 0 τ ∗ clkLb τ ∗ issuedIn tok τ.1)

/-- `tok`'s read event is still to come (exclusive). -/
def lpR (tok : Tok) : IProp GF := token tok.r
/-- `tok`'s commit event is still to come (exclusive). -/
def lpC (tok : Tok) : IProp GF := token tok.m
/-- The history records `tok` once (exclusive). -/
def recTok (tok : Tok) : IProp GF := token tok.h

/-- `tok`'s client has not decided whether it asks to commit (exclusive). -/
def tokUndecided (tok : Tok) : IProp GF := monoListAuthOwn (A := Option TxnA) tok.a 1 []

/-- **`tok`'s client asked to commit `t`** (persistent; a commit event of `t` needs it), a transaction
that keeps bbolt's limits (`txnKeepsFits`: its operations are `opOk`, R5 of the defrag spec). -/
def askedCommit (tok : Tok) (t : TxnA) : IProp GF :=
  iprop(monoListIdxOwn tok.a 0 (some t) ∗ ⌜txnKeepsFits t⌝ ∗ ∃ τ, tokCall tok τ)

/-- **`tok`'s client sends no commit request, ever** (persistent; exclusive of `askedCommit`). -/
def noCommit (tok : Tok) : IProp GF := monoListIdxOwn tok.a 0 (none : Option TxnA)

/-! ### The event log -/

/-- An event's persistent facts: its time was a reading, its token was called no later, a commit's
token asked to commit. -/
def evOk (e : Ev) : IProp GF :=
  iprop(clkLb (evClk e) ∗ (∃ c, tokCall (evTok e) c ∗ ⌜clkLe c (evClk e)⌝) ∗
    match e with
    | .commit tok t _ => askedCommit tok t
    | .read _ _ => True)

/-- The token an event spent. -/
def evSpent : Ev → IProp GF
  | .commit tok _ _ => lpC tok
  | .read tok _ => lpR tok

/-- **The event log's invariant** (see the file header). -/
def logInv : IProp GF :=
  iprop(∃ (g : Nat) (gs : List GName) (γE : GName) (evs : List Ev) (δ : Nat),
    monoListAuthOwn eg.gens 1 gs ∗ ⌜gs.length = g + 1 ∧ gs[g]? = some γE⌝ ∗
    monoListAuthOwn γE 1 evs ∗ monoListAuthOwn eg.dur 1 (durPre evs δ) ∗
    ghostVar eg.gen (1 : Qp).half ((g, evs, δ) : Nat × List Ev × Nat) ∗ ⌜LogWf evs δ⌝ ∗
    ([∗list] e ∈ evs, evOk e) ∗ [∗list] e ∈ evs, evSpent e)

/-- The event log's invariant (persistent). -/
def logCtx : IProp GF := inv logN (logInv (GF := GF))

/-- `es` is a prefix of generation `g`'s log (persistent). -/
def evLbG (g : Nat) (es : List Ev) : IProp GF :=
  iprop(∃ γE, monoListIdxOwn eg.gens g γE ∗ monoListLbOwn γE es)

/-- **`es` is a prefix of the log, for good** (persistent). -/
def evDur (es : List Ev) : IProp GF := monoListLbOwn eg.dur es

/-- **The known outcome `rs` of `t`, `tok`'s operation, has its event** (persistent): durable, at a
reading `τ` (`knownEvP`). -/
def knownEv (tok : Tok) (t : TxnA) (rs : List ResA) : IProp GF :=
  iprop(∃ (es : List Ev) (τ : Clk), evDur es ∗ clkLb τ ∗ ⌜knownEvP tok t rs es τ⌝)

/-- `knownEv` with its time before `τmax` (persistent): what a record keeps. -/
def knownEvB (tok : Tok) (t : TxnA) (rs : List ResA) (τmax : Clk) : IProp GF :=
  iprop(∃ (es : List Ev) (τ : Clk), evDur es ∗ ⌜knownEvP tok t rs es τ ∧ clkLt τ τmax⌝)

/-! ### The round's history -/

/-- A record's outcome facts: a known one returned after its event (or it is a read-only
transaction with no operation and no result, called before it returned: a defragmentation, which has
no event); an unknown one returns at `never`. -/
def recOut (ρ : Nat) (r : Rec) : IProp GF :=
  if r.out.known then
    iprop(knownEvB r.tok r.t r.out.results (ρ, r.ret) ∨
      ⌜r.t.writable = false ∧ r.t.ops = [] ∧ r.out.results = [] ∧ r.call < r.ret⌝)
  else iprop(⌜r.ret = neverN⌝)

/-- **A record of round `ρ`'s history** (persistent): called in the round (or an earlier round's
pending transaction, at `0`, unknown), a writable transaction that commits (and asked to) or one
that never asks to, and its outcome's facts. -/
def recOk (ρ : Nat) (r : Rec) : IProp GF :=
  iprop((tokCall r.tok (ρ, r.call) ∨ ⌜r.call = 0 ∧ r.out.known = false⌝) ∗
    ((⌜r.t.writable = true ∧ r.t.commit = true⌝ ∗ askedCommit r.tok r.t) ∨ noCommit r.tok) ∗
    recOut ρ r)

/-- **The recorded operation `o` is the record `r`** (persistent). -/
def opRec (ρ : Nat) (o : Operation) (r : Rec) : IProp GF :=
  iprop(ioRep o.Input' o.Output' (r.t, r.out) ∗
    ⌜sint.Z o.Call' = (r.call : Int) ∧ sint.Z o.Return' = (r.ret : Int)⌝ ∗ recOk ρ r)

/-- **What `h.mu` guards**: half of the clock `c` and of `ops` (with their spare capacity and their
records, read-only), the time receipts bounding both, half of the records, half of the lend (none:
the lock's holder returns what it borrowed before it unlocks). -/
def histR (h : Loc) (γr : RoundNames) : IProp GF :=
  iprop(∃ (c : Nat) (sl : GoSlice) (ops : List Operation) (abs : List Rec),
    hClock h ↦{DFrac.own (1 : Qp).half} (W64 c) ∗ hOps h ↦{DFrac.own (1 : Qp).half} sl ∗
    sl ↦*□ ops ∗ ownSliceCap Operation sl (DFrac.own 1) ∗ ⧗ (c + ops.length) ∗
    ghostVar γr.abs (1 : Qp).half abs ∗ ghostVar γr.lend (1 : Qp).half (none : Option (Qp × Nat × GoSlice)))

/-- `histOpen`'s halves of the fields, at rest (`h.clock` at `c`, `h.ops` at `sl`), or lent to the
lock's holder, who parked `q` of the round's permission (so the checker, with the whole permission,
finds them at rest: its unlocked read of `h.ops`). The stores to the fields, under the lock, need the
whole points-tos, and are not atomic. -/
def histFields (h : Loc) (γr : RoundNames) (c : Nat) (sl : GoSlice) : IProp GF :=
  iprop((hClock h ↦{DFrac.own (1 : Qp).half} (W64 c) ∗ hOps h ↦{DFrac.own (1 : Qp).half} sl ∗
      ghostVar γr.lend (1 : Qp).half (none : Option (Qp × Nat × GoSlice))) ∨
    (∃ q : Qp, ghostVar γr.lend (1 : Qp).half (some (q, c, sl)) ∗ ghostVar γr.w q ()))

/-- **The seal of the round's commits** (`histOpen`'s half of `γr.cseal`): unsealed, or sealed at the
records `pre` (still a prefix of the records `abs`), with the whole commit permission, and every issued
token recorded in `pre` or issued after the seal (`post`), which never asks to commit. -/
def histSeal (γr : RoundNames) (abs : List Rec) (I : GMap Tok Unit) : IProp GF :=
  iprop(ghostVar γr.cseal (1 : Qp).half (none : Option (List Rec)) ∨
    ∃ (pre : List Rec) (post : List Tok), ghostVar γr.cseal (1 : Qp).half (some pre) ∗
      ghostVar γr.cw 1 () ∗ ⌜pre <+: abs ∧ ∀ tok, (I !! tok).isSome → tok ∈ pre.map Rec.tok ∨ tok ∈ post⌝ ∗
      [∗list] tok ∈ post, noCommit tok)

/-- The round's open state: the other halves, the clock's current value `(ρ, c)`, every record's
facts and `recTok`, the issued tokens (each recorded or parked), the seal; every call is before
`never` and the records fewer than the time receipts' bound (both kept from `history.add`: porcupine's
`HistOk` needs the records below `2^60`, `checkRound`'s premise on the bound). -/
def histOpen (ρ : Nat) (h : Loc) (γr : RoundNames) : IProp GF :=
  iprop(∃ (c : Nat) (sl : GoSlice) (ops : List Operation) (abs : List Rec)
      (I : GMap Tok Unit) (U : GMap Tok Qp),
    ⌜c < 2 ^ 63⌝ ∗ ⌜∀ r ∈ abs, r.call < neverN⌝ ∗ ⌜ops.length < receiptBound GF⌝ ∗
    histFields h γr c sl ∗
    sl ↦*□ ops ∗ ghostVar eg.cur (1 : Qp).half ((ρ, c) : Clk) ∗ ghostVar γr.abs (1 : Qp).half abs ∗
    ([∗list] o;r ∈ ops;abs, opRec ρ o r) ∗ ([∗list] r ∈ abs, recTok r.tok) ∗
    ghostMapAuth γr.iss 1 I ∗ ghostMapAuth γr.un 1 U ∗ ([∗map] _tok ↦ q ∈ U, ghostVar γr.w q ()) ∗
    ⌜∀ tok, (I !! tok).isSome → tok ∈ abs.map Rec.tok ∨ (U !! tok).isSome⌝ ∗ histSeal γr abs I)

/-- **Round `ρ`'s history invariant**: open, or closed (the whole permission). -/
def histInv (ρ : Nat) (h : Loc) (γr : RoundNames) : IProp GF :=
  iprop(histOpen ρ h γr ∨ ghostVar γr.w 1 ())

/-- **`h` is round `ρ`'s history** (persistent): its names, its lock, its invariant, the clock's,
and the time receipts' bound under which its clock does not wrap (the history owns the bound,
`notes/bounds-plan.md`). -/
def isHist (h : Loc) (ρ : Nat) (γr : RoundNames) : IProp GF :=
  iprop(⌜receiptBound GF ≤ 2 ^ 63⌝ ∗ roundIs ρ γr ∗ (∃ γm, sync.isMutex γm (hMu h) (histR h γr)) ∗
    inv histN (histInv ρ h γr) ∗ clkCtx)

/-- **The right to record, in round `ρ`'s history `h`, transactions that never commit**: the fraction
`q` of the round's permission. -/
def histView (h : Loc) (ρ : Nat) (q : Qp) : IProp GF :=
  iprop(∃ γr, isHist h ρ γr ∗ ghostVar γr.w q ())

/-- **The right to record, in round `ρ`'s history `h`, a writable transaction that commits**: the
fraction `q` of the round's commit permission (a token that may commit is issued only with a share of
it; the checker, with all of it, seals the round's commits before its audit). -/
def histCommit (h : Loc) (ρ : Nat) (q : Qp) : IProp GF :=
  iprop(∃ γr, isHist h ρ γr ∗ ghostVar γr.cw q ())

/-- **A client's handle of round `ρ`'s history `h`**: the fraction `q` of both rights. -/
def histOwn (h : Loc) (ρ : Nat) (q : Qp) : IProp GF :=
  iprop(histView h ρ q ∗ histCommit h ρ q)

/-- A token issued in round `ρ` and not yet recorded (exclusive): the fraction `q` of the round's
permission its client parked in the round's invariant, which its record gives back. Every record
spends one: a client's issued token, or an earlier round's pending transaction, issued again by the
checker at the round's start. -/
def tokUnrec (ρ : Nat) (tok : Tok) (q : Qp) : IProp GF :=
  iprop(∃ γr : RoundNames, roundIs ρ γr ∗ ghostMapElem γr.un tok (DFrac.own 1) q)

/-- **A fresh operation's token**, as a client holds it from its issue (after the call reading `τ`)
to its record: its call, both events still to come, its decision open, its record still to make. -/
def tokFresh (ρ : Nat) (tok : Tok) (τ : Clk) (q : Qp) : IProp GF :=
  iprop(⌜τ.1 = ρ⌝ ∗ tokCall tok τ ∗ lpR tok ∗ lpC tok ∗ tokUndecided tok ∗ recTok tok ∗
    tokUnrec ρ tok q)

/-- **A view's fresh token**: `tokFresh` with its decision made at its issue, never to commit. -/
def tokFreshV (ρ : Nat) (tok : Tok) (τ : Clk) (q : Qp) : IProp GF :=
  iprop(⌜τ.1 = ρ⌝ ∗ tokCall tok τ ∗ lpR tok ∗ lpC tok ∗ noCommit tok ∗ recTok tok ∗
    tokUnrec ρ tok q)

instance clkLb_persistent τ : Persistent (clkLb (GF := GF) τ) := by unfold clkLb; infer_instance
instance clkCtx_persistent : Persistent (clkCtx (GF := GF)) := by unfold clkCtx; infer_instance
instance logCtx_persistent : Persistent (logCtx (GF := GF)) := by unfold logCtx; infer_instance
instance roundIs_persistent ρ γr : Persistent (roundIs (GF := GF) ρ γr) := by
  unfold roundIs; infer_instance
instance issuedIn_persistent tok ρ : Persistent (issuedIn (GF := GF) tok ρ) := by
  unfold issuedIn; infer_instance
instance tokCall_persistent tok τ : Persistent (tokCall (GF := GF) tok τ) := by
  unfold tokCall; infer_instance
instance askedCommit_persistent tok t : Persistent (askedCommit (GF := GF) tok t) := by
  unfold askedCommit; infer_instance
instance noCommit_persistent tok : Persistent (noCommit (GF := GF) tok) := by
  unfold noCommit; infer_instance
instance evLbG_persistent g es : Persistent (evLbG (GF := GF) g es) := by
  unfold evLbG; infer_instance
instance evDur_persistent es : Persistent (evDur (GF := GF) es) := by
  unfold evDur; infer_instance
/-- Two durable prefixes are ordered. -/
theorem evDur_cmp (es1 es2 : List Ev) :
    ⊢ evDur (GF := GF) es1 -∗ evDur es2 -∗ ⌜es1 <+: es2 ∨ es2 <+: es1⌝ := by
  unfold evDur
  iintro H1 H2
  ihave %H := mono_list_lb_valid (GF := GF) eg.dur es1 es2 $$ H1 H2
  ipureintro; exact H
instance knownEv_persistent tok t rs : Persistent (knownEv (GF := GF) tok t rs) := by
  unfold knownEv; infer_instance
instance knownEvB_persistent tok t rs τ : Persistent (knownEvB (GF := GF) tok t rs τ) := by
  unfold knownEvB; infer_instance
instance recOut_persistent ρ r : Persistent (recOut (GF := GF) ρ r) := by
  unfold recOut; split <;> infer_instance
instance recOk_persistent ρ r : Persistent (recOk (GF := GF) ρ r) := by
  unfold recOk; infer_instance
instance opRec_persistent ρ o r : Persistent (opRec (GF := GF) ρ o r) := by
  unfold opRec; infer_instance
instance isHist_persistent h ρ γr : Persistent (isHist (GF := GF) h ρ γr) := by
  unfold isHist; infer_instance

/-! ### Laws: the clock's bump -/

/-- **`history.now`'s bump** (`clkInv` opened with round `ρ`'s half of `γcur`): the clock moves from
`(ρ, c)` to `(ρ, c+1)`, a reading after every earlier one. -/
theorem clk_bump (E : CoPset) (ρ c : Nat) (τ0 : Clk) :
    clkInv (GF := GF) ∗ ghostVar eg.cur (1 : Qp).half ((ρ, c) : Clk) ∗ clkLb τ0 ⊢ |={E}=>
      clkInv (GF := GF) ∗ ghostVar eg.cur (1 : Qp).half ((ρ, c + 1) : Clk) ∗ clkLb ((ρ, c + 1) : Clk) ∗
        ⌜clkLt τ0 ((ρ, c + 1) : Clk)⌝ := by
  unfold clkInv clkLb
  iintro ⟨⟨%L, %cur, Ha, Hc, %hL⟩, Hc', ⟨%L0, Hlb, %hτ0⟩⟩
  ihave %Hpre := mono_list_auth_lb_valid eg.clk 1 L L0 $$ Ha Hlb
  ihave %Hcur := ghostVar_agree eg.cur cur (1 : Qp).half ((ρ, c) : Clk) (1 : Qp).half $$ Hc Hc'
  subst Hcur
  have hlt : ∀ a ∈ L, clkLt a ((ρ, c + 1) : Clk) := by
    intro a ha
    rcases clk_le_last hL.1 hL.2 ha with rfl | h
    · unfold clkLt; right; exact ⟨rfl, Nat.lt_succ_self _⟩
    · exact clkLt_trans h (by unfold clkLt; right; exact ⟨rfl, Nat.lt_succ_self _⟩)
  imod monoListAuthOwn_update_app (GF := GF) (γ := eg.clk) (l := L) [((ρ, c + 1) : Clk)] $$ Ha
    with ⟨Ha, Hlb'⟩
  imod ghostVar_update_halves ((ρ, c + 1) : Clk) eg.cur _ _ $$ Hc Hc' with ⟨Hc, Hc'⟩
  imodintro
  isplitl [Ha Hc]
  · iexists L ++ [((ρ, c + 1) : Clk)], ((ρ, c + 1) : Clk)
    iframe
    ipureintro
    refine ⟨List.getLast?_concat .., ?_⟩
    rw [List.pairwise_append]
    exact ⟨hL.2, List.pairwise_singleton _ _, fun a ha b hb => by
      rw [List.mem_singleton] at hb; subst hb; exact hlt a ha⟩
  iframe Hc'
  isplitl
  · iexists L ++ [((ρ, c + 1) : Clk)]
    iframe
    ipureintro; simp
  · ipureintro; exact hlt τ0 (Hpre.2.subset hτ0)

end defs

theorem clkN_sub : (↑clkN : CoPset) ⊆ ⊤ \ ↑histN := by
  intro x hx
  rw [Iris.Std.LawfulSet.mem_diff]
  refine ⟨CoPset.mem_full, fun h' => ?_⟩
  unfold clkN at hx; unfold histN at h'
  exact ndot_ne_disjoint etcdapiN (show "clk" ≠ "hist" by decide) x ⟨hx, h'⟩

theorem qp_add_one_not_le (q : Qp) (h : q + 1 ≤ 1) : False := by
  rw [Qp.le_iff, Qp.val_add, Qp.val_one] at h
  have := q.2
  grind

section lend
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [eg : EtcdapiGS]

/-! ### Laws: the lend of the history's fields -/

/-- A reading of the clock is at most its current value. -/
theorem clkLb_le_cur (E : CoPset) (hE : ↑clkN ⊆ E) (cur τ : Clk) :
    £ 1 ∗ clkCtx (GF := GF) ∗ ghostVar eg.cur (1 : Qp).half cur ∗ clkLb τ ⊢ |={E}=>
      ghostVar eg.cur (1 : Qp).half cur ∗ ⌜clkLe τ cur⌝ := by
  iintro ⟨Hlc, #Hclk, Hc', #Hlb⟩
  unfold clkCtx
  imod inv_acc (E := E) hE $$ Hclk with ⟨Hci, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hci with Hci
  unfold clkInv clkLb
  icases Hci with ⟨%L, %cur', Ha, Hc, %hL⟩
  icases Hlb with ⟨%L0, Hlb, %hτ⟩
  ihave %Hpre := mono_list_auth_lb_valid eg.clk 1 L L0 $$ Ha Hlb
  ihave %Hcur := ghostVar_agree eg.cur cur' (1 : Qp).half cur (1 : Qp).half $$ Hc Hc'
  subst Hcur
  imod Hclose $$ [Ha Hc] with -
  · inext
    iexists L, cur'
    iframe
    ipureintro; exact hL
  imodintro
  iframe Hc'
  ipureintro
  rcases clk_le_last hL.1 hL.2 (Hpre.2.subset hτ) with h | h
  · subst h; unfold clkLe; omega
  · unfold clkLe; unfold clkLt at h; omega

/-- A record's call is at most the clock's current value (a reading of the round, or `0`). -/
theorem opRec_call_le (E : CoPset) (hE : ↑clkN ⊆ E) (ρ c : Nat) (o : Operation) (r : Rec) :
    £ 1 ∗ clkCtx (GF := GF) ∗ ghostVar eg.cur (1 : Qp).half ((ρ, c) : Clk) ∗ opRec ρ o r ⊢ |={E}=>
      ghostVar eg.cur (1 : Qp).half ((ρ, c) : Clk) ∗ ⌜r.call ≤ c⌝ := by
  iintro ⟨Hlc, #Hclk, Hc, #Hrec⟩
  unfold opRec recOk
  icases Hrec with ⟨-, -, (Hcall | %Hz), -, -⟩
  · unfold tokCall
    icases Hcall with ⟨-, #Hlb, -⟩
    imod clkLb_le_cur E hE _ _ $$ [$Hlc $Hclk $Hc $Hlb] with ⟨Hc, %Hle⟩
    imodintro
    iframe Hc
    ipureintro
    unfold clkLe at Hle
    simp only at Hle
    omega
  · imodintro
    iframe Hc
    ipureintro
    omega

/-- **The lend** (the lock's holder, with its share `q` of the round's permission and the lock's
halves of the fields, borrows `histOpen`'s halves, parking `q/2`). -/
theorem hist_lend (E : CoPset) (hE : ↑histN ⊆ E) (ρ : Nat) (h : Loc) (γr : RoundNames) (q : Qp)
    (c : Nat) (sl : GoSlice) (hc : c < 2 ^ 63) :
    £ 1 ∗ inv histN (histInv (GF := GF) ρ h γr) ∗ ghostVar γr.w q () ∗
      ghostVar γr.lend (1 : Qp).half (none : Option (Qp × Nat × GoSlice)) ∗
      hClock h ↦{DFrac.own (1 : Qp).half} (W64 c) ∗ hOps h ↦{DFrac.own (1 : Qp).half} sl ⊢ |={E}=>
    hClock h ↦ (W64 c) ∗ hOps h ↦ sl ∗ ghostVar γr.w q.half () ∗
      ghostVar γr.lend (1 : Qp).half (some (q.half, c, sl)) := by
  iintro ⟨Hlc, #Hinv, Hw, Hl, Hc, Ho⟩
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  unfold histInv
  icases Hi with (Hi | Hcl)
  · unfold histOpen
    icases Hi with ⟨%c', %sl', %ops, %abs, %I, %U, %hc', %hcb, %hob, Hf, Hrest⟩
    unfold histFields
    icases Hf with (⟨Hc', Ho', Hl'⟩ | ⟨%q', Hl', Hw'⟩)
    · ihave ⟨%Heq, Hc⟩ := typedPointsto_half_combine (hClock h) (W64 c') (W64 c) 1 $$ [Hc' Hc]
      · iframe
      ihave ⟨%Heqo, Ho⟩ := typedPointsto_half_combine (hOps h) sl' sl 1 $$ [Ho' Ho]
      · iframe
      have hcc : c' = c := by
        have h1 : (W64 (c' : Int) : w64).toNat = c' := by word
        have h2 : (W64 (c : Int) : w64).toNat = c := by word
        rw [← h1, ← h2, Heq]
      subst hcc Heqo
      icases ghostVar_split γr.w () q.half q.half $$ [Hw] with ⟨Hw1, Hw2⟩
      · rw [Qp.half_add_half]; iexact Hw
      imod ghostVar_update_halves (some (q.half, c', sl')) γr.lend _ _ $$ Hl Hl' with ⟨Hl, Hl'⟩
      imod Hclose $$ [Hrest Hl' Hw2] with -
      · inext
        ileft
        iexists c', sl', ops, abs, I, U
        isplitr
        · ipureintro; exact hc'
        isplitr
        · ipureintro; exact hcb
        isplitr
        · ipureintro; exact hob
        iframe Hrest
        iright
        iexists q.half
        iframe
      imodintro
      iframe
    · ihave %Hag := ghostVar_agree γr.lend _ _ _ _ $$ Hl Hl'
      cases Hag
  · ihave %Hv := ghostVar_valid_2 γr.w () q () 1 $$ Hw Hcl
    exact (qp_add_one_not_le q Hv.1).elim

/-- **`history.now`'s return** of the fields (borrowed at `c`, the clock now at `c + 1`): the clock's
bump (`clk_bump`, with `histOpen`'s half of `γcur`), the parked fraction back. -/
theorem hist_return_now (ρ : Nat) (h : Loc) (γr : RoundNames) (q q' : Qp) (c : Nat) (sl : GoSlice)
    (τ0 : Clk) (hc : c + 1 < 2 ^ 63) :
    £ 1 ∗ £ 1 ∗ inv histN (histInv (GF := GF) ρ h γr) ∗ clkCtx ∗ ghostVar γr.w q () ∗
      ghostVar γr.lend (1 : Qp).half (some (q', c, sl)) ∗
      hClock h ↦ (W64 ((c + 1 : Nat) : Int)) ∗ hOps h ↦ sl ∗ clkLb τ0 ⊢ |={⊤}=>
    ghostVar γr.w (q + q') () ∗ ghostVar γr.lend (1 : Qp).half (none : Option (Qp × Nat × GoSlice)) ∗
      hClock h ↦{DFrac.own (1 : Qp).half} (W64 ((c + 1 : Nat) : Int)) ∗
      hOps h ↦{DFrac.own (1 : Qp).half} sl ∗ clkLb ((ρ, c + 1) : Clk) ∗ ⌜clkLt τ0 ((ρ, c + 1) : Clk)⌝ := by
  iintro ⟨Hlc1, Hlc2, #Hinv, #Hclk, Hw, Hl, Hc, Ho, #Hτ0⟩
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later $$ Hlc1 Hi with Hi
  unfold histInv
  icases Hi with (Hi | Hcl)
  · unfold histOpen
    icases Hi with ⟨%c', %sl', %ops, %abs, %I, %U, %hc', %hcb, %hob, Hf, Hsl, Hcur, Hrest⟩
    unfold histFields
    icases Hf with (⟨Hc', Ho', Hl'⟩ | ⟨%q'', Hl', Hw'⟩)
    · ihave %Hag := ghostVar_agree γr.lend _ _ _ _ $$ Hl Hl'
      cases Hag
    · ihave %Hag := ghostVar_agree γr.lend _ _ _ _ $$ Hl Hl'
      cases Hag
      unfold clkCtx
      imod inv_acc (E := ⊤ \ ↑histN) clkN_sub $$ Hclk with ⟨Hci, Hclose2⟩
      imod lc_fupd_elim_later $$ Hlc2 Hci with Hci
      imod clk_bump _ ρ c τ0 $$ [Hci Hcur] with ⟨Hci, Hcur, #Hlb, %Hlt⟩
      · iframe; iexact Hτ0
      imod Hclose2 $$ [Hci] with -
      · inext; iexact Hci
      icases (typedPointsto_half_split (hClock h) (W64 ((c + 1 : Nat) : Int)) 1).1 $$ Hc with ⟨Hc1, Hc2⟩
      icases (typedPointsto_half_split (hOps h) _ 1).1 $$ Ho with ⟨Ho1, Ho2⟩
      imod ghostVar_update_halves (none : Option (Qp × Nat × GoSlice)) γr.lend _ _ $$ Hl Hl' with ⟨Hl, Hl'⟩
      imod Hclose $$ [Hrest Hsl Hcur Hl' Hc2 Ho2] with -
      · inext
        ileft
        iexists c + 1, _, ops, abs, I, U
        isplitr
        · ipureintro; exact hc
        isplitr
        · ipureintro; exact hcb
        isplitr
        · ipureintro; exact hob
        iframe
        ileft
        iframe
      imodintro
      iframe Hl Hc1 Ho1 Hlb
      isplitl [Hw Hw']
      · iframe Hw Hw'
      · ipureintro; exact Hlt
  · ihave %Hv := ghostVar_valid_2 γr.w () q () 1 $$ Hw Hcl
    exact (qp_add_one_not_le q Hv.1).elim

/-- **`history.add`'s return** of the fields (borrowed at `c` and `sl0`, `h.ops` now `sl`, holding
`ops ++ [o]`): the record `r` of `o` appended to the abstract records, its `recTok` kept, its token's
parked fraction `q''` back (out of the unrecorded map: recorded now). -/
theorem hist_return_add (ρ : Nat) (h : Loc) (γr : RoundNames) (q q' q'' : Qp) (c : Nat)
    (sl0 sl : GoSlice) (ops : List Operation) (abs : List Rec) (o : Operation) (r : Rec)
    (hc : c + 1 < 2 ^ 63) (hob1 : ops.length + 1 < receiptBound GF) :
    £ 1 ∗ £ 1 ∗ inv histN (histInv (GF := GF) ρ h γr) ∗ clkCtx ∗ roundIs ρ γr ∗ ghostVar γr.w q () ∗
      ghostVar γr.lend (1 : Qp).half (some (q', c, sl0)) ∗
      hClock h ↦ (W64 (c : Int)) ∗ hOps h ↦ sl ∗ sl0 ↦*□ ops ∗ sl ↦*□ (ops ++ [o]) ∗
      ghostVar γr.abs (1 : Qp).half abs ∗ opRec ρ o r ∗ recTok r.tok ∗ tokUnrec ρ r.tok q'' ⊢ |={⊤}=>
    ghostVar γr.w (q + q' + q'') () ∗ ghostVar γr.lend (1 : Qp).half (none : Option (Qp × Nat × GoSlice)) ∗
      hClock h ↦{DFrac.own (1 : Qp).half} (W64 (c : Int)) ∗
      hOps h ↦{DFrac.own (1 : Qp).half} sl ∗ ghostVar γr.abs (1 : Qp).half (abs ++ [r]) := by
  iintro ⟨Hlc1, Hlc2, #Hinv, #Hclk, #Hround, Hw, Hl, Hc, Ho, #Hsl0, #Hsl, Habs, #Hrec, Htok, Hun⟩
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later $$ Hlc1 Hi with Hi
  unfold histInv
  icases Hi with (Hi | Hcl)
  · unfold histOpen
    icases Hi with ⟨%c', %sl', %ops', %abs', %I, %U, %hc', %hcb, %hob, Hf, #Hsl', Hcur, Habs', Hrecs, Htoks,
      HI, HU, HUw, %HIU, Hseal⟩
    unfold histFields
    icases Hf with (⟨Hc', Ho', Hl'⟩ | ⟨%q3, Hl', Hw'⟩)
    · ihave %Hag := ghostVar_agree γr.lend _ _ _ _ $$ Hl Hl'
      cases Hag
    · ihave %Hag := ghostVar_agree γr.lend _ _ _ _ $$ Hl Hl'
      cases Hag
      ihave %Hops := ownSlice_agree sl0 _ _ ops ops' $$ Hsl0 Hsl'
      subst Hops
      ihave %Habs := ghostVar_agree γr.abs _ _ _ _ $$ Habs Habs'
      subst Habs
      imod opRec_call_le (⊤ \ ↑histN) clkN_sub ρ c o r $$ [$Hlc2 $Hclk $Hcur $Hrec] with ⟨Hcur, %Hcle⟩
      unfold tokUnrec
      icases Hun with ⟨%γr', #Hround', Hun⟩
      unfold roundIs
      ihave %Hγ := mono_list_idx_agree eg.rounds ρ γr γr' $$ Hround Hround'
      subst Hγ
      ihave %HUt := ghost_map_lookup $$ HU Hun
      imod ghost_map_delete $$ HU Hun with HU
      icases (BigSepM.bigSepM_delete HUt).1 $$ HUw with ⟨Hw'', HUw⟩
      icases (typedPointsto_half_split (hClock h) (W64 (c : Int)) 1).1 $$ Hc with ⟨Hc1, Hc2⟩
      icases (typedPointsto_half_split (hOps h) _ 1).1 $$ Ho with ⟨Ho1, Ho2⟩
      imod ghostVar_update_halves (none : Option (Qp × Nat × GoSlice)) γr.lend _ _ $$ Hl Hl' with ⟨Hl, Hl'⟩
      imod ghostVar_update_halves (abs ++ [r]) γr.abs _ _ $$ Habs Habs' with ⟨Habs, Habs'⟩
      imod Hclose $$ [Hcur Hrecs Htoks HI HU HUw Hl' Hc2 Ho2 Habs' Htok Hseal] with -
      · inext
        ileft
        iexists c, sl, ops ++ [o], abs ++ [r], I, U.delete r.tok
        isplitr
        · ipureintro; exact hc'
        isplitr
        · ipureintro
          intro r' hr'
          rw [List.mem_append, List.mem_singleton] at hr'
          rcases hr' with hr' | hr'
          · exact hcb r' hr'
          · subst hr'; unfold neverN; omega
        isplitr
        · ipureintro; rw [List.length_append, List.length_singleton]; exact hob1
        isplitl [Hl' Hc2 Ho2]
        · ileft; iframe
        isplitr
        · iexact Hsl
        iframe Hcur Habs' HI HU HUw
        isplitl [Hrecs]
        · iapply BigSepL2.bigSepL2_snoc.2
          iframe Hrecs
          iexact Hrec
        isplitl [Htoks Htok]
        · iapply BigSepL.bigSepL_snoc.2
          iframe
        isplitr
        · ipureintro
          intro tok htok
          rcases HIU tok htok with h1 | h1
          · left; simp only [List.map_append, List.mem_append]; exact Or.inl h1
          · by_cases ht : tok = r.tok
            · subst ht; left; simp
            · right; rw [GMap.lookup_delete_ne _ (Ne.symm ht)]; exact h1
        unfold histSeal
        icases Hseal with (Hns | ⟨%pre, %post, Hs, Hcw1, %Hsp, Hpost⟩)
        · ileft; iexact Hns
        · iright
          iexists pre, post
          iframe Hs Hcw1 Hpost
          ipureintro
          exact ⟨Hsp.1.trans (List.prefix_append _ _), Hsp.2⟩
      imodintro
      iframe Hl Hc1 Ho1 Habs
      iframe Hw''
      iframe Hw Hw'
  · ihave %Hv := ghostVar_valid_2 γr.w () q () 1 $$ Hw Hcl
    exact (qp_add_one_not_le q Hv.1).elim

/-- A fresh token's names avoid those of the keys of `I` and `U`. -/
theorem tok_fresh_none {V W : Type} (I : GMap Tok V) (U : GMap Tok W) (tok : Tok)
    (h : tok.h ∉ I.toList.map (fun p => p.1.h) ++ U.toList.map (fun p => p.1.h)) :
    I !! tok = none ∧ U !! tok = none := by
  constructor
  · cases hI : I !! tok with
    | none => rfl
    | some v =>
      exact absurd (List.mem_append_left _ (List.mem_map.2 ⟨(tok, v), (GMap.mem_toList I tok v).2 hI, rfl⟩)) h
  · cases hU : U !! tok with
    | none => rfl
    | some v =>
      exact absurd (List.mem_append_right _ (List.mem_map.2 ⟨(tok, v), (GMap.mem_toList U tok v).2 hU, rfl⟩)) h

/-- **A token's issue** (after the call reading `τ`, of round `ρ`): fresh names, issued in the round,
unrecorded, parking half of the client's share `q` of the round's permission; its record name `tok.h`
is none of `avoid` (so the token is none of a given list's: `oneShot`'s events durable at its call). A
token that may commit (its decision open): the client holds a share of the commit permission, so the
round's commits are not sealed. -/
theorem tok_issue_avoid (avoid : List GName) (E : CoPset) (hE : ↑histN ⊆ E) (ρ : Nat) (h : Loc)
    (γr : RoundNames) (q qc : Qp) (τ : Clk) (hτ : τ.1 = ρ) :
    £ 1 ∗ inv histN (histInv (GF := GF) ρ h γr) ∗ roundIs ρ γr ∗ ghostVar γr.w q () ∗
      histCommit h ρ qc ∗ clkLb τ ⊢ |={E}=>
    ∃ tok, ⌜tok.h ∉ avoid⌝ ∗ ghostVar γr.w q.half () ∗ histCommit h ρ qc ∗ tokFresh ρ tok τ q.half := by
  iintro ⟨Hlc, #Hinv, #Hround, Hw, Hhc, #Hτ⟩
  ihave Hcw : ghostVar (GF := GF) γr.cw qc () ∗ (ghostVar γr.cw qc () -∗ histCommit h ρ qc) $$ [Hhc]
  · unfold histCommit
    icases Hhc with ⟨%γc, #Hic, Hcw⟩
    unfold isHist
    icases Hic with ⟨%Hrb, #Hrc, #Hmu, #Hinvc, #Hclk⟩
    unfold roundIs
    ihave %Hγ := mono_list_idx_agree eg.rounds ρ γr γc $$ Hround Hrc
    subst Hγ
    iframe Hcw
    iintro Hcw
    iexists γr
    iframe Hcw Hrc Hmu Hinvc Hclk
    ipureintro; exact Hrb
  icases Hcw with ⟨Hcw, Hhc⟩
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  unfold histInv
  icases Hi with (Hi | Hcl)
  · unfold histOpen
    icases Hi with ⟨%c', %sl', %ops', %abs', %I, %U, %hc', %hcb, %hob, Hf, #Hsl', Hcur, Habs', Hrecs, Htoks,
      HI, HU, HUw, %HIU, Hseal⟩
    unfold histSeal
    icases Hseal with (Hns | ⟨%pre, %post, -, Hcw1, -, -⟩)
    rotate_left
    · ihave %Hv := ghostVar_valid_2 γr.cw () qc () 1 $$ Hcw Hcw1
      exact (qp_add_one_not_le qc Hv.1).elim
    imod mono_list_own_alloc (GF := GF) [τ] with ⟨%γc, -, #Hc⟩
    imod token_alloc (GF := GF) with ⟨%γlr, Hlr⟩
    imod token_alloc (GF := GF) with ⟨%γlc, Hlcm⟩
    imod mono_list_own_alloc (GF := GF) ([] : List (Option TxnA)) with ⟨%γa, Ha, -⟩
    imod token_alloc_strong (GF := GF)
      (· ∉ (I.toList.map (fun p => p.1.h) ++ U.toList.map (fun p => p.1.h)) ++ avoid)
      (pred_infinite_not_mem _) with ⟨%γh, %Hfresh, Hh⟩
    have hn := tok_fresh_none I U ⟨γc, γlr, γlc, γa, γh⟩ (fun hm => Hfresh (List.mem_append_left _ hm))
    have hav : γh ∉ avoid := fun hm => Hfresh (List.mem_append_right _ hm)
    imod ghost_map_insert_persist (⟨γc, γlr, γlc, γa, γh⟩ : Tok) () hn.1 $$ HI with ⟨HI, #Hiss⟩
    imod ghost_map_insert (⟨γc, γlr, γlc, γa, γh⟩ : Tok) q.half hn.2 $$ HU with ⟨HU, Hun⟩
    icases ghostVar_split γr.w () q.half q.half $$ [Hw] with ⟨Hw1, Hw2⟩
    · rw [Qp.half_add_half]; iexact Hw
    imod Hclose $$ [Hf Hcur Habs' Hrecs Htoks HI HU HUw Hw2 Hns] with -
    · inext
      ileft
      iexists c', sl', ops', abs', I.insert ⟨γc, γlr, γlc, γa, γh⟩ (),
        U.insert ⟨γc, γlr, γlc, γa, γh⟩ q.half
      isplitr
      · ipureintro; exact hc'
      isplitr
      · ipureintro; exact hcb
      isplitr
      · ipureintro; exact hob
      iframe Hf Hcur Habs' Hrecs Htoks HI HU
      isplitr
      · iexact Hsl'
      isplitl [HUw Hw2]
      · iapply (BigSepM.bigSepM_insert hn.2).2
        iframe
      isplitr
      · ipureintro
        intro tok htok
        by_cases ht : tok = ⟨γc, γlr, γlc, γa, γh⟩
        · subst ht; right; rw [GMap.lookup_insert]; rfl
        · rw [GMap.lookup_insert_ne _ _ (Ne.symm ht)] at htok
          rcases HIU tok htok with h1 | h1
          · left; exact h1
          · right; rw [GMap.lookup_insert_ne _ _ (Ne.symm ht)]; exact h1
      ileft; iexact Hns
    imodintro
    iexists ⟨γc, γlr, γlc, γa, γh⟩
    isplitr
    · ipureintro; exact hav
    iframe Hw1
    isplitl [Hhc Hcw]
    · iapply Hhc; iexact Hcw
    unfold tokFresh tokCall issuedIn tokUnrec lpR lpC tokUndecided recTok
    isplitr
    · ipureintro; exact hτ
    isplitr
    · isplitr
      · unfold monoListIdxOwn
        iexists [τ]
        iframe Hc
        ipureintro; rfl
      iframe Hτ
      iexists γr
      rw [hτ]
      iframe Hround Hiss
    iframe
    iexact Hround
  · ihave %Hv := ghostVar_valid_2 γr.w () q () 1 $$ Hw Hcl
    exact (qp_add_one_not_le q Hv.1).elim

/-- **A token's issue** (after the call reading `τ`, of round `ρ`): fresh names, issued in the round,
unrecorded, parking half of the client's share `q` of the round's permission. -/
theorem tok_issue (E : CoPset) (hE : ↑histN ⊆ E) (ρ : Nat) (h : Loc) (γr : RoundNames) (q qc : Qp)
    (τ : Clk) (hτ : τ.1 = ρ) :
    £ 1 ∗ inv histN (histInv (GF := GF) ρ h γr) ∗ roundIs ρ γr ∗ ghostVar γr.w q () ∗
      histCommit h ρ qc ∗ clkLb τ ⊢ |={E}=>
    ∃ tok, ghostVar γr.w q.half () ∗ histCommit h ρ qc ∗ tokFresh ρ tok τ q.half := by
  iintro H
  imod tok_issue_avoid [] E hE ρ h γr q qc τ hτ $$ H with ⟨%tok, -, Hw, Hhc, Hf⟩
  imodintro
  iexists tok
  iframe

/-- **A token's issue** (after the call reading `τ`, of round `ρ`): fresh names, issued in the round,
unrecorded, parking half of the client's share `q` of the round's permission; its record name `tok.h`
is none of `avoid`. **A view's token**: it never asks to commit (`noCommit`, decided at its issue), so it
needs no share of the commit permission, and is issued after the seal too. -/
theorem tok_issue_view_avoid (avoid : List GName) (E : CoPset) (hE : ↑histN ⊆ E) (ρ : Nat) (h : Loc)
    (γr : RoundNames) (q : Qp) (τ : Clk) (hτ : τ.1 = ρ) :
    £ 1 ∗ inv histN (histInv (GF := GF) ρ h γr) ∗ roundIs ρ γr ∗ ghostVar γr.w q () ∗ clkLb τ ⊢ |={E}=>
    ∃ tok, ⌜tok.h ∉ avoid⌝ ∗ ghostVar γr.w q.half () ∗ tokFreshV ρ tok τ q.half := by
  iintro ⟨Hlc, #Hinv, #Hround, Hw, #Hτ⟩
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  unfold histInv
  icases Hi with (Hi | Hcl)
  · unfold histOpen
    icases Hi with ⟨%c', %sl', %ops', %abs', %I, %U, %hc', %hcb, %hob, Hf, #Hsl', Hcur, Habs', Hrecs, Htoks,
      HI, HU, HUw, %HIU, Hseal⟩
    imod mono_list_own_alloc (GF := GF) [τ] with ⟨%γc, -, #Hc⟩
    imod token_alloc (GF := GF) with ⟨%γlr, Hlr⟩
    imod token_alloc (GF := GF) with ⟨%γlc, Hlcm⟩
    imod mono_list_own_alloc (GF := GF) ([(none : Option TxnA)]) with ⟨%γa, -, #Ha⟩
    imod token_alloc_strong (GF := GF)
      (· ∉ (I.toList.map (fun p => p.1.h) ++ U.toList.map (fun p => p.1.h)) ++ avoid)
      (pred_infinite_not_mem _) with ⟨%γh, %Hfresh, Hh⟩
    have hn := tok_fresh_none I U ⟨γc, γlr, γlc, γa, γh⟩ (fun hm => Hfresh (List.mem_append_left _ hm))
    have hav : γh ∉ avoid := fun hm => Hfresh (List.mem_append_right _ hm)
    imod ghost_map_insert_persist (⟨γc, γlr, γlc, γa, γh⟩ : Tok) () hn.1 $$ HI with ⟨HI, #Hiss⟩
    imod ghost_map_insert (⟨γc, γlr, γlc, γa, γh⟩ : Tok) q.half hn.2 $$ HU with ⟨HU, Hun⟩
    icases ghostVar_split γr.w () q.half q.half $$ [Hw] with ⟨Hw1, Hw2⟩
    · rw [Qp.half_add_half]; iexact Hw
    imod Hclose $$ [Hf Hcur Habs' Hrecs Htoks HI HU HUw Hw2 Hseal] with -
    · inext
      ileft
      iexists c', sl', ops', abs', I.insert ⟨γc, γlr, γlc, γa, γh⟩ (),
        U.insert ⟨γc, γlr, γlc, γa, γh⟩ q.half
      isplitr
      · ipureintro; exact hc'
      isplitr
      · ipureintro; exact hcb
      isplitr
      · ipureintro; exact hob
      iframe Hf Hcur Habs' Hrecs Htoks HI HU
      isplitr
      · iexact Hsl'
      isplitl [HUw Hw2]
      · iapply (BigSepM.bigSepM_insert hn.2).2
        iframe
      isplitr
      · ipureintro
        intro tok htok
        by_cases ht : tok = ⟨γc, γlr, γlc, γa, γh⟩
        · subst ht; right; rw [GMap.lookup_insert]; rfl
        · rw [GMap.lookup_insert_ne _ _ (Ne.symm ht)] at htok
          rcases HIU tok htok with h1 | h1
          · left; exact h1
          · right; rw [GMap.lookup_insert_ne _ _ (Ne.symm ht)]; exact h1
      unfold histSeal
      icases Hseal with (Hns | ⟨%pre, %post, Hs, Hcw1, %Hsp, Hpost⟩)
      · ileft; iexact Hns
      · iright
        iexists pre, ⟨γc, γlr, γlc, γa, γh⟩ :: post
        iframe Hs Hcw1
        isplitr
        · ipureintro
          refine ⟨Hsp.1, fun tok htok => ?_⟩
          by_cases ht : tok = ⟨γc, γlr, γlc, γa, γh⟩
          · subst ht; right; exact List.mem_cons_self ..
          · rw [GMap.lookup_insert_ne _ _ (Ne.symm ht)] at htok
            rcases Hsp.2 tok htok with h1 | h1
            · left; exact h1
            · right; exact List.mem_cons_of_mem _ h1
        iapply BigSepL.bigSepL_cons.2
        iframe Hpost
        unfold noCommit monoListIdxOwn
        iexists [(none : Option TxnA)]
        iframe Ha
        ipureintro; rfl
    imodintro
    iexists ⟨γc, γlr, γlc, γa, γh⟩
    isplitr
    · ipureintro; exact hav
    iframe Hw1
    unfold tokFreshV tokCall issuedIn tokUnrec lpR lpC noCommit recTok
    isplitr
    · ipureintro; exact hτ
    isplitr
    · isplitr
      · unfold monoListIdxOwn
        iexists [τ]
        iframe Hc
        ipureintro; rfl
      iframe Hτ
      iexists γr
      rw [hτ]
      iframe Hround Hiss
    isplitl [Hlr]
    · iexact Hlr
    isplitl [Hlcm]
    · iexact Hlcm
    isplitr
    · unfold monoListIdxOwn
      iexists [(none : Option TxnA)]
      iframe Ha
      ipureintro; rfl
    iframe
    iexact Hround
  · ihave %Hv := ghostVar_valid_2 γr.w () q () 1 $$ Hw Hcl
    exact (qp_add_one_not_le q Hv.1).elim

/-- **The decision never to commit** (`tok`'s client sends no commit request). -/
theorem tok_noCommit (tok : Tok) : tokUndecided (GF := GF) tok ⊢ |==> noCommit tok := by
  unfold tokUndecided noCommit
  iintro Ha
  imod monoListAuthOwn_update_app (GF := GF) [(none : Option TxnA)] $$ Ha with ⟨-, #Hlb⟩
  imodintro
  unfold monoListIdxOwn
  iexists [] ++ [(none : Option TxnA)]
  iframe Hlb
  ipureintro; rfl

/-- **The decision to commit `t`** (`tok`'s client asks to commit it). -/
theorem tok_askCommit (tok : Tok) (t : TxnA) (τ : Clk) (hkf : txnKeepsFits t) :
    tokUndecided (GF := GF) tok ∗ tokCall tok τ ⊢ |==> askedCommit tok t := by
  unfold tokUndecided askedCommit
  iintro ⟨Ha, #Hc⟩
  imod monoListAuthOwn_update_app (GF := GF) [(some t : Option TxnA)] $$ Ha with ⟨-, #Hlb⟩
  imodintro
  isplitr
  · unfold monoListIdxOwn
    iexists [] ++ [(some t : Option TxnA)]
    iframe Hlb
    ipureintro; rfl
  isplitr
  · ipureintro; exact hkf
  · iexists τ
    iexact Hc

/-- **Some reading of the clock** (a client's first `history.now` needs an earlier reading). -/
theorem clk_lb_any :
    £ 1 ∗ clkCtx (GF := GF) ⊢ |={⊤}=> ∃ τ, clkLb (GF := GF) τ := by
  iintro ⟨Hlc, #Hclk⟩
  unfold clkCtx
  imod inv_acc (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hclk with ⟨Hci, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hci with Hci
  unfold clkInv
  icases Hci with ⟨%L, %cur, Ha, Hc, %hL⟩
  ihave #Hlb := monoListLbOwn_get eg.clk 1 L $$ Ha
  imod Hclose $$ [Ha Hc] with -
  · inext
    iexists L, cur
    iframe
    ipureintro; exact hL
  imodintro
  iexists cur
  unfold clkLb
  iexists L
  iframe Hlb
  ipureintro
  exact List.mem_of_getLast? hL.1

/-! ### Laws: the handle's parts -/

/-- A round's history has one round's names. -/
theorem isHist_agree (h : Loc) (ρ : Nat) (γ1 γ2 : RoundNames) :
    isHist (GF := GF) h ρ γ1 ∗ isHist h ρ γ2 ⊢ ⌜γ1 = γ2⌝ := by
  unfold isHist roundIs
  iintro ⟨⟨-, #H1, -⟩, ⟨-, #H2, -⟩⟩
  ihave %H := mono_list_idx_agree eg.rounds ρ γ1 γ2 $$ H1 H2
  ipureintro; exact H

/-- **The handle is its two rights.** -/
theorem histOwn_eq (h : Loc) (ρ : Nat) (q : Qp) :
    histOwn (GF := GF) h ρ q ⊣⊢ histView h ρ q ∗ histCommit h ρ q := by
  unfold histOwn; exact .rfl

/-- `histView`'s fractions. -/
theorem histView_split (h : Loc) (ρ : Nat) (q1 q2 : Qp) :
    histView (GF := GF) h ρ (q1 + q2) ⊣⊢ histView h ρ q1 ∗ histView h ρ q2 := by
  unfold histView
  constructor
  · iintro ⟨%γr, #Hi, Hw⟩
    icases ghostVar_split γr.w () q1 q2 $$ [Hw] with ⟨Hw1, Hw2⟩
    · iexact Hw
    isplitl [Hw1]
    · iexists γr; iframe Hi Hw1
    · iexists γr; iframe Hi Hw2
  · iintro ⟨⟨%γ1, #Hi1, Hw1⟩, ⟨%γ2, #Hi2, Hw2⟩⟩
    ihave %Hγ := isHist_agree h ρ γ1 γ2 $$ [Hi1 Hi2]
    · iframe Hi1 Hi2
    subst Hγ
    iexists γ1
    iframe Hi1
    iapply ((ghostVar_fractional γ1.w ()).fractional q1 q2).2
    iframe Hw1 Hw2

/-- `histCommit`'s fractions. -/
theorem histCommit_split (h : Loc) (ρ : Nat) (q1 q2 : Qp) :
    histCommit (GF := GF) h ρ (q1 + q2) ⊣⊢ histCommit h ρ q1 ∗ histCommit h ρ q2 := by
  unfold histCommit
  constructor
  · iintro ⟨%γr, #Hi, Hw⟩
    icases ghostVar_split γr.cw () q1 q2 $$ [Hw] with ⟨Hw1, Hw2⟩
    · iexact Hw
    isplitl [Hw1]
    · iexists γr; iframe Hi Hw1
    · iexists γr; iframe Hi Hw2
  · iintro ⟨⟨%γ1, #Hi1, Hw1⟩, ⟨%γ2, #Hi2, Hw2⟩⟩
    ihave %Hγ := isHist_agree h ρ γ1 γ2 $$ [Hi1 Hi2]
    · iframe Hi1 Hi2
    subst Hγ
    iexists γ1
    iframe Hi1
    iapply ((ghostVar_fractional γ1.cw ()).fractional q1 q2).2
    iframe Hw1 Hw2

/-- **The handle's fractions** (split and merge). -/
theorem histOwn_split (h : Loc) (ρ : Nat) (q1 q2 : Qp) :
    histOwn (GF := GF) h ρ (q1 + q2) ⊣⊢ histOwn h ρ q1 ∗ histOwn h ρ q2 := by
  unfold histOwn
  constructor
  · iintro ⟨Hv, Hc⟩
    icases (histView_split h ρ q1 q2).1 $$ Hv with ⟨Hv1, Hv2⟩
    icases (histCommit_split h ρ q1 q2).1 $$ Hc with ⟨Hc1, Hc2⟩
    iframe
  · iintro ⟨⟨Hv1, Hc1⟩, ⟨Hv2, Hc2⟩⟩
    isplitl [Hv1 Hv2]
    · iapply (histView_split h ρ q1 q2).2; iframe
    · iapply (histCommit_split h ρ q1 q2).2; iframe

end lend

end bbolt_etcdapi
end EtcdGrove
end Perennial
