/-
Lean-first (no Rocq counterpart).

# The collector's state, as the specs see it (#68 H2, 2026-11-30)

The vocabulary of the specs of `examples/antithesis/collector` (`collector.go`): the collector's
abstract state `CollState` (each node's latest generation and sequence number, the reports taken
`k`, the stream's weight so far, whether a report was refused for the bounds, the checker), and the
two parts of a `*Collector`:

* `collectorRO p cl`: the fields `New` sets and nothing writes again (the mutex, the nodes' slice, the
  checker, the dump), persistent: what a caller reads without the lock;
* `collectorOwn p cl cs`: what the lock protects, holding `cs` (the fields `k`, `weight`, `full`, the
  nodes' elements and the checker), owned: the lock invariant's content.

`fitsB`/`fitsAfter` are `Collector.fits`'s answer and successor, as the Go computes them (its weight a
`uint64` sum: `fitsW_nat` relates it to the checker's `Event.weight`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.Defs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.collector.Base

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftCollect

open Iris Iris.BI HraftCheck

/-! The checker's bounds as decisions (`numOk`, `entriesOk`, `numsOk` answer them). -/

instance numOk_decidable (x : Int) : Decidable (numOk x) := by unfold numOk; infer_instance
instance entriesOk_decidable (es : List Entry) : Decidable (entriesOk es) := by
  unfold entriesOk; infer_instance
instance Req.NumsOk_decidable (r : Req) : Decidable r.NumsOk := by unfold Req.NumsOk; infer_instance
instance Event.NumsOk_decidable (ev : Event) : Decidable ev.NumsOk := by
  unfold Event.NumsOk; infer_instance

/-- The collector's state (`Collector`'s fields but the mutex, the slice and the dump): node `i + 1`'s
`(gen, seq)` at `nodes[i]`, the reports accepted `k`, the stream's weight `weight` (one plus each
accepted report's), whether a report was refused for the bounds `full`, the checker `chk`. -/
structure CollState where
  nodes : List (w64 × w64)
  k : w64
  weight : w64
  full : Bool
  chk : Checker

/-- `New(n, cfg, dump)`'s state: `n` nodes with no report, nothing taken, weight one, the checker of
`cfg` at its start. -/
def CollState.init (n : Nat) (cfg : Config) : CollState :=
  { nodes := List.replicate n (W64 0, W64 0), k := W64 0, weight := W64 1, full := false,
    chk := { state := init0 cfg } }

/-- `Bound` (`1 << 61 = 2305843009213693952`, the checker's `numBound`). -/
def boundW : w64 := W64 2305843009213693952

/-- `fits`'s weight of `ev`: `uint64(len(ev.Entries)) + uint64(len(ev.Req.Entries)) + 2`. -/
def fitsW (ev : Event) : w64 := W64 ev.entries.length + W64 ev.req.entries.length + W64 2

/-- `s.fits(ev)`'s answer: not full, `ev`'s numbers within the bound, and its weight below what is
left (`w < Bound - s.weight`, in `uint64`). -/
def fitsB (cs : CollState) (ev : Event) : Bool :=
  !cs.full && decide ev.NumsOk && decide (uint.nat (fitsW ev) < uint.nat (boundW - cs.weight))

/-- `s.fits(ev)`'s successor: the weight raised by `ev`'s if it fits. -/
def fitsAfter (cs : CollState) (ev : Event) : CollState :=
  if fitsB cs ev then { cs with weight := cs.weight + fitsW ev } else cs

/-- `fits`'s weight is the checker's `Event.weight`, unless that reaches `2^64` (two entry lists of
length about `2^63` each, which no memory holds). -/
theorem fitsW_nat (ev : Event) (h : ev.weight < 2 ^ 64) : uint.nat (fitsW ev) = ev.weight := by
  unfold Event.weight Event.size at h
  unfold fitsW Event.weight Event.size
  word

/-- A slice's length, as the `uint64` of its `int` (`uint64(len(sl))`). -/
theorem len_eq_W64 (n : w64) (h : 0 ≤ sint.Z n) : n = W64 (sint.nat n) := by word

/-- `Forall₂` at an index (the check package's `forall₂_getElem`, in a module the collector's proofs
import). -/
theorem forall₂_getElem' {A B : Type} {R : A → B → Prop} :
    ∀ {l1 : List A} {l2 : List B}, List.Forall₂ R l1 l2 → ∀ (i : Nat) (h1 : i < l1.length)
      (h2 : i < l2.length), R l1[i] l2[i]
  | _, _, .nil, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _, _, .cons hab _, 0, _, _ => hab
  | _, _, .cons _ hr, i + 1, h1, h2 =>
    forall₂_getElem' hr i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.collector.Assumptions]

/-- The fields of a `*Collector` that never change after `New`. -/
structure CollPtrs where
  mu : Loc
  nodes : GoSlice
  c : Loc
  dump : github_com.hashicorp.raft.examples.antithesis.collector.Dump

/-- The Go `node` of `(gen, seq)`. -/
def nodeV (x : w64 × w64) : github_com.hashicorp.raft.examples.antithesis.collector.node := ⟨x.1, x.2⟩

/-- **The collector's fixed fields** (persistent): its mutex, its nodes' slice, its checker, its dump. -/
def collectorRO (p : Loc) (cl : CollPtrs) : IProp GF :=
  iprop(p.[github_com.hashicorp.raft.examples.antithesis.collector.Collector, go!"mu"] ↦□ cl.mu ∗
    p.[github_com.hashicorp.raft.examples.antithesis.collector.Collector, go!"nodes"] ↦□ cl.nodes ∗
    p.[github_com.hashicorp.raft.examples.antithesis.collector.Collector, go!"c"] ↦□ cl.c ∗
    p.[github_com.hashicorp.raft.examples.antithesis.collector.Collector, go!"dump"] ↦□ cl.dump)

instance collectorRO_persistent (p : Loc) (cl : CollPtrs) : Persistent (collectorRO (GF := GF) p cl) := by
  unfold collectorRO; infer_instance

/-- **The collector's state `cs`** (what its lock protects, owned): the fields `k`, `weight`, `full`,
the nodes' elements, the checker. -/
def collectorOwn (p : Loc) (cl : CollPtrs) (cs : CollState) : IProp GF :=
  iprop(p.[github_com.hashicorp.raft.examples.antithesis.collector.Collector, go!"k"] ↦ cs.k ∗
    p.[github_com.hashicorp.raft.examples.antithesis.collector.Collector, go!"weight"] ↦ cs.weight ∗
    p.[github_com.hashicorp.raft.examples.antithesis.collector.Collector, go!"full"] ↦ cs.full ∗
    cl.nodes ↦* cs.nodes.map nodeV ∗ checkerOwn cl.c cs.chk)

/-- The collector's refusal's message (`errRefused`'s `errors.New`). -/
def refusedMsg : GoString := go!"collector: report refused"

/-- **`err` is `errors.New(msg)`** (persistent): a `*errors.errorString` whose `Error()` is `msg` (what
net/rpc's server sends back as the call's error, `net.rpc.errMsg`). -/
def newErr (err : GoInterface) (msg : GoString) : IProp GF :=
  iprop(∃ x : Loc, ⌜err = interface.mkOk (go.GoType.PointerType errors.errorString.ty) #x⌝ ∗
    □ ∀ Φ : val → IProp GF, ▷ Φ #msg -∗
      WP (App (Val #(methods (go.GoType.PointerType errors.errorString.ty) go!"Error" #x)) (Val #()))
        {{ Φ }})

instance newErr_persistent (err : GoInterface) (msg : GoString) : Persistent (newErr (GF := GF) err msg) := by
  unfold newErr; infer_instance

end defs

end HraftCollect
end EtcdGrove
end Perennial
