/-
Lean-first (no Rocq counterpart).

# The report protocol, abstract (#68 H2, 2026-11-30; notes/hraft-antithesis-h2-refinement.md §4)

What `Collector.Report` needs of the world, as one record of predicates (`ReportProto`) and three laws
on it, so that the collector's proof is complete now and the refinement (Sim/) instantiates it later
(proving the laws from `Sim` and the `sim_<kind>.law`s). A tracer's report (node `i`, 1-based;
generation `g`; sequence number `s`; event `ev`) carries `sent i g s ev` (persistent: the tracer
registered it before it sent); the collector's answer gives `taken i g s` (persistent: the collector
took it, now or before) or, for a report of an older generation, `stale i g`.

The collector's lock protects `collLockInv P p cl`: its state (`collectorOwn`), the protocol's ghost
`P.G` at the nodes' table and the checker, and the checker's budget (`Within` the stream's weight,
which stays below `Bound`), so that `fits` gives the checker's `BoundedFor` (`CheckLaws.next_within_of`
re-establishes `Within` at the new weight). `isCollector P p` is what a `*Collector` gives its callers
(persistent): its fixed fields, a nil dump (the verified program's), and its mutex with that invariant.
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.collector.Defs

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftCollect

open Iris Iris.BI HraftCheck

/-- Report `(g, s)` is next in sequence after `(gen, seq)` (the Go's `inSeq`, on a report that is no
resend: for the same generation `s > seq`, so `seq + 1` does not wrap). -/
def inSeq (x : w64 × w64) (g s : w64) : Prop :=
  (g = x.1 ∧ uint.nat s = uint.nat x.2 + 1) ∨ (uint.nat x.1 < uint.nat g ∧ uint.nat s = 1)

section proto
variable {GF : BundledGFunctors}

/-- **The report protocol.** `G nodes c`: the collector's ghost (in its lock invariant, beside
`collectorOwn`), at the nodes' table `nodes` and the checker `c`. -/
structure ReportProto (GF : BundledGFunctors) where
  G : List (w64 × w64) → Checker → IProp GF
  sent : Nat → w64 → w64 → Event → IProp GF
  taken : Nat → w64 → w64 → IProp GF
  stale : Nat → w64 → IProp GF
  sent_pers : ∀ i g s ev, Persistent (sent i g s ev)
  taken_pers : ∀ i g s, Persistent (taken i g s)
  stale_pers : ∀ i g, Persistent (stale i g)

instance ReportProto.sent_persistent (P : ReportProto GF) (i : Nat) (g s : w64) (ev : Event) :
    Persistent (P.sent i g s ev) := P.sent_pers i g s ev
instance ReportProto.taken_persistent (P : ReportProto GF) (i : Nat) (g s : w64) :
    Persistent (P.taken i g s) := P.taken_pers i g s
instance ReportProto.stale_persistent (P : ReportProto GF) (i : Nat) (g : w64) :
    Persistent (P.stale i g) := P.stale_pers i g

end proto

section inv
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.collector.Assumptions]

/-- **Taking a report**: an in-sequence report of a registered event, within the checker's bounds, is
taken by the checker without a verdict, and the receipt is minted. -/
def ReportProto.AcceptLaw (P : ReportProto GF) : Prop :=
  ∀ (nodes : List (w64 × w64)) (c : Checker) (i : Nat) (g s : w64) (ev : Event) (x : w64 × w64),
    c.done = false → nodes[i]? = some x → inSeq x g s → c.state.BoundedFor ev →
    P.sent (i + 1) g s ev ∗ P.G nodes c ⊢ |={⊤}=> ∃ c', ⌜c.next ev = .ok c' ∧ c'.done = false⌝ ∗
      P.G (nodes.set i (g, s)) c' ∗ P.taken (i + 1) g s

/-- **A resend**: a report at or below the node's last, in its generation, was taken. -/
def ReportProto.DupLaw (P : ReportProto GF) : Prop :=
  ∀ (nodes : List (w64 × w64)) (c : Checker) (i : Nat) (g s : w64) (ev : Event) (x : w64 × w64),
    nodes[i]? = some x → g = x.1 → uint.nat s ≤ uint.nat x.2 →
    P.sent (i + 1) g s ev ∗ P.G nodes c ⊢ |={⊤}=> P.G nodes c ∗ P.taken (i + 1) g s

/-- **A stale report**: its generation is older than the node's. -/
def ReportProto.StaleLaw (P : ReportProto GF) : Prop :=
  ∀ (nodes : List (w64 × w64)) (c : Checker) (i : Nat) (g : w64) (x : w64 × w64),
    nodes[i]? = some x → uint.nat g < uint.nat x.1 →
    P.G nodes c ⊢ |={⊤}=> P.G nodes c ∗ P.stale (i + 1) g

/-- The three laws. -/
def ReportProto.Laws (P : ReportProto GF) : Prop := P.AcceptLaw ∧ P.DupLaw ∧ P.StaleLaw

/-- **The collector's lock invariant**: its state `cs`, the protocol's ghost at its nodes and checker,
the checker with no verdict and within the stream's weight, which is below `Bound`. -/
def collLockInv (P : ReportProto GF) (p : Loc) (cl : CollPtrs) : IProp GF :=
  iprop(∃ cs : CollState, collectorOwn p cl cs ∗ P.G cs.nodes cs.chk ∗
    ⌜cs.chk.done = false ∧ cs.chk.state.Within (uint.nat cs.weight) ∧ uint.nat cs.weight < 2 ^ 61⌝)

/-- **A collector of protocol `P`** (persistent): its fixed fields, a nil dump, its mutex holding
`collLockInv`. -/
def isCollector (P : ReportProto GF) (p : Loc) : IProp GF :=
  iprop(∃ cl : CollPtrs, collectorRO p cl ∗ ⌜cl.dump = interface.nil⌝ ∗
    (∃ γm, sync.isMutex γm cl.mu (collLockInv P p cl)))

instance isCollector_persistent (P : ReportProto GF) (p : Loc) : Persistent (isCollector P p) := by
  unfold isCollector; infer_instance

end inv

end HraftCollect
end EtcdGrove
end Perennial
