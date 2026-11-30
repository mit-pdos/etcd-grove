/-
Lean-first (no Rocq counterpart). #33 parity B2 (`notes/antithesis-parity-design.md` §3.5, §4; the
vocabulary is `HarnessDur.lean`'s): the spec of `(*node).applyCommitted(by, ents)`, `node.applyCommitted.specB2`.
(Until 2026-11-28 it was in `SpecsB2.lean`, beside B1's spec of this file, removed with B1's proofs.)
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessDur

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]
variable [check_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.check.Assumptions]

/-- **`(*node).applyCommitted(by, ents)` under B2**: nothing for no entries; otherwise `reportCause` and
`emit(apply)`, each of which may kill (`causeStep`, then `emitStep`), the updates asked for only where
they record; the caller's state given back: `Q₀` (nothing recorded), `Q₁` (the cause only), `Q₂` (both);
`n.applied` set and the cause cell cleared either way. -/
abbrev node.applyCommitted.specB2 : Prop :=
  ∀ (c : Loc) (γ : AntNamesB2) (n : Loc) (j : Fin γ.R.N) (by_ : GoString) (sl : GoSlice) (dq : DFrac)
    (els : List Loc) (es : List EntryM) (a : w64) (cl : Loc) (o : Option AntCheck.Event)
    (Q₀ Q₁ Q₂ : IProp GF) (dead : Bool) (fuse : w64), AllNormal es →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.antithesis ∗
      antClusterB2 c γ ∗ nodeROB2 c γ n j ∗ killOwn n dead fuse ∗ sl ↦*{dq} els ∗
      ([∗list] p;e ∈ els;es, entRO p e) ∗
      n.[H.node, go!"applied"] ↦ a ∗ n.[H.node, go!"cause"] ↦ cl ∗ pendingCause cl o ∗
      (if es = [] then Q₀ else
        if (causeStep o dead fuse).1 then
          reports γ.strm (o.toList.map (atNode (AntSim.nameOf (AntSim.nodeId j))))
            (if (emitStep (causeStep o dead fuse).2.1 (causeStep o dead fuse).2.2).1 then
              iprop(⧗ (es.length + 2) -∗
                reports γ.strm [atNode (AntSim.nameOf (AntSim.nodeId j)) (applyEvM by_ es)] Q₂)
            else Q₁)
        else Q₀) }}
    (App (App (Val (n @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node.ty @!! go!"applyCommitted")) (Val #by_)) (Val #sl))
  {{ RET #(); sl ↦*{dq} els ∗ ([∗list] p;e ∈ els;es, entRO p e) ∗
      (if es = [] then killOwn n dead fuse ∗ n.[H.node, go!"applied"] ↦ a ∗ n.[H.node, go!"cause"] ↦ cl ∗
          pendingCause cl o ∗ Q₀
       else
        killOwn n (emitStep (causeStep o dead fuse).2.1 (causeStep o dead fuse).2.2).2.1
            (emitStep (causeStep o dead fuse).2.1 (causeStep o dead fuse).2.2).2.2 ∗
          n.[H.node, go!"applied"] ↦ (es.getLast?.map (·.Index')).getD a ∗ n.[H.node, go!"cause"] ↦ null ∗
          (if (causeStep o dead fuse).1 then
            (if (emitStep (causeStep o dead fuse).2.1 (causeStep o dead fuse).2.2).1 then Q₂ else Q₁)
          else Q₀)) }}

end spec

end AntHarness
end EtcdGrove
end Perennial
