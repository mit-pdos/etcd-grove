/-
Lean-first (no Rocq counterpart). #33 parity B2 (`notes/antithesis-parity-design.md` §3.5, §4; the
vocabulary is `HarnessDur.lean`'s): the spec of `(*node).emit(ev)`, `node.emit.specB2`.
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

/-- **`(*node).emit(p)` under B2**: dead, nothing recorded; a fuse that burns out kills, nothing
recorded; otherwise recorded (`emitStep`). The caller's update (`reports`) is asked for, and `Q` given
back, only when it records (an update cannot be returned unfired). -/
abbrev node.emit.specB2 : Prop :=
  ∀ (c : Loc) (γ : AntNamesB2) (n : Loc) (j : Fin γ.R.N) (p : Loc) (ev : AntCheck.Event) (Q : IProp GF)
    (dead : Bool) (fuse : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.antithesis ∗
      antClusterB2 c γ ∗ nodeROB2 c γ n j ∗ killOwn n dead fuse ∗ eventOwn p ev ∗
      (if (emitStep dead fuse).1 then reports γ.strm [atNode (AntSim.nameOf (AntSim.nodeId j)) ev] Q else emp) }}
    (App (Val (n @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node.ty @!! go!"emit")) (Val #p))
  {{ (b : Bool), RET #b; killOwn n (emitStep dead fuse).2.1 (emitStep dead fuse).2.2 ∗
      ⌜b = (emitStep dead fuse).1⌝ ∗ (if b then Q else emp) }}

end spec

end AntHarness
end EtcdGrove
end Perennial
