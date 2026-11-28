/-
Lean-first (no Rocq counterpart). #33 parity B2 (`notes/antithesis-parity-design.md` §3.5, §4; the
vocabulary is `HarnessDur.lean`'s): the spec of `(*node).stateEv(e, hs, ents)`, `node.stateEv.specB2`.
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

/-- **`(*node).stateEv(e, hs, ents)` under B2** (`node.stateEv.spec`'s text over the B2 vocabulary). -/
abbrev node.stateEv.specB2 : Prop :=
  ∀ (c : Loc) (γ : AntNamesB2) (n : Loc) (j : Fin γ.R.N) (e : GoString) (hp : Loc) (hs : HardStateM)
    (sl : GoSlice) (dq : DFrac) (els : List Loc) (es : List EntryM), AllNormal es →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.antithesis ∗
      antClusterB2 c γ ∗ nodeROB2 c γ n j ∗ hsRO hp hs ∗ sl ↦*{dq} els ∗ [∗list] p;e ∈ els;es, entRO p e }}
    (App (App (App (Val (n @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node.ty @!! go!"stateEv")) (Val #e)) (Val #hp)) (Val #sl))
  {{ (p : Loc), RET #p; sl ↦*{dq} els ∗ ([∗list] p;e ∈ els;es, entRO p e) ∗ eventOwn p (stateEvM e hs es) ∗
      ⧗ es.length }}

end spec

end AntHarness
end EtcdGrove
end Perennial
