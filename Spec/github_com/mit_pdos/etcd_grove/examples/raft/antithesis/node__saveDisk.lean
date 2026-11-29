/-
Lean-first (no Rocq counterpart). #33 parity B2 (`notes/antithesis-parity-design.md` §3.5, §4; the
vocabulary is `HarnessDur.lean`'s): the spec of `(*node).saveDisk(hs, ents)`, `node.saveDisk.specB2`.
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

/-- **`(*node).saveDisk(hs, ents)` under B2**: the write when alive; nothing when dead. -/
abbrev node.saveDisk.specB2 : Prop :=
  ∀ (c : Loc) (γ : AntNamesB2) (n : Loc) (j : Fin γ.R.N) (d : Loc) (w : AntSim.DurW) (hp : Loc)
    (oh : Option HardStateM) (sl : GoSlice) (els : List Loc) (es : List EntryM) (dead : Bool) (fuse : w64),
    SaveOk w es →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.antithesis ∗
      antClusterB2 c γ ∗ nodeROB2 c γ n j ∗ n.[H.node, go!"disk"] ↦□ d ∗ killOwn n dead fuse ∗ diskOwn d w ∗ hsOptRO hp oh ∗
      sl ↦*□ els ∗ [∗list] p;e ∈ els;es, entRO p e }}
    (App (App (Val (n @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node.ty @!! go!"saveDisk")) (Val #hp)) (Val #sl))
  {{ RET #(); killOwn n dead fuse ∗ diskOwn d (if dead then w else saveW w oh es) }}

end spec

end AntHarness
end EtcdGrove
end Perennial
