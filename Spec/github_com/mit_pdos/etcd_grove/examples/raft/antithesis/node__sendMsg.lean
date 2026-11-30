/-
Lean-first (no Rocq counterpart). #33 parity B2 (`notes/antithesis-parity-design.md` §3.5, §4; the
vocabulary is `HarnessDur.lean`'s): the spec of `(*node).sendMsg(m)`, `node.sendMsg.specB2`.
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

/-- **`(*node).sendMsg(m)` under B2**: to the network when alive (B1's); nothing when dead. -/
abbrev node.sendMsg.specB2 : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 31)] (c : Loc) (γ : AntNamesB2) (n : Loc) (j : Fin γ.R.N) (ml : Loc)
    (cap : Bool) (st : MsgSt) (q : Qp) (dead : Bool) (fuse : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.antithesis ∗
      antClusterB2 c γ ∗ nodeROB2 c γ n j ∗ killOwn n dead fuse ∗ netAdder c γ.toAntNames q ∗ threadTok ∗
      msgPtsC ml DFrac.discard DFrac.discard cap st ∗ (⌜dead = true⌝ ∨ sendFacts γ.toAntNames st) ∗
      ⌜γ.mode.SnapStatus' = false⌝ ∗ ⌜st.resps = []⌝ }}
    (App (Val (n @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node.ty @!! go!"sendMsg")) (Val #ml))
  {{ RET #(); killOwn n dead fuse ∗ netAdder c γ.toAntNames q ∗ threadTok ∗
      msgPtsC ml DFrac.discard DFrac.discard cap st }}

end spec

end AntHarness
end EtcdGrove
end Perennial
