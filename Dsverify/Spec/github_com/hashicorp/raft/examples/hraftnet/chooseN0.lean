/-
`hraftnet.chooseN0`'s spec (the hraft kit's orchestrator, notes/dsv-hraft.md, S5g).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.ConfDefs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.Assumptions]

open github_com.hashicorp.raft.examples.hraftnet

/-- `chooseN0(ns)`, `ns > 0` servers: 1 to `ns` (`1 + rnd(ns)`), with two receipts of its steps
(the orchestrator's draw spends them on the drawn protocol's bounds, `gprot.alloc_init`). -/
abbrev github_com.hashicorp.raft.examples.hraftnet.chooseN0.spec : Prop :=
  ∀ (ns : w64), 0 < uint.Z ns →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet }}
    (App (Val (@! chooseN0)) (Val #ns))
  {{ (r : w64), RET #r; ∃ n : Nat, ⌜r = W64 (n : Int) ∧ N0Ok (uint.nat ns) n⌝ ∗ ⧗ 2 }}

end spec

end Perennial
