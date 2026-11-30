/- Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `hraftnet.Rnd`'s spec (`export.go`: the exported
wrapper of `rnd`, for the traced deployment `examples/antithesis`): `rnd`'s. -/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.ServerDefs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.Base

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

open github_com.hashicorp.raft github_com.hashicorp.raft.examples.hraftnet

/-- `Rnd(n)`, `n > 0`: a number below `n` (any). -/
abbrev github_com.hashicorp.raft.examples.hraftnet.Rnd.spec : Prop :=
  ∀ (n : w64), 0 < uint.Z n →
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet }}
      (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.Rnd)) (Val #n))
    {{ (r : w64), RET #r; ⌜uint.Z r < uint.Z n⌝ }}

end spec

end Perennial
