/- Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `hraftnet.APITimeout`'s spec (`export.go`: the exported
wrapper of `apiTimeout`, for the traced deployment `examples/antithesis`): `apiTimeout`'s. -/
module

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

open github_com.hashicorp.raft.examples.hraftnet

/-- `APITimeout()`: a duration (`APITimeoutMs` milliseconds). -/
abbrev github_com.hashicorp.raft.examples.hraftnet.APITimeout.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet }}
    (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.APITimeout)) (Val #()))
  {{ (d : w64), RET #d; True }}

end spec

end Perennial
