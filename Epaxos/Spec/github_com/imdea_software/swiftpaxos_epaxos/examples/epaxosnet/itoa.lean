/- Lean-first (no Rocq counterpart).

`epaxosnet.itoa`'s spec: a fresh slice of `n`'s decimal digits (`itoaB`).
-/
module

public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.DeployRepr

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Assumptions]

open github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet epaxos_dist

/-- `itoa(n)` returns a fresh slice of `n`'s decimal digits. -/
abbrev github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.itoa.spec : Prop :=
  ∀ (n : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet }}
    (App (Val (@! github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.itoa)) (Val #n))
  {{ (sl : GoSlice), RET #sl; sl ↦* itoaB (uint.nat n) }}

end spec

end Perennial
