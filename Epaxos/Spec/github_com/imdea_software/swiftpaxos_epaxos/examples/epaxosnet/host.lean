/- Lean-first (no Rocq counterpart).

`epaxosnet.host`'s spec: what precedes the last `:` (`hostB`; the string itself without one), on
every string.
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

/-- `host(addr)` returns what precedes the last `:` (`hostB`). -/
abbrev github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.host.spec : Prop :=
  ∀ (a : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet }}
    (App (Val (@! github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.host)) (Val #a))
  {{ RET #(hostB a); True }}

end spec

end Perennial
