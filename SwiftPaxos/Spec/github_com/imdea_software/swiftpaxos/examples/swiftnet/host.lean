/- Lean-first (no Rocq counterpart).

`swiftnet.host`'s spec: `strings.Split(addr, ":")[0]`, what precedes the first `:` (`hostOf`), on
every string (`strings.Split` returns at least one field).
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.DeployRepr

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.imdea_software.swiftpaxos.examples.swiftnet.Assumptions]

open github_com.imdea_software.swiftpaxos.examples.swiftnet swiftpaxos_dist

/-- `host(addr)` returns what precedes the first `:` (`hostOf`). -/
abbrev github_com.imdea_software.swiftpaxos.examples.swiftnet.host.spec : Prop :=
  ∀ (a : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos.examples.swiftnet }}
    (App (Val (@! github_com.imdea_software.swiftpaxos.examples.swiftnet.host)) (Val #a))
  {{ RET #(hostOf a); True }}

end spec

end Perennial
