/- Lean-first (no Rocq counterpart).

`swiftnet.port`'s spec: on a valid address (`Net.addrOk`), its port (`portNat`), the digits after the
colon read in base 10. (On a string without a colon `port` panics: the driver calls it only on the
deployment's addresses, which `WellFormed` checks.)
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

/-- `port(addr)` of a valid address returns its port (`portNat`). -/
abbrev github_com.imdea_software.swiftpaxos.examples.swiftnet.port.spec : Prop :=
  ∀ (a : GoString), Net.addrOk a = true →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos.examples.swiftnet }}
    (App (Val (@! github_com.imdea_software.swiftpaxos.examples.swiftnet.port)) (Val #a))
  {{ RET #(W64 (portNat a : Int)); True }}

end spec

end Perennial
