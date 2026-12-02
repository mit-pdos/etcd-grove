/- Lean-first (no Rocq counterpart).

`epaxosnet.port`'s spec: on a valid address (`Net.addrOk`), its port (`portNat`), the digits after the
colon read in base 10. (On a string without a colon `port` panics: the driver calls it only on the
deployment's addresses, which `WellFormed` checks.)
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

/-- `port(addr)` of a valid address returns its port (`portNat`). -/
abbrev github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.port.spec : Prop :=
  ∀ (a : GoString), Net.addrOk a = true →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet }}
    (App (Val (@! github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.port)) (Val #a))
  {{ RET #(W64 (portNat a : Int)); True }}

end spec

end Perennial
