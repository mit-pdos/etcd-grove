/- Lean-first (no Rocq counterpart).

`quepaxanet.port`'s spec: on a valid address (`Net.addrOk`), its port (`portNat`), the digits after the
colon read in base 10. (On a string without a colon `port` panics: the driver calls it only on the
deployment's addresses, which `WellFormed` checks.)
-/
module

public import QuePaxa.Proof.raxos.examples.quepaxanet.DeployRepr

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.examples.quepaxanet.Assumptions]

open raxos.examples.quepaxanet quepaxa_dist

/-- `port(addr)` of a valid address returns its port (`portNat`). -/
abbrev raxos.examples.quepaxanet.port.spec : Prop :=
  ∀ (a : GoString), Net.addrOk a = true →
  {{ isPkgInit (PROP := IProp GF) pkg_id.raxos.examples.quepaxanet }}
    (App (Val (@! raxos.examples.quepaxanet.port)) (Val #a))
  {{ RET #(W64 (portNat a : Int)); True }}

end spec

end Perennial
