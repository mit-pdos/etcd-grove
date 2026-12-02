/- Lean-first (no Rocq counterpart).

`quepaxanet.portAlone`'s spec: on valid addresses, whether no address of `as` but `w` has `w`'s port.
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

/-- `portAlone(as, w)`, the addresses valid: whether no address of `as` (`l`) but `w` has `w`'s port. -/
abbrev raxos.examples.quepaxanet.portAlone.spec : Prop :=
  ∀ (sl : GoSlice) (l : List GoString) (dq : DFrac) (w : GoString),
  (∀ a ∈ l, Net.addrOk a = true) → Net.addrOk w = true →
  {{ isPkgInit (PROP := IProp GF) pkg_id.raxos.examples.quepaxanet ∗ sl ↦*{dq} l }}
    (App (App (Val (@! raxos.examples.quepaxanet.portAlone)) (Val #sl)) (Val #w))
  {{ RET #(decide (∀ a ∈ l, a ≠ w → portNat a ≠ portNat w)); sl ↦*{dq} l }}

end spec

end Perennial
