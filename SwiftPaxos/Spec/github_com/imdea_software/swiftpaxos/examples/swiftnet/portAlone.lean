/- Lean-first (no Rocq counterpart).

`swiftnet.portAlone`'s spec: on valid addresses, whether no address of `as` but `w` has `w`'s port.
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

/-- `portAlone(as, w)`, the addresses valid: whether no address of `as` (`l`) but `w` has `w`'s port. -/
abbrev github_com.imdea_software.swiftpaxos.examples.swiftnet.portAlone.spec : Prop :=
  ∀ (sl : GoSlice) (l : List GoString) (dq : DFrac) (w : GoString),
  (∀ a ∈ l, Net.addrOk a = true) → Net.addrOk w = true →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos.examples.swiftnet ∗ sl ↦*{dq} l }}
    (App (App (Val (@! github_com.imdea_software.swiftpaxos.examples.swiftnet.portAlone)) (Val #sl)) (Val #w))
  {{ RET #(decide (∀ a ∈ l, a ≠ w → portNat a ≠ portNat w)); sl ↦*{dq} l }}

end spec

end Perennial
