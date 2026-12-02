/- Lean-first (no Rocq counterpart).

`gryffnet.RPCAddr`'s spec: on a valid address, its host, `:`, its port plus 1000 (`rpcAddrOf`).
-/
module

public import Gryff.Proof.gryff.examples.gryffnet.DeployRepr

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : gryff.examples.gryffnet.Assumptions]

open gryff.examples.gryffnet gryff_dist

/-- `RPCAddr(addr)` of a valid address returns `rpcAddrOf addr`. -/
abbrev gryff.examples.gryffnet.RPCAddr.spec : Prop :=
  ∀ (a : GoString), Net.addrOk a = true →
  {{ isPkgInit (PROP := IProp GF) pkg_id.gryff.examples.gryffnet }}
    (App (Val (@! gryff.examples.gryffnet.RPCAddr)) (Val #a))
  {{ RET #(rpcAddrOf a); True }}

end spec

end Perennial
