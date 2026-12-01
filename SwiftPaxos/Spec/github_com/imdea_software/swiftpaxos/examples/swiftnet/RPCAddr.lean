/- Lean-first (no Rocq counterpart).

`swiftnet.RPCAddr`'s spec: on a valid address, its host, `:`, its port plus 1000 (`rpcAddrOf`).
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

/-- `RPCAddr(addr)` of a valid address returns `rpcAddrOf addr`. -/
abbrev github_com.imdea_software.swiftpaxos.examples.swiftnet.RPCAddr.spec : Prop :=
  ∀ (a : GoString), Net.addrOk a = true →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos.examples.swiftnet }}
    (App (Val (@! github_com.imdea_software.swiftpaxos.examples.swiftnet.RPCAddr)) (Val #a))
  {{ RET #(rpcAddrOf a); True }}

end spec

end Perennial
