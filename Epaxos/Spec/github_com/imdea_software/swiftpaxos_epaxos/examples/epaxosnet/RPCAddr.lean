/- Lean-first (no Rocq counterpart).

`epaxosnet.RPCAddr`'s spec: on a valid address, its host, `:`, its port plus 1000 (`rpcAddrOf`).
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

/-- `RPCAddr(addr)` of a valid address returns `rpcAddrOf addr`. -/
abbrev github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.RPCAddr.spec : Prop :=
  ∀ (a : GoString), Net.addrOk a = true →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet }}
    (App (Val (@! github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.RPCAddr)) (Val #a))
  {{ RET #(rpcAddrOf a); True }}

end spec

end Perennial
