/-
Ported from dsverify-lab examples/swiftpaxos/proof/Proof/swiftnet/ServersSpecs.lean (lab master 915f964, run swift-n2nofast-1; notes/dsv-swiftpaxos.md).
-/
/-
The internal specs of the server machines' code in the driver (`swiftnet.go`): `nodeConfig`,
`register` (the store to `swift.MaxDescRoutines` is `MaxDescSpec.lean`'s `setMaxDesc.spec`).
`host`, `port`, `RPCAddr` have their own spec files (`Spec/.../swiftnet/{host,port,RPCAddr}.lean`).
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.ServersDefs
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.Hyps
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.config.Defs
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.swift.Inv
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.Codec
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.KitLike
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.MaxDescSpec

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Net Dsv

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp
  GooseGlobalGS.gooseInvGS netShaExts_has netShaExts_hasSha256 netShaExts_hasClock


section specs
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [SwiftNetPkgState GF] [examples.swiftnet.Assumptions]

local notation "swiftnetPkg" => pkg_id.github_com.imdea_software.swiftpaxos.examples.swiftnet

/-- `nodeConfig(al, port, conf)`: a fresh `*config.Config`, plain (`config.plain`: no quorum
file, no proxies, no fixed leader, fast reads as `conf` says), with its `Alias`. -/
abbrev nodeConfig.spec : Prop :=
  ∀ (al : GoString) (port : w64) (v : examples.swiftnet.Conf),
  {{ isPkgInit (PROP := IProp GF) swiftnetPkg }}
    (App (App (App (Val (@! examples.swiftnet.nodeConfig)) (Val #al)) (Val #port)) (Val #v))
  {{ (p : Loc) (cv : config.Config), RET #p; config.plain p (decide (v.FastRead' = W64 1)) ∗
      p ↦□ cv }}

end specs

section register
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics]
variable [SwiftNetPkgState netDistGF] [SwiftHyps netDistGF] [SwiftBufioDeps netDistGF] [SwiftNetDeps netDistGF] [examples.swiftnet.Assumptions]
variable [SwCfg]
variable [net.rpc.Assumptions] [log.Assumptions] [net.http.Assumptions] [RpcHttpAddr netDistGF]
  [H : RpcHttpHyp netDistGF]

/-- `register(ip, port, maddr)` (runReplica's registration, retried): from replica `k` of the
configuration `c` (`k < c.n`; its address `ip:port`), at the master's address (`d.Master.Addr`)
with its service: the replica's id and the membership, as the master's `Register` answers once
ready. -/
abbrev register.spec : Prop :=
  ∀ (γ : SwiftNames netDistGF) (ip : GoString) (port : w64) (k : Nat) (c : Conf),
    replicaAddrs[k]? = some (sp.addrPort ip port) → k < c.n →
  {{ isPkgInit (PROP := IProp netDistGF)
        pkg_id.github_com.imdea_software.swiftpaxos.examples.swiftnet ∗
      conf.is γ c ∗ ⌜γ.W.SS = services γ.conf γ.mem⌝ ∗
      rpcHttp γ.W masterAddr ∗ net.rpc.codecSet net.rpc.RpcCodec.spec ∗ net.rpc.kitCodecOk }}
    (App (App (App (Val (@! examples.swiftnet.register)) (Val #ip)) (Val #port))
      (Val #masterAddr))
  {{ (id : w64) (nl : GoSlice) (nodes : List GoString) (fr : Bool), RET (PairV #id #nl);
      nl ↦* nodes ∗ sp.cfg γ.conf γ.mem nodes.length fr nodes ∗
      ⌜nodes[id.toNat]? = some (sp.addrPort ip port)⌝ }}

end register

end Perennial.github_com.imdea_software.swiftpaxos
