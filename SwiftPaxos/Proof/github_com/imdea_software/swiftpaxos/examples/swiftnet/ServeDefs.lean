/-
The server machines' resources and specs (`swiftnet.go`'s `runMaster(d)`, `runReplica(d, i)`; the
entry points `Master(d)`, `Replica(d, i)` are `Spec/.../swiftnet/{Master,Replica}.lean`), over the
deployment (`SwCfg`; `ServeProof.lean` proves them). Server `0` is the master's machine, server
`i + 1` replica `i`'s (`serverShare`'s indexing):

* `srvBoot i`: server `i`'s boot resources: net/rpc's fresh codec state
  (`codecFresh`), the dialer's state (`cliBoot`), the server's (`net.rpc.srvEnv`, the thread
  bound), net/http's `muxOwner []`, net/rpc's `DefaultServer` with an owned, empty registry
  (`defaultServerO γs γf ∗ svcOwn γf ∅`), the main thread's token (`http.Serve` runs on it), and on
  a replica's machine (`i ≠ 0`) its fresh ghost (`client.ghostFresh`) and the mutable globals'
  points-to (`swift.mutGlobals`);
* `serverRes γ i`: its share and its boot resources.
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.ClientNodeDefs
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.swift.Pkg

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Net Dsv

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp
  GooseGlobalGS.gooseInvGS netShaExts_has netShaExts_hasSha256 netShaExts_hasClock

section defs
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF]
variable [net.rpc.Assumptions] [log.Assumptions] [net.http.Assumptions]
variable [RpcHttpAddr netDistGF] [H : RpcHttpHyp netDistGF] [SwCfg]

/-- Server `i`'s boot resources (see the file header). -/
def srvBoot (i : Nat) : IProp netDistGF :=
  iprop(cnode.codecFresh ∗ cnode.cliBoot ∗ ⌜threadBound netDistGF ≤ 2 ^ 31⌝ ∗ net.rpc.srvEnv ∗
    muxOwner [] ∗ (∃ γs γf, net.rpc.defaultServerO γs γf ∗ net.rpc.svcOwn γf ∅) ∗ threadTok ∗
    (if i = 0 then iprop(True) else client.ghostFresh ∗ swift.mutGlobals))

/-- Server `i`'s start: its share and its boot resources. -/
def serverRes (γ : SwiftNames netDistGF) (i : Nat) : IProp netDistGF :=
  iprop(serverShare γ i ∗ srvBoot i)

end defs

section specs
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF]
variable [net.rpc.Assumptions] [log.Assumptions] [net.http.Assumptions]
variable [examples.swiftnet.Assumptions]
variable [RpcHttpAddr netDistGF] [H : RpcHttpHyp netDistGF] [SwCfg]

local notation "swiftnetPkg" => pkg_id.github_com.imdea_software.swiftpaxos.examples.swiftnet

/-- `runMaster(d)` on the master's machine (server `0`) of the well-formed deployment `d` holds:
returns only after `master.Run` does (on a listener error). -/
abbrev runMaster.spec (γ : SwiftNames netDistGF) : Prop :=
  ∀ (v : examples.swiftnet.Deployment),
  {{ isPkgInit (PROP := IProp netDistGF) swiftnetPkg ∗ swiftpaxos_dist.deployRepr v SwCfg.cfgD ∗
      serverRes γ 0 }}
    (App (Val (@! examples.swiftnet.runMaster)) (Val #v))
  {{ RET #(); True }}

/-- `runReplica(d, i)` on replica `i`'s machine (server `i + 1`) of the well-formed deployment `d`
holds: it never returns. -/
abbrev runReplica.spec (γ : SwiftNames netDistGF) (i : Nat) : Prop :=
  ∀ (v : examples.swiftnet.Deployment),
  {{ isPkgInit (PROP := IProp netDistGF) swiftnetPkg ∗ swiftpaxos_dist.deployRepr v SwCfg.cfgD ∗
      serverRes γ (i + 1) }}
    (App (App (Val (@! examples.swiftnet.runReplica)) (Val #v)) (Val #(W64 (i : Int))))
  {{ RET #(); False }}

end specs

end Perennial.github_com.imdea_software.swiftpaxos
