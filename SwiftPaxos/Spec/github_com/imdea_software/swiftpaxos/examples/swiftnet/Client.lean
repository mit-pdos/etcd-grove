/- Lean-first (no Rocq counterpart).

`swiftnet.Client(d, c)`'s specs: on the well-formed deployment the proof is about (`SwCfg.cfgD`) and
one of its clients `c`, from client machine `c`'s start (`cnode.clientRes`: its share and boot
resources, the link invariant, remote's protocols of its serve address), it never returns; on a
malformed deployment or an index that is no client's, from nothing, it returns at once.
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.ClientNodeDefs

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Net Dsv
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.imdea_software.swiftpaxos.examples.swiftnet (KIn swS0)

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp
  GooseGlobalGS.gooseInvGS netShaExts_has netShaExts_hasSha256 netShaExts_hasClock

local notation "swiftnetPkg" => pkg_id.github_com.imdea_software.swiftpaxos.examples.swiftnet

section spec
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF]
variable [net.Assumptions] [net.rpc.Assumptions] [log.Assumptions]
  [net.http.Assumptions] [client.Assumptions] [examples.swiftnet.Assumptions]
variable [RpcHttpAddr netDistGF] [H : RpcHttpHyp netDistGF]

section good
variable [SwCfg] [ρ : RemoteGS]

/-- `Client(d, c)` on client machine `c` (`c < len(d.Clients)`) of the well-formed deployment `d`
holds (`SwCfg.cfgD`): it never returns. -/
abbrev examples.swiftnet.Client.spec : Prop :=
  ∀ (γ : SwiftNames netDistGF) (γk : GName) (c : Nat) (v : examples.swiftnet.Deployment),
  c < nClients →
  {{ isPkgInit (PROP := IProp netDistGF) swiftnetPkg ∗ swiftpaxos_dist.deployRepr v SwCfg.cfgD ∗
      cnode.clientRes γ γk c }}
    (App (App (Val (@! examples.swiftnet.Client)) (Val #v)) (Val #(W64 (c : Int))))
  {{ RET #(); False }}

end good

/-- `Client(d, c)` on a malformed deployment `D` or an index `c` that is no client's: it returns
at once. -/
abbrev examples.swiftnet.Client.specBad : Prop :=
  ∀ (v : examples.swiftnet.Deployment) (D : swiftpaxos_dist.Deployment) (c : w64),
  ¬ D.WF ∨ D.nc ≤ uint.nat c →
  {{ isPkgInit (PROP := IProp netDistGF) swiftnetPkg ∗ swiftpaxos_dist.deployRepr v D }}
    (App (App (Val (@! examples.swiftnet.Client)) (Val #v)) (Val #c))
  {{ RET #(); True }}

end spec

end Perennial.github_com.imdea_software.swiftpaxos
