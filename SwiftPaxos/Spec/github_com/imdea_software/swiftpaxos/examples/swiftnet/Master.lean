/- Lean-first (no Rocq counterpart).

`swiftnet.Master(d)`'s specs: on the well-formed deployment the proof is about (`SwCfg.cfgD`), from
the master's machine's start (`serverRes γ 0`: its share, with the membership's writer token, and
its boot resources), it returns only after `master.Run` does; on a malformed deployment, from
nothing, it returns at once.
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.ServeDefs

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
variable [SwCfg]

/-- `Master(d)` on the master's machine of the well-formed deployment `d` holds (`SwCfg.cfgD`). -/
abbrev examples.swiftnet.Master.spec : Prop :=
  ∀ (γ : SwiftNames netDistGF) (v : examples.swiftnet.Deployment),
  {{ isPkgInit (PROP := IProp netDistGF) swiftnetPkg ∗ swiftpaxos_dist.deployRepr v SwCfg.cfgD ∗
      serverRes γ 0 }}
    (App (Val (@! examples.swiftnet.Master)) (Val #v))
  {{ RET #(); True }}

end good

/-- `Master(d)` on a malformed deployment `D`: it returns at once. -/
abbrev examples.swiftnet.Master.specBad : Prop :=
  ∀ (v : examples.swiftnet.Deployment) (D : swiftpaxos_dist.Deployment), ¬ D.WF →
  {{ isPkgInit (PROP := IProp netDistGF) swiftnetPkg ∗ swiftpaxos_dist.deployRepr v D }}
    (App (Val (@! examples.swiftnet.Master)) (Val #v))
  {{ RET #(); True }}

end spec

end Perennial.github_com.imdea_software.swiftpaxos
