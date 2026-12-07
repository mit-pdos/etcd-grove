/- Lean-first (no Rocq counterpart).

`swiftnet.Replica(d, i)`'s specs: on the well-formed deployment the proof is about (`SwCfg.cfgD`) and
one of its replicas `i`, from replica `i`'s machine's start (`serverRes γ (i + 1)`: its share, with
its protocol share and prediction token, and its boot resources), it never returns; on a malformed
deployment or an index that is no replica's, from nothing, it returns at once.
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

/-- `Replica(d, i)` on replica `i`'s machine (`i < len(d.Replicas)`) of the well-formed deployment
`d` holds (`SwCfg.cfgD`): it never returns. -/
abbrev examples.swiftnet.Replica.spec : Prop :=
  ∀ (γ : SwiftNames netDistGF) (i : Nat) (v : examples.swiftnet.Deployment), i < nReplicas →
  {{ isPkgInit (PROP := IProp netDistGF) swiftnetPkg ∗ swiftpaxos_dist.deployRepr v SwCfg.cfgD ∗
      serverRes γ (i + 1) }}
    (App (App (Val (@! examples.swiftnet.Replica)) (Val #v)) (Val #(W64 (i : Int))))
  {{ RET #(); False }}

end good

/-- `Replica(d, i)` on a malformed deployment `D` or an index `i` that is no replica's: it returns
at once. -/
abbrev examples.swiftnet.Replica.specBad : Prop :=
  ∀ (v : examples.swiftnet.Deployment) (D : swiftpaxos_dist.Deployment) (i : w64),
  ¬ D.WF ∨ D.nr ≤ uint.nat i →
  {{ isPkgInit (PROP := IProp netDistGF) swiftnetPkg ∗ swiftpaxos_dist.deployRepr v D }}
    (App (App (Val (@! examples.swiftnet.Replica)) (Val #v)) (Val #i))
  {{ RET #(); True }}

end spec

end Perennial.github_com.imdea_software.swiftpaxos
