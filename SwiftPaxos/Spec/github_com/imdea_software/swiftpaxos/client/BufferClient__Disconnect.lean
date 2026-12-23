/-
Ported from dsverify-lab examples/swiftpaxos/proof/Spec/client/BufferClient__Disconnect.lean (lab master 915f964, run swift-n2nofast-1; notes/dsv-swiftpaxos.md).
-/
/-
`b.Disconnect()`, the embedded `*Client`'s `c.Disconnect()`, after a failed `Connect`.
-/
module

public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.client.Defs
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.Hyps

@[expose] public section

noncomputable section

namespace Perennial.github_com.imdea_software.swiftpaxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Net Dsv

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp
  GooseGlobalGS.gooseInvGS netShaExts_has netShaExts_hasSha256 netShaExts_hasClock

section spec
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF] [SwiftHyps netDistGF] [SwCfg]
variable [net.Assumptions] [net.rpc.Assumptions] -- change log C4 (`failed`)
variable [client.Assumptions]

/-- `c` the `*Client` that `b` embeds. Closes what a failed `Connect` opened; the client is dropped. -/
abbrev client.BufferClient.Disconnect.spec : Prop :=
  ∀ (b c : Loc),
  {{ isPkgInit (PROP := IProp netDistGF) pkg_id.github_com.imdea_software.swiftpaxos.client ∗
      b.[client.BufferClient, go!"Client"] ↦□ c ∗ client.failed b }}
    (App (Val (c @!! go.GoType.PointerType client.Client.ty @!! go!"Disconnect"))
      (Val #()))
  {{ RET #(); True }}

end spec

end Perennial.github_com.imdea_software.swiftpaxos
