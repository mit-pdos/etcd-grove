/-
Ported from dsverify-lab examples/swiftpaxos/proof/Proof/defs/Link.lean (lab master 915f964, run swift-n2nofast-1; notes/dsv-swiftpaxos.md).
-/
/-
`replica/defs`' linked results (the adapter's and the master's callees).
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.replica.defs.NewBeTheLeaderReply
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.Hyps

@[expose] public section

noncomputable section

namespace Perennial.github_com.imdea_software.swiftpaxos

open Iris

open Net Dsv

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp
  GooseGlobalGS.gooseInvGS netShaExts_has netShaExts_hasSha256 netShaExts_hasClock

section link
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF] [SwiftHyps netDistGF] [SwiftBufioDeps netDistGF] [SwiftNetDeps netDistGF] [SwCounts]
variable [replica.defs.Assumptions]

theorem replica.defs.wp_NewBeTheLeaderReply : replica.defs.NewBeTheLeaderReply.spec :=
  replica.defs.NewBeTheLeaderReply.wp_proof

end link

end Perennial.github_com.imdea_software.swiftpaxos
