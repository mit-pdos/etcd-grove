/-
Ported from dsverify-lab examples/swiftpaxos/proof/Proof/client/BufferClient__RegisterReply.lean (lab master 915f964, run swift-n2nofast-1; notes/dsv-swiftpaxos.md).
-/
/-
`RegisterReply(val, seqnum)` (the handler's hand-off to `Write`/`Read`): a decided result of the
client's command `seqnum` (non-negative), with its delivery token, sent on `Reply` as `replyPI`.
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.client.Defs
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.Hyps
public import Perennial.Proof.time
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.client.BufferClient__RegisterReplyDefs

@[expose] public section

noncomputable section

namespace Perennial.github_com.imdea_software.swiftpaxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Dsv

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp
  GooseGlobalGS.gooseInvGS netShaExts_has netShaExts_hasSha256 netShaExts_hasClock

section proof
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF] [SwiftHyps netDistGF] [SwiftBufioDeps netDistGF] [SwiftNetDeps netDistGF] [SwCfg]
variable [client.Assumptions] [time.Assumptions]

theorem client.BufferClient.RegisterReply.wp_proof :
    client.BufferClient.RegisterReply.specI (hG := hG) := by
  intro b bv γ cid γd γch vsl bs seq
  wp_start as ⟨#Hb, #Hbag, #Hv, #Hdone, Htok, %Hseq⟩
  imod machineClockLb_min with #Hmclk
  ihave #Hbf := Hb
  iStructNamed Hbf
  wp_auto
  wp_apply (time.wp_Now _) $$ [$Hmclk $Hpkg] as %tm -
  ipersist «$v»
  wp_apply wp_bag_send γch bv.Reply' «$v_ptr» (client.replyP γ cid γd) $$ [Htok]
  · iframe #
    iapply (client.replyP_unfold _ _ _ _).2
    iexists _, bs, seq.toNat
    iframe «$v» Hv
    have hn : seq.toNat < 2 ^ 31 := by word
    isplitr
    · ipureintro
      refine ⟨?_, hn⟩
      dsimp only; word
    have hw : (⟨cid, W32 (seq.toNat : Int)⟩ : sp.CmdId) = ⟨cid, seq⟩ := by
      congr 1; word
    rw [hw]
    iframe #
    iframe
  iapply HΦ; itrivial

end proof

end Perennial.github_com.imdea_software.swiftpaxos
