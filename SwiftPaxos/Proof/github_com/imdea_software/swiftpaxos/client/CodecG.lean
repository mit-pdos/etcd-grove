/-
Ported from dsverify-lab examples/swiftpaxos/proof/Proof/client/CodecG.lean (lab master 915f964, run swift-n2nofast-1; notes/dsv-swiftpaxos.md).
-/
/-
The client's frozen `Connect`/`Disconnect` statements over a codec `C` (decision D6,
HUB-REQUEST 2; Proof/swiftnet/KitLike.lean): the frozen texts with the section's codec `C` in
place of the kit's `kitCodec` (their rpc client, `net.rpc.isClient`, and `kitCodecOk` depend on
it). At `C := kitCodec` they are the frozen statements (`failed_of_G`); the link uses them at
`examples.swiftnet.kitCodecC`, whose `kitCodecOk` holds.
-/
module

public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.client.BufferClient__Connect
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.Hyps
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.lib.RpcHttpHyps
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.client.BufferClient__Disconnect
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.KitLike

@[expose] public section

noncomputable section

namespace Perennial.github_com.imdea_software.swiftpaxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Dsv

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp
  GooseGlobalGS.gooseInvGS netShaExts_has netShaExts_hasSha256 netShaExts_hasClock

namespace client

section failed
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF] [SwCfg]
variable [net.Assumptions] [net.rpc.Assumptions]
variable [C : net.rpc.RpcCodec netDistGF]

/-- `client.failed` (Spec/client/Defs.lean) over the codec `C`. -/
def failedG (b : Loc) : IProp netDistGF :=
  iprop(∃ (bv : client.BufferClient) (v : client.Client), b ↦□ bv ∗ bv.Client' ↦ v ∗
    dlog.quiet v.Logger' ∗ ⌜bv.Client' ≠ null⌝ ∗
    (⌜v.master' = null⌝ ∨ ∃ (W : net.rpc.RpcWorld netDistGF) (a : GoString),
      net.rpc.isClient v.master' W a) ∗
    ∃ srvs : List GoInterface, v.servers' ↦* srvs ∗
      [∗list] s ∈ srvs, ⌜s = interface.nil⌝ ∨ ∃ c side, net.rpc.connIface s c side)

theorem failedG_unfold (b : Loc) :
    failedG b ⊣⊢ iprop(∃ (bv : client.BufferClient) (v : client.Client), b ↦□ bv ∗ bv.Client' ↦ v ∗
    dlog.quiet v.Logger' ∗ ⌜bv.Client' ≠ null⌝ ∗
    (⌜v.master' = null⌝ ∨ ∃ (W : net.rpc.RpcWorld netDistGF) (a : GoString),
      net.rpc.isClient v.master' W a) ∗
    ∃ srvs : List GoInterface, v.servers' ↦* srvs ∗
      [∗list] s ∈ srvs, ⌜s = interface.nil⌝ ∨ ∃ c side, net.rpc.connIface s c side) := by
  unfold failedG; exact .rfl

end failed

/-- At the kit's codec, `failedG` is the frozen `failed`. -/
theorem failed_of_G [go_gctx : GoGlobalContext] [hG : HeapGS HasLC.hasLC netDistGF]
    [sem : go.Semantics] [SwiftNetPkgState netDistGF] [SwCfg] [net.Assumptions]
    [net.rpc.Assumptions]
    (b : Loc) : failedG b ⊣⊢ client.failed b := by
  exact (failedG_unfold b).trans (failed_unfold b).symm

end client

section spec
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF] [SwiftHyps netDistGF] [SwiftBufioDeps netDistGF] [SwiftNetDeps netDistGF] [SwCfg]
variable [net.Assumptions] [net.rpc.Assumptions]
variable [client.Assumptions] [examples.swiftnet.Assumptions]
variable [log.Assumptions] [net.http.Assumptions] [RpcHttpAddr netDistGF] [RpcHttpHyp netDistGF]
variable [C : net.rpc.RpcCodec netDistGF]

/-- The frozen `client.BufferClient.Connect.spec` over the codec `C`. -/
abbrev client.BufferClient.Connect.specG : Prop :=
  ∀ (b c : Loc) (cid : w32) (maddr : GoString) (mport : w64) (W : net.rpc.RpcWorld netDistGF)
    (γ : sp.Names) (γc γm γl : GName),
  {{ isPkgInit (PROP := IProp netDistGF) pkg_id.github_com.imdea_software.swiftpaxos.client ∗
      b.[client.BufferClient, go!"Client"] ↦□ c ∗ client.bufFresh b cid maddr mport ∗ ⌜sp.addrPort maddr mport = masterAddr⌝ ∗
      rpcHttp W masterAddr ∗ ⌜W.SS masterAddr go!"Master" = some (withErr (sp.masterSpec γc γm))⌝ ∗
      net.rpc.codecSet net.rpc.RpcCodec.spec ∗ net.rpc.kitCodecOk ∗
      ([∗list] a ∈ replicaAddrs, addrProto a (sp.inP γ γc γm) (sp.outQ γ γc γm)) ∗
      sp.inv γ γc γm γl }}
    (App (Val (c @!! go.GoType.PointerType client.Client.ty @!! go!"Connect")) (Val #()))
  {{ (err : GoInterface), RET #err;
      (⌜err = interface.nil⌝ ∗ ∃ N : Nat, client.connected b γ γc γm cid N) ∨
      (⌜err ≠ interface.nil⌝ ∗ client.failedG b) }}

end spec

section frozen
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF] [SwiftHyps netDistGF] [SwiftBufioDeps netDistGF] [SwiftNetDeps netDistGF] [SwCfg]
variable [net.Assumptions] [net.rpc.Assumptions]
variable [client.Assumptions] [examples.swiftnet.Assumptions]
variable [log.Assumptions] [net.http.Assumptions] [RpcHttpAddr netDistGF] [RpcHttpHyp netDistGF]

/-- The frozen `Connect` statement from its form at `kitCodec`. -/
theorem client.BufferClient.Connect.spec_of_G
    (h : client.BufferClient.Connect.specG) :
    client.BufferClient.Connect.spec (hG := hG) := by
  intro b c cid maddr mport W γ γc γm γl
  iintro %Φ Hpre HΦ
  iapply h b c cid maddr mport W γ γc γm γl $$ Hpre
  iintro !> %err Hpost
  iapply HΦ
  icases Hpost with (Hok | ⟨%Herr, Hf⟩)
  · ileft; iexact Hok
  · iright
    isplitr
    · ipureintro; exact Herr
    iapply (client.failed_of_G b).1 $$ Hf

end frozen

section disconnect
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF] [SwiftHyps netDistGF] [SwiftBufioDeps netDistGF] [SwiftNetDeps netDistGF] [SwCfg]
variable [net.Assumptions] [net.rpc.Assumptions]
variable [client.Assumptions]
variable [C : net.rpc.RpcCodec netDistGF]

/-- The frozen `client.BufferClient.Disconnect.spec` over the codec `C`. -/
abbrev client.BufferClient.Disconnect.specG : Prop :=
  ∀ (b c : Loc),
  {{ isPkgInit (PROP := IProp netDistGF) pkg_id.github_com.imdea_software.swiftpaxos.client ∗
      b.[client.BufferClient, go!"Client"] ↦□ c ∗ client.failedG b }}
    (App (Val (c @!! go.GoType.PointerType client.Client.ty @!! go!"Disconnect"))
      (Val #()))
  {{ RET #(); True }}

end disconnect

section disconnectFrozen
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF] [SwiftHyps netDistGF] [SwiftBufioDeps netDistGF] [SwiftNetDeps netDistGF] [SwCfg]
variable [net.Assumptions] [net.rpc.Assumptions]
variable [client.Assumptions]

/-- The frozen `Disconnect` statement from its form at `kitCodec`. -/
theorem client.BufferClient.Disconnect.spec_of_G
    (h : client.BufferClient.Disconnect.specG) :
    client.BufferClient.Disconnect.spec (hG := hG) := by
  intro b c
  iintro %Φ ⟨Hpkg, Hc, Hf⟩ HΦ
  iapply h b c $$ [Hpkg Hc Hf] HΦ
  iframe Hpkg Hc
  iapply (client.failed_of_G b).2 $$ Hf

end disconnectFrozen

end Perennial.github_com.imdea_software.swiftpaxos
