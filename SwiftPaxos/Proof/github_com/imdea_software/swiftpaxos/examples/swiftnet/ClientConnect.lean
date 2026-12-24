/-
Ported from dsverify-lab examples/swiftpaxos/proof/Proof/swiftnet/ClientConnect.lean (lab master 915f964, run swift-n2nofast-1; notes/dsv-swiftpaxos.md).
-/
/-
`s.connect(c)` (`swiftnet.go`): client node `c`'s SwiftPaxos client (id `c + 1`), as main.go's
`runSingleClient` makes one, after a stagger over `len(s.d.Clients)`: `client.NewClientLog` for
the master at `host(m)`, `port(m)` (`m = s.d.Master.Addr`, the deployment's: `masterAddrPort`), the id set, `NewBufferClient`, `Connect`, and on success
`swift.NewClient(b, N)` with the configuration's `N` (the connected membership's size:
`sp.cfg_conf`), the node's claimed ghost and the registrations (stage 2); on failure
`Disconnect`. Every callee is used through its frozen spec (hypotheses), `host`/`port` of the
master's address through their instances (hypotheses: the adapter's `host`/`port` specs).
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.ClientNodeShare
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.master.Addr
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.host
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.port
public import Perennial.Proof.time
public import Proof.math.rand.IntnPos

@[expose] public section

noncomputable section

namespace Perennial.github_com.imdea_software.swiftpaxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Dsv

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp netShaExts_has netShaExts_hasSha256 netShaExts_hasClock

namespace cnode

section laws
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF]
variable [SwCfg]

/-- A connected client's view of the configuration (an unfold of `client.connected`). -/
theorem connected_cfg (b : Loc) (γ : sp.Names) (γc γm : GName) (cid : w32) (N : Nat) :
    client.connected b γ γc γm cid N ⊢
      client.connected b γ γc γm cid N ∗ ∃ fr l, sp.cfg γc γm N fr l := by
  refine (client.connected_unfold b γ γc γm cid N).1.trans ?_
  iintro ⟨%bv, %v, %l, %fr, %srvs, %rds, %wrs, Hb, Hv, Hlg, #Hcfg, H⟩
  isplitl [Hb Hv Hlg H]
  · iapply (client.connected_unfold b γ γc γm cid N).2
    iexists bv, v, l, fr, srvs, rds, wrs
    iframe Hb Hv Hlg Hcfg H
  · iexists fr, l
    iexact Hcfg

/-- A ready client's buffer client is not nil (an unfold of `client.ready`). -/
theorem ready_ne_null (b : Loc) (γ : sp.Names) (γc γm γl : GName) (cid : w32) (s : Nat) :
    client.ready b γ γc γm γl cid s ⊢ client.ready b γ γc γm γl cid s ∗ ⌜b ≠ null⌝ := by
  have h : client.ready b γ γc γm γl cid s ⊢ ⌜b ≠ null⌝ := by
    refine (client.ready_unfold b γ γc γm γl cid s).1.trans ?_
    iintro ⟨%bv, %cl, %N, %γch, %γd, #Hb, -⟩
    iapply typedPointsto_not_null $$ Hb
  refine (BI.and_intro .rfl h).trans ?_
  iintro ⟨H, %Hb⟩
  iframe H
  ipureintro; exact Hb

end laws

section proof
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF] [SwiftHyps netDistGF] [SwiftBufioDeps netDistGF] [SwiftNetDeps netDistGF]
variable [net.Assumptions] [net.rpc.Assumptions] [client.Assumptions]
variable [examples.swiftnet.Assumptions] [swift.Assumptions] [log.Assumptions] [net.http.Assumptions]
variable [RpcHttpAddr netDistGF] [H : RpcHttpHyp netDistGF]

set_option goose.wp.extras true

/-- The master's address from its host and port (`host(m)`, `port(m)`), as `Connect` takes it. -/
theorem masterAddrPort [SwCfg] :
    sp.addrPort (swiftpaxos_dist.hostOf masterAddr) (W64 (swiftpaxos_dist.portNat masterAddr : Int)) =
      masterAddr := by
  have hle := (swiftpaxos_dist.portNat_le masterAddr_ok).2
  have ht : (W64 (swiftpaxos_dist.portNat masterAddr : Int)).toNat = swiftpaxos_dist.portNat masterAddr := by
    simp only [BitVec.toNat_ofInt]; omega
  rw [master.addrPort_eq, ht]
  have hs := (swiftpaxos_dist.addrOk_shape masterAddr_ok).1
  conv => rhs; rw [hs]
  simp

theorem Sys.connect.wp_proof [SwCfg] (γ : SwiftNames netDistGF) (c : Nat) (hc : c < nClients)
    (wp_host : examples.swiftnet.host.spec (GF := netDistGF))
    (wp_port : examples.swiftnet.port.spec (GF := netDistGF))
    (wp_NewClientLog : client.NewClientLog.spec)
    (wp_NewBufferClient : client.NewBufferClient.spec)
    (wp_Connect : client.BufferClient.Connect.spec)
    (wp_Disconnect : client.BufferClient.Disconnect.spec)
    (wp_NewClient : swift.NewClient.spec) :
    Sys.connect.spec γ c := fun s => by
  wp_start as ⟨#Hs, Hb, Hseq⟩
  iunfold isSysL at Hs
  icases Hs with ⟨%conf, %v, #Hd, #Hrepr, #Hconf, #Hconfis, %Hn, #Hmu, -, #Henv, #Hgok, #Hreg⟩
  ihave %Hlens := swiftpaxos_dist.deployRepr_lens $$ Hrepr
  ihave %Hm := swiftpaxos_dist.deployRepr_master $$ Hrepr
  have hnc := nClients_bounds
  have hc8 : c < 130 := by omega
  have hlen := len_le Hlens.2.2.1 Hlens.2.2.2 hnc.2
  ihave Hdd := typedPointsto_split _ _ _ $$ Hd
  simp only [TypedPointsto.typedPointstoDef]
  icases Hdd with ⟨#HdM, #HdR, #HdC, -⟩
  ihave HdMM := typedPointsto_split _ _ _ $$ HdM
  simp only [TypedPointsto.typedPointstoDef]
  icases HdMM with ⟨#HmA, #HmC, -⟩
  ihave #Hrand : isPkgInit (PROP := IProp netDistGF) pkg_id.math.rand $$ []
  · iPkgInit
  wp_auto
  wp_apply (_root_.Perennial.math.rand.wp_Intn_pos (GF := netDistGF)) _ (by word) as %w0 -
  wp_apply time.wp_Sleep
  rw [Hm.1]
  wp_apply wp_host
  wp_apply wp_port masterAddr masterAddr_ok
  ihave %Hlgnn := typedPointsto_not_null $$ «$a6»
  imod (typedPointsto_dfractional _ _).dfractional_persist $$ «$a6» with #Hlg
  wp_apply wp_NewClientLog [] _ _ false «$a6_ptr» $$ [] as %cl ⟨%cid0, Hfresh⟩
  · iunfold dlog.quiet
    iframe Hlg
    ipureintro; exact Hlgnn
  have hcid : W32 (uint.Z (W64 (c : Int))) + W32 1 = cidOf c := by
    unfold cidOf; word
  rw [hcid]
  ihave ⟨%v, Hcl, Hback⟩ := client.fresh_setId cl cid0 (cidOf c) _ _ $$ Hfresh
  wp_auto
  ihave Hfresh := Hback $$ Hcl
  wp_apply wp_NewBufferClient cl (cidOf c) _ _ (W64 8) $$ [Hfresh] as %b Hbuf
  · iframe Hfresh
    ipureintro; constructor <;> decide
  iunfold nodeEnv at Henv
  icases Henv with ⟨#Hmaster, #Hrpcs, %HSS, #HcodecSet, #HcodecOk, #Hprotos, #Hinv, #Hpool⟩
  ihave ⟨Hbuf, %cl0, #Hcl0⟩ := client.bufFresh_client _ _ _ _ $$ Hbuf
  wp_auto
  wp_apply wp_Connect b cl0 (cidOf c) _ _ γ.W γ.sp γ.conf γ.mem γ.lin $$ [Hbuf]
    as %err Herr
  · iframe Hbuf Hcl0 Hmaster HcodecSet HcodecOk Hprotos Hinv
    ipureintro
    refine ⟨masterAddrPort, ?_⟩
    rw [HSS]; unfold services
    rw [ite_eq_left ⟨lisAcceptsB_iff.2 masterLis_master, rfl⟩]
  icases Herr with (⟨%Herr, %N, Hconn⟩ | ⟨%Herr, Hfailed⟩)
  · subst Herr
    wp_auto
    ihave ⟨Hconn, %fr, %l, #Hcfg⟩ := connected_cfg $$ Hconn
    iunfold swiftpaxos.conf.is at Hconfis
    ihave %HN := sp.cfg_conf (γc := γ.conf) (γm := γ.mem) N fr l conf $$ [Hcfg Hconfis]
    · iframe Hcfg; iexact Hconfis
    obtain ⟨HN, -⟩ := HN
    subst HN
    ihave Hc2 := Hconf
    iStructNamed Hc2
    wp_auto
    unfold confV
    wp_apply wp_NewClient b γ.sp γ.conf γ.mem γ.lin (cidOf c) conf.n $$ [Hconn Hseq] as %cl' Hready
    · rw [cidOf_pnode c hc8]
      iframe
      iframe Hinv Hgok Hreg Hpool
    ihave ⟨Hready, %Hbnn⟩ := ready_ne_null $$ Hready
    iapply HΦ
    simp only [↓reduceIte]
    iexists b
    iframe
    ipureintro; exact Hbnn
  · obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl Herr
      | ok ei => exact ⟨ei, rfl⟩
    wp_auto
    wp_apply wp_Disconnect b cl0 $$ [Hfailed]
    · iframe Hfailed Hcl0
    iapply HΦ
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe

end proof

end cnode

end Perennial.github_com.imdea_software.swiftpaxos
