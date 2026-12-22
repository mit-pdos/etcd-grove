/-
The server machines' entry points (`epaxosnet.go`; until 2026-12-01 the kit's `Server(id)` and the
two branches of its `serve`, `ServerProof.lean` and `ServeReplica.lean`):

* `Master(d)` (`Master.spec`): `WellFormed(d)` (true: `EpCfg.cfgWF`), `Register()` (the driver's
  codec), `port(d.Master)` (`masterPort`), `nodeConfig(1, p)`, `master.New(len(d.Replicas), p, …)`
  (five replicas), `Run`;
* `Replica(d, i)` (`Replica.spec`, replica node `k = i + 2`): `WellFormed(d)`, the index check (false:
  five replicas), `Register()`, `host(a)`, `port(a)` of its address `a = d.Replicas[i]` (`replicaIp k`,
  `portOf k`), `nodeConfig(i + 2, p)`, `register` with the master at `d.Master` (node `k`'s token for
  replica id `j`'s token and start resources), `epaxos.New` (the replica handle), `rpc.Register(rep)`
  (`replicaRcv.spec`: the `"Replica"` service on `DefaultServer`), `rpc.HandleHTTP()`
  (`DefaultServeMux` routes the rpc path to it at `rpcAddrOf k`, the one address of `W` it serves,
  whose only service is `"Replica"`: `rpcSS_only`), `net.Listen` at `RPCAddr(a)` = `rpcAddrOf k` (the
  right to listen from `rpcLisP`'s `lisProto`), `http.Serve`.

Each takes its callees' specs.
-/
module

public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Master
public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Replica
public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.WellFormed
public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.host
public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.port
public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.RPCAddr

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net
open github_com.imdea_software.swiftpaxos_epaxos.netrpcw

namespace github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

open github_com.imdea_software.swiftpaxos_epaxos

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EpCfg]
variable [sem : go.Semantics]
variable [net.rpc.Assumptions] [π : NetProtoGS]
variable [examples.epaxosnet.Assumptions] [master.Assumptions] [epaxos.Assumptions]
variable [log.Assumptions] [net.http.Assumptions]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- The deployment's replicas slice has `N` elements. -/
theorem replicas_len (v : examples.epaxosnet.Deployment)
    (h : EpCfg.cfgD.nr = sint.nat v.Replicas'.len ∧ 0 ≤ sint.Z v.Replicas'.len) :
    v.Replicas'.len = W64 (model.nR : Int) := by
  have := cfg_nr
  have := model.nR_le
  simp only [epaxos_dist.Deployment.nr] at h
  word

set_option goose.wp.extras true in
theorem Master.wp_proof [RpcHttpAddr GF] [RpcHttpHyp GF]
    (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_port : port.spec (GF := GF) (hG := hG))
    (wp_SetCodec : net.rpc.SetCodec.spec (GF := GF) (hG := hG))
    (wp_nodeConfig : nodeConfig.spec (GF := GF) (hG := hG))
    (wp_New : master.New.specM (GF := GF))
    (wp_Run : ∀ γ W, Master.Run.specM (GF := GF) γ W) :
    Master.spec (GF := GF) (hG := hG) := by
  intro γ W v
  wp_start as ⟨#Hrepr, Hcf, Hmux, Hds, Htok, #Hsrv, #Hde, %Hb, Hres⟩
  ihave %Hlens := epaxos_dist.deployRepr_lens v _ $$ Hrepr
  ihave %Hm := epaxos_dist.deployRepr_master v _ $$ Hrepr
  have hlen := replicas_len v ⟨Hlens.1, Hlens.2.1⟩
  try wp_auto
  wp_apply wp_WellFormed v EpCfg.cfgD $$ [Hrepr]
  · iframe #
  rw [decide_eq_true EpCfg.cfgWF]
  try wp_auto
  wp_apply (Register.wp_proof wp_SetCodec) $$ [$Hcf] as #Hcs
  rw [Hm]
  wp_apply (wp_port EpCfg.cfgD.master masterAddr_ok)
  rw [show (W64 (epaxos_dist.portNat EpCfg.cfgD.master : Int)) = masterPort from rfl]
  try wp_auto
  wp_apply wp_nodeConfig as %cfg ⟨%c, Hcfg, -, %Hc⟩
  rw [hlen]
  ipersist Hcfg
  ipersist «$a3»
  ihave #Hmpkg : isPkgInit (PROP := IProp GF)
    pkg_id.github_com.imdea_software.swiftpaxos_epaxos.master $$ []
  · iPkgInit
  wp_apply wp_New cfg «$a3_ptr» c $$ [$Hmpkg $Hcfg] as %m Hm
  · isplitr
    · ipureintro; exact Hc.2.2.2
    iexact «$a3»
  ihave #Hhttp : isPkgInit (PROP := IProp GF) pkg_id.net.http $$ []
  · iPkgInit
  ihave #Hrpc : isPkgInit (PROP := IProp GF) pkg_id.net.rpc $$ []
  · iPkgInit
  unfold serverRes
  icases Hres with ⟨%HSS, Hmr⟩
  rw [if_pos rfl]
  unfold masterRes hsReq hsAns
  icases Hmr with ⟨HlU, #Hml, #Hrr, -⟩
  wp_apply wp_Run γ W m cfg «$a3_ptr» $$ [$Hmpkg $Hhttp $Hm $HlU $Hmux $Hds $Htok $Hsrv $Hde]
  · isplitr
    · ipureintro; exact HSS
    isplitr
    · iexact Hml
    isplitr
    · unfold replicaRpcs; iexact Hrr
    isplitr
    · unfold rpcReady; iframe #
    ipureintro; exact Hb
  iapply HΦ; itrivial

theorem w64_small_uint (i : Nat) (h : i < 8) : uint.Z (W64 (i : Int)) = i := by word
theorem w64_small_sint (i : Nat) (h : i < 8) : sint.Z (W64 (i : Int)) = i := by word

set_option goose.wp.extras true in
theorem Replica.wp_proof [RpcHttpAddr GF] [RpcHttpHyp GF]
    (isRep : EpNames → Nat → Loc → IProp GF)
    (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_SetCodec : net.rpc.SetCodec.spec (GF := GF) (hG := hG))
    (wp_nodeConfig : nodeConfig.spec (GF := GF) (hG := hG))
    (wp_host : host.spec (GF := GF) (hG := hG))
    (wp_port : port.spec (GF := GF) (hG := hG))
    (wp_RPCAddr : RPCAddr.spec (GF := GF) (hG := hG))
    (wp_register : register.spec (GF := GF) (hG := hG))
    (wp_New : EpaxosNewSpecEp isRep)
    (rcv : ∀ γ i, replicaRcv.spec (isRep γ i))
    (wp_Listen : net.Listen.spec (GF := GF) (hG := hG)) :
    Replica.spec (GF := GF) (hG := hG) := by
  intro γ W i v hi
  have hk : i + 2 ∈ replicaNodes := mem_replicaNodes.2 ⟨by omega, by omega⟩
  wp_start as ⟨#Hrepr, Hcf, Hmux, Hds0, Htok, #Hsrv, #Hde, %Hb, Hres⟩
  ihave %Hlens := epaxos_dist.deployRepr_lens v _ $$ Hrepr
  ihave %Hm := epaxos_dist.deployRepr_master v _ $$ Hrepr
  have hlen := replicas_len v ⟨Hlens.1, Hlens.2.1⟩
  ihave #Hrepr' := Hrepr
  iunfold epaxos_dist.deployRepr at Hrepr'
  icases Hrepr' with ⟨-, #Hreps, -⟩
  unfold serverRes
  icases Hres with ⟨%HSS, Hres⟩
  rw [if_neg (by omega)]
  unfold replicaRes hsReq hsAns
  icases Hres with ⟨Hnt, #Hrx, #Hci, #Hma, #Hlis, -⟩
  try wp_auto
  wp_apply wp_WellFormed v EpCfg.cfgD $$ [Hrepr]
  · iframe #
  rw [decide_eq_true EpCfg.cfgWF]
  try wp_auto
  -- the index check: five replicas
  have hi7 : i < 8 := by have := model.nR_le; omega
  have hidx : ¬ (uint.Z v.Replicas'.len ≤ uint.Z (W64 (i : Int))) := by
    rw [hlen, uintZ_nR, w64_small_uint i hi7]; omega
  rw [decide_eq_false hidx]
  try wp_auto
  wp_apply (Register.wp_proof wp_SetCodec) $$ [$Hcf] as #Hcs
  try wp_auto
  -- the replica's address
  have hpg := peerAddrOf_get hk
  rw [show i + 2 - 2 = i by omega] at hpg
  have hsi : sint.Z (W64 (i : Int)) = i := w64_small_sint i hi7
  have h0 : 0 ≤ sint.Z (W64 (i : Int)) := by rw [hsi]; omega
  have hc : sint.Z (W64 (i : Int)) < sint.Z v.Replicas'.len := by
    rw [hlen, sintZ_nR, hsi]; omega
  simp only [h0, hc, _root_.and_self, ↓reduceIte]
  wp_apply (wp_load_slice_index v.Replicas' (sint.Z (W64 (i : Int))) EpCfg.cfgD.replicas DFrac.discard
    (peerAddrOf (i + 2)) (by rw [hsi]; omega)) $$ [] as -
  · iframe #; ipureintro; rw [hsi]; exact hpg
  try wp_auto
  wp_apply wp_host
  rw [epaxos_dist.hostB_addrOk (peerAddrOf_ok hk), show epaxos_dist.hostOf (peerAddrOf (i + 2)) =
    replicaIp (i + 2) from rfl]
  try wp_auto
  wp_apply (wp_port _ (peerAddrOf_ok hk))
  rw [show (W64 (epaxos_dist.portNat (peerAddrOf (i + 2)) : Int)) = portOf (i + 2) from rfl]
  try wp_auto
  wp_apply wp_nodeConfig as %cfg ⟨%c, Hcfg, Hprx, %Hc⟩
  try wp_auto
  rw [Hm, show EpCfg.cfgD.master = masterAddr from rfl]
  ihave #Hrpc : isPkgInit (PROP := IProp GF) pkg_id.net.rpc $$ []
  · iPkgInit
  ihave #Hce : net.rpc.cliEnv $$ []
  · unfold net.rpc.srvEnv; icases Hsrv with ⟨H, -⟩; iexact H
  wp_apply (wp_register γ W (i + 2) hk (HSS ▸ rpcSS_master γ)) $$ [$Hnt]
    as %rid %nl ⟨%L, #Hlf, HL, %HLk, Hid, Hst⟩
  · iframe #
    isplitr
    · unfold rpcReady; iframe #
    ipureintro; exact Hb.2
  try wp_auto
  have hN := wp_New γ (i + 2) (uint.nat rid) L nl cfg «$a10_ptr» c
  rw [show (W64 ((uint.nat rid : Nat) : Int)) = rid from by word] at hN
  rw [hlen, show BitVec.sdiv (W64 (model.nR : Int) - W64 1) (W64 2) = W64 (model.fR : Int) by
    rcases (show model.fR = 2 ∨ model.fR = 3 by have := model.fR_ge; have := model.fR_le; omega)
      with h | h <;> rw [model.nR_eq, h] <;> decide]
  ihave #Hep : isPkgInit (PROP := IProp GF)
    pkg_id.github_com.imdea_software.swiftpaxos_epaxos.epaxos $$ []
  · iPkgInit
  unfold repStart
  icases Hst with ⟨Hfw, Hes⟩
  wp_apply hN $$ [$Hep $Hid $Hfw $Hes $Hlf $HL $Hci $Hcfg $Hprx $«$a10»] as %r ⟨Hr, %Hnn⟩
  · ipureintro
    exact ⟨⟨hk, HLk⟩, Hc.2.2.2, Hc.2.2.1⟩
  ihave Hrc := rcv γ (uint.nat rid) r $$ [$Hr]
  · iframe #; ipureintro; exact Hnn
  unfold defaultSrvFresh
  icases Hds0 with ⟨%γs, %γf, #Hds, Hsown⟩
  wp_apply (RpcHttpHyp.Register_spec γs γf ∅ epCodec (ptrIface epaxos.Replica.ty r) replicaSvc
      go!"Replica" (W8 82) _ rfl ⟨by decide, by decide⟩) $$ [$Hds $Hsown $Hcs $Hrc]
    as %e ⟨%He, #Hsr, -⟩
  · ipureintro; simp [GMap.mem_iff]
  subst He
  try wp_auto
  ihave #Hss : (□ ∀ a, ⌜addrOk a = true ∧ lisAccepts (rpcAddrOf (i + 2)) a⌝ →
      net.rpc.srvServes γs epCodec W a ∗ ⌜W.hs a ≠ [] ∧ W.hsAns a = net.rpc.connectAns⌝ :
      IProp GF) $$ []
  · iintro !> %a %ha
    isplitr
    · have ha' := (lisAccepts_rpcAddrOf hk a).1 ha.2
      subst ha'
      unfold net.rpc.srvServes
      iintro !> %svc %S %hS
      rw [HSS] at hS
      rcases rpcSS_only γ _ svc S hS with ⟨hm, -, -⟩ | ⟨-, rfl, rfl⟩
      · have := masterAddr_not_replicaRpc (hm ▸ rpcAddrOf_mem hk)
        contradiction
      · iframe Hsr; iapply replicaSvc_errOk
    · iapply rpcLisP_hs W (rpcAddrOf (i + 2)) a ha $$ Hlis
  ihave #Hdsa := net.rpc.defaultServerO_any γs γf $$ Hds
  ihave #Hde' := Hde
  iunfold dialEnv at Hde'
  icases Hde' with ⟨#Hhe, #Hcon⟩
  ihave #Hhttp : isPkgInit (PROP := IProp GF) pkg_id.net.http $$ []
  · iPkgInit
  wp_apply (RpcHttpHyp.HandleHTTP_spec γs epCodec W
      (fun a => addrOk a = true ∧ lisAccepts (rpcAddrOf (i + 2)) a) [] (by simp) (by simp))
    $$ [$Hhttp $Hmux $Hdsa $Hss $Hsrv $Hcs $Hcon] as ⟨-, #Hmh⟩
  · ipureintro; exact Hb.1
  try wp_auto
  wp_apply (wp_RPCAddr _ (peerAddrOf_ok hk))
  rw [← rpcAddrOf_eq_dist hk]
  try wp_auto
  ihave #HnetPk : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
  · solve_pkg_init
  wp_apply (wp_Listen go!"tcp" net.tcpNet_tcp (rpcAddrOf (i + 2))) as %lv %err Hl
  · (try iframe HnetPk)
    isplitr
    · ipureintro; exact rpcAddrOf_listenOk hk
    iapply RpcHttpAddr.rpcLisP_lis
    iexact Hlis
  icases Hl with (⟨%He, %l, Hli, Hnl, #Hon⟩ | ⟨%x, -, #Hre⟩)
  rotate_left
  · ihave %Hne := net.resErr_netErr $$ Hre
    have hne := net.netErr_ne_nil (Hne.2 (by simp))
    rcases err with ei | _
    · try wp_auto
      iapply HΦ; itrivial
    · exact absurd rfl hne
  subst He
  try wp_auto
  iapply fupd_wp
  imod (lisInv_alloc ⊤ _ l (rpcAddrOf (i + 2)) true) $$ Hnl with #Hli2
  imodintro
  ihave #Hlisn := RpcHttpAddr.rpcLisP_net W (rpcAddrOf (i + 2)) _ _ $$ Hlis
  wp_apply (RpcHttpHyp.Serve_spec W (rpcAddrOf (i + 2)) net.rpc.defaultRPCPath lv l
      net.rpc.litPattern_rpc net.rpc.defaultRPCPath_short)
    $$ [$Hhttp $Hhe $Hlisn $Hmh $Hli $Hon $Hli2 $Htok] as %e2 -
  · ipureintro; exact Hb.1
  try wp_auto
  iapply HΦ; itrivial

end proof

end github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

end Perennial
