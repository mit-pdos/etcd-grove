/-
The server machines (`swiftnet.go`'s `runMaster(d)`, `runReplica(d, i)`, and the entry points
`Master(d)`, `Replica(d, i)`), over the deployment (`SwCfg`; the lab's `Serve.lean`, redone over
remote and `RpcHttpHyp`, as dsv-epaxos's `ServerProof`/`ServeReplica`): wait for the configuration
(`awaitConf` at the machine's configuration address, in a goroutine, the first valid one over the
channel), register the codec, then run the master (at `d.Master.Addr`'s port), or (replica `i`)
register with the master, build the replica (`swift.New`), serve its rpc methods over HTTP at
`RPCAddr(d.Replicas[i].Addr)`, and idle. (Until B3b-os, 2026-12-01, the kit's `serve(id, addrs)`
over the literal addresses.)
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.ServeDefs
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.Deps
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.ServersSpecs
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.NodeConfig
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.master.Addr
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.Master
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.Replica
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.WellFormed
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.host
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.port
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.RPCAddr
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.master.New
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.master.Master__Run
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.swift.New
public import Perennial.Proof.time

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Dsv
open swiftpaxos_dist (hostOf portNat uint_portNat)

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp
  GooseGlobalGS.gooseInvGS netShaExts_has netShaExts_hasSha256

section laws
variable [GoGlobalContext] [G : GooseGlobalGS .hasLC netDistGF] [SwiftNetPkgState netDistGF] [SwCfg]

theorem dialP_fullX (γ : SwiftNames netDistGF) (cid : Nat) (bs : List w8)
    (hl : bs.length = confLen) :
    conf.dialP γ cid bs ⊢ ∃ c cs, conf.is γ c ∗ iprop(True) ∗
      ⌜bs = c.encodeC cs ∧ c.valid ∧ c.changesOk cs ∧ cs = []⌝ := by
  iintro H
  ihave ⟨%c, %cs, #Hc, %Hp⟩ := conf.dialP_full γ cid bs hl $$ H
  iexists c, cs
  iframe Hc
  isplitr
  · itrivial
  ipureintro; exact Hp

theorem srvAckQ_ok (γ : SwiftNames netDistGF) (i : Nat) (cid : Nat) :
    (if i = 0 then iprop(True) else sp.predReg γ.sp (sp.PNode.rep (i - 1))) ⊢
      srvAckQ γ i cid [confAck] := by
  unfold srvAckQ
  by_cases h : i = 0
  · simp only [h, ↓reduceIte]; unfold conf.ackQ; iintro -; ipureintro; exact List.prefix_refl _
  · simp only [h, ↓reduceIte]
    unfold conf.ackQP
    iintro #H
    isplitl []
    · ipureintro; exact List.prefix_refl _
    iright; iexact H

end laws

section proof
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics]
variable [SwiftNetPkgState netDistGF] [SwiftHyps netDistGF] [SwiftBufioDeps netDistGF] [SwiftNetDeps netDistGF] [examples.swiftnet.Assumptions]
variable [net.Assumptions] [net.rpc.Assumptions] [log.Assumptions]
  [net.http.Assumptions] [io.Assumptions] [client.Assumptions]
variable [RpcHttpAddr netDistGF] [H : RpcHttpHyp netDistGF] [SwCfg]

set_option goose.wp.extras true

local notation "swiftnetPkg" => pkg_id.github_com.imdea_software.swiftpaxos.examples.swiftnet

/-- What the configuration's future carries to server `i`: nothing for the master, replica
`i - 1`'s claimed ghost otherwise. -/
def srvR (γ : SwiftNames netDistGF) (i : Nat) : IProp netDistGF :=
  if i = 0 then iprop(True) else client.nodeGhostOk γ.sp (sp.PNode.rep (i - 1))

/-- `awaitConf(a, n, ch)` at server `i`'s configuration address `a`, for `n` replicas. -/
theorem wp_awaitConf_srv (wp_awaitConf : awaitConf.spec (hG := hG))
    (wp_claim : client.claimGhost.spec) (γ : SwiftNames netDistGF) (i : Nat)
    (a : GoString) (n : Nat) (hn : n < 2 ^ 64) (ch : Loc) (γf : FutureNames) :
    {{ isPkgInit (PROP := IProp netDistGF) swiftnetPkg ∗
        addrProto (Gg := hG.goose_globalGS) a (conf.dialP γ) (srvAckQ γ i) ∗
        (if i = 0 then iprop(True)
         else sp.inv γ.sp γ.conf γ.mem γ.lin ∗ sp.predTok γ.sp (sp.PNode.rep (i - 1)) ∗
           client.ghostFresh) ∗
        isFuture examples.swiftnet.msg γf ch ∗
        Fulfill γf (confMsg γ (fun c cs => cs = [] ∧ c.n = n) (srvR γ i)) }}
      (App (App (App (Val (@! examples.swiftnet.awaitConf)) (Val #a)) (Val #(W64 (n : Int))))
        (Val #ch))
    {{ RET #(); False }} := by
  iintro %Φ ⟨#Hpkg, #Hcp, Hpt, #Hfut, Hful⟩ HΦ
  iapply (wp_awaitConf γ a n ch γf (conf.dialP γ) (srvAckQ γ i) (fun _ cs => cs = [])
    iprop(if i = 0 then iprop(True)
     else iprop(sp.inv γ.sp γ.conf γ.mem γ.lin ∗ sp.predTok γ.sp (sp.PNode.rep (i - 1)) ∗
       client.ghostFresh))
    iprop(if i = 0 then iprop(True) else sp.predReg γ.sp (sp.PNode.rep (i - 1)))
    (srvR γ i) iprop(True)
    hn (conf.dialP_closed γ) (dialP_fullX γ) (srvAckQ_ok γ i) ?_) $$ [Hpt Hful] HΦ
  · iintro #Hk Hpre -
    unfold srvR
    by_cases h0 : i = 0
    · simp only [h0, ↓reduceIte]
      iintro !>
      isplitl []
      · iintro !>; itrivial
      itrivial
    · simp only [h0, ↓reduceIte]
      icases Hpre with ⟨#Hinv, Htok, Hfresh⟩
      ihave #Hcl : isPkgInit (PROP := IProp netDistGF)
          pkg_id.github_com.imdea_software.swiftpaxos.client $$ []
      · iPkgInit
      imod wp_claim γ.sp γ.conf γ.mem γ.lin (sp.PNode.rep (i - 1)) $$ Hcl Hinv Hfresh Htok
        with ⟨#Hreg, Hok⟩
      imodintro
      iframe Hok
      iexact Hreg
  · iframe Hpkg Hcp Hfut Hful Hpt

/-- An address the master's wildcard listener takes is no replica's net/rpc address (`WF`: the
master's port is its own). -/
theorem masterLis_not_rpc (a : GoString) (h : lisAccepts masterLis a) : a ∉ replicaRpcAddrs := by
  intro hm
  have hsw : a ∈ swAddrs := by simp [swAddrs, swStartAddrs, hm]
  have := masterLis_alone (swAddrs_sub hsw) h
  subst this
  exact masterAddr_not_sw hsw

theorem masterLisB_rpc (a : GoString) (hm : a ∈ replicaRpcAddrs) : lisAcceptsB masterLis a = false := by
  cases hb : lisAcceptsB masterLis a
  · rfl
  · exact absurd hm (masterLis_not_rpc a (lisAcceptsB_iff.1 hb))

theorem worldOk_of (γ : SwiftNames netDistGF) (W : net.rpc.RpcWorld netDistGF)
    (h : W.SS = services γ.conf γ.mem) : master.worldOk γ.conf γ.mem W := by
  refine ⟨fun a svc ha => ?_, fun a ha => ?_⟩
  · rw [h]; unfold services
    have hb : lisAcceptsB masterLis a = true := lisAcceptsB_iff.2 ha
    have hn := masterLis_not_rpc a ha
    by_cases hs : svc = go!"Master"
    · rw [if_pos ⟨hb, hs⟩, if_pos hs]
    · rw [if_neg (fun h' => hs h'.2), if_neg (fun h' => hn h'.1), if_neg hs]
  · rw [h]; unfold services
    rw [if_neg (by rw [masterLisB_rpc a ha]; simp), if_pos ⟨ha, rfl⟩]

/-- The replicas' rpc addresses over HTTP, from their exact listeners' protocols and a dialer's
boot state. -/
theorem srv_rpcHttp_all (W : net.rpc.RpcWorld netDistGF) :
    ∀ l : List GoString, (∀ a ∈ l, addrOk a = true) → cnode.cliBoot (hG := hG) ⊢
      ([∗list] a ∈ l, RpcHttpAddr.rpcLisP W a (connectReq defaultRPCPath) connectAns) -∗
      [∗list] a ∈ l, rpcHttp W a
  | [], _ => by iintro - -; iapply BigSepL.bigSepL_nil.2; itrivial
  | a :: l, hok => by
    iintro #Hb Hl
    icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨#Ha, Hl⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl []
    · iunfold cnode.cliBoot at Hb
      icases Hb with ⟨%Hrb, #Hce, #Hde⟩
      have ha : addrOk a = true := hok a (by simp)
      iunfold rpcHttp; iframe Hce Hde
      isplitr
      · ipureintro; exact Hrb
      iapply RpcHttpAddr.rpcLisP_addr W a _ _ a ha ((lisAccepts_addrOk ha).2 rfl) $$ Ha
    · iapply srv_rpcHttp_all W l (fun x hx => hok x (by simp [hx])) $$ Hb Hl

theorem ite_zero_entails {P Q : IProp netDistGF} : (if (0 : Nat) = 0 then P else Q) ⊢ P := by
  simp only [↓reduceIte]; iintro H; iexact H

theorem ite_succ_entails {P Q : IProp netDistGF} (i : Nat) : (if i + 1 = 0 then P else Q) ⊢ Q := by
  simp only [Nat.add_one_ne_zero, ↓reduceIte]; iintro H; iexact H

theorem role_succ (γ : SwiftNames netDistGF) (i : Nat) :
    (if i + 1 = 0 then mem.writer γ
     else iprop(sp.replicaStart γ.sp (i + 1 - 1) ∗ sp.predTok γ.sp (sp.PNode.rep (i + 1 - 1)))) ⊢
      sp.replicaStart γ.sp i ∗ sp.predTok γ.sp (sp.PNode.rep i) := by
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; iintro H; iexact H

theorem boot_succ (i : Nat) :
    (if i + 1 = 0 then iprop(True) else iprop(client.ghostFresh ∗ swift.mutGlobals)) ⊢
      client.ghostFresh ∗ swift.mutGlobals := by
  simp only [Nat.add_one_ne_zero, ↓reduceIte]; iintro H; iexact H

/-- A replica's address is accepted by its wildcard listener (`replicaLis`). -/
theorem srv_replicaLis_acc {k : Nat} {a : GoString} (h : replicaAddrs[k]? = some a) :
    replicaLis[k]? = some (wildOfAddr a) ∧ addrOk a = true ∧ lisAccepts (wildOfAddr a) a := by
  have hok := replicaAddrs_ok a (List.mem_of_getElem? h)
  refine ⟨by simp [replicaLis, List.getElem?_map, h], hok, ?_⟩
  exact (swiftpaxos_dist.lisAccepts_wild_iff (swiftpaxos_dist.wildPort_zero _) hok).2
    (swiftpaxos_dist.portOf_addrOk hok)

/-- Every replica address's protocols, from the replicas' wildcard listeners'. -/
theorem srv_lis_replicaAddrs (P Q : Proto netDistGF) :
    (□ [∗list] la ∈ replicaLis, lisProto la P Q) ⊢ [∗list] a ∈ replicaAddrs, addrProto a P Q :=
  BigSepL.bigSepL_intro (P := iprop(□ [∗list] la ∈ replicaLis, lisProto la P Q))
    (fun k a ha => by
      obtain ⟨hla, hok, hacc⟩ := srv_replicaLis_acc ha
      exact BI.intuitionistically_elim.trans
        ((BigSepL.bigSepL_lookup (Φ := fun _ la => lisProto la P Q) hla).trans
          (lisProto_addr _ a P Q hok hacc)))

theorem runMaster.wp_proof (γ : SwiftNames netDistGF)
    (wp_awaitConf : awaitConf.spec (hG := hG)) (wp_claim : client.claimGhost.spec)
    (wp_Register : cnode.Register.spec)
    (wp_port : examples.swiftnet.port.spec (GF := netDistGF) (hG := hG))
    (hMNew : master.New.spec) (hMRun : master.Master.Run.spec) :
    runMaster.spec γ := by
  intro v
  wp_start as ⟨#Hd, Hres⟩
  ihave %Hlens := swiftpaxos_dist.deployRepr_lens $$ Hd
  ihave %Hmst := swiftpaxos_dist.deployRepr_master $$ Hd
  have hnr := nReplicas_bounds
  have hrl : v.Replicas'.len = W64 (nReplicas : Int) := by
    have h1 : SwCfg.cfgD.replicas.length = (sint.Z v.Replicas'.len).toNat := Hlens.1
    have h2 : 0 ≤ sint.Z v.Replicas'.len := Hlens.2.1
    have h3 : SwCfg.cfgD.replicas.length ≤ 34 := hnr.2
    show v.Replicas'.len = W64 (SwCfg.cfgD.replicas.length : Int)
    rw [h1]; word
  iunfold serverRes at Hres
  icases Hres with ⟨Hsh, Hboot⟩
  iunfold serverShare at Hsh
  icases Hsh with ⟨-, Hrole, #Hcom⟩
  iunfold srvBoot at Hboot
  icases Hboot with ⟨Hcfr, #Hcb, %Hthr, #Hsrv, Hmux, Hds0, Htok, -⟩
  ihave #Henv := common_confEnv γ $$ Hcom
  iunfold confEnv at Henv
  icases Henv with ⟨#HconfP, -, -⟩
  ihave #Hcom' := Hcom
  iunfold common at Hcom'
  icases Hcom' with ⟨-, -, %HSS, #Hrpc, -⟩
  have hm0 : confAddrs[0]? = some v.Master'.Conf' := by rw [Hmst.2]; rfl
  ihave #Hcp := BigSepL.bigSepL_lookup
    (Φ := fun k a => addrProto a (conf.dialP γ) (srvAckQ γ k)) hm0 $$ HconfP
  wp_auto
  wp_apply (chan.wp_make2 (V := examples.swiftnet.msg) (W64 1)) as %chl %γch ⟨#Hch, %Hcap, Hoc⟩
  · ipureintro; decide
  iapply fupd_wp
  imod start_future (V := examples.swiftnet.msg) chl γch _ (Or.inr rfl) $$ Hch Hoc
    with ⟨%γf, #Hfut, Haw⟩
  imod future_alloc_promise γf chl
    (confMsg γ (fun c cs => cs = [] ∧ c.n = nReplicas) (srvR γ 0)) [] $$ Hfut Haw
    with ⟨Hful, Haw⟩
  imodintro
  try wp_auto
  rw [hrl]
  wp_apply wp_fork $$ [Hful]
  · wp_apply wp_awaitConf_srv wp_awaitConf wp_claim γ 0 _ nReplicas (by omega) chl γf
      $$ [$Hcp $Hfut $Hful]
    · simp only [↓reduceIte]; itrivial
    iintro %Hf; exact Hf.elim
  wp_apply (wp_future_await (t := examples.swiftnet.msg.ty) γf chl _) $$ [$Hfut $Haw]
    as %m %P %pre %post ⟨%Hpend, HP, -⟩
  have hP : P = confMsg γ (fun c cs => cs = [] ∧ c.n = nReplicas) (srvR γ 0) := by
    rcases pre with _ | ⟨x, r⟩
    · exact (List.cons.inj Hpend).1.symm
    · have h := congrArg List.length Hpend
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
  subst hP
  iunfold confMsg at HP
  icases HP with ⟨%c, %cs, #Hc, %Hv, -, -⟩
  obtain ⟨Hcv, -, ⟨-, hcn⟩, Hvc⟩ := Hv
  rw [Hvc]
  wp_apply wp_Register $$ [$Hcfr] as #Hcs
  wp_apply wp_port v.Master'.Addr' (by rw [Hmst.1]; exact masterAddr_ok)
  rw [Hmst.1]
  wp_apply wp_nodeConfig as %cfgp %cv ⟨#Hcfg, #Hcv⟩
  have hcl := Conf.valid_lt Hcv
  try wp_auto
  ipersist «$a3»
  ihave #Hlg : dlog.quiet (GF := netDistGF) «$a3_ptr» $$ [«$a3»]
  · unfold dlog.quiet
    ihave %Hnn := typedPointsto_not_null $$ «$a3»
    iframe «$a3»
    ipureintro; exact Hnn
  have hN : uint.nat (W64 (c.n : Int)) = c.n := by word
  ihave #Hc' := (conf.is_confIs γ c).1 $$ Hc
  ihave #Hmpkg : isPkgInit (PROP := IProp netDistGF)
      pkg_id.github_com.imdea_software.swiftpaxos.master $$ []
  · iPkgInit
  ihave Hrole := ite_zero_entails $$ Hrole
  iunfold mem.writer at Hrole
  wp_apply hMNew (W64 (c.n : Int)) masterPort cfgp «$a3_ptr» γ.conf γ.mem c _
    $$ [$Hrole $Hcfg $Hlg $Hc'] as %mp Hm
  · ipureintro; exact hN
  unfold rpcLis
  icases BigSepL.bigSepL_cons.1 $$ Hrpc with ⟨#Hm7, #Hrr⟩
  ihave #Hrh := srv_rpcHttp_all γ.W replicaRpcAddrs replicaRpcAddrs_ok $$ Hcb Hrr
  ihave #Hrpcp : isPkgInit (PROP := IProp netDistGF) pkg_id.net.rpc $$ []
  · iPkgInit
  ihave #Hhttp : isPkgInit (PROP := IProp netDistGF) pkg_id.net.http $$ []
  · iPkgInit
  ihave #Hde : dialEnv (GF := netDistGF) $$ []
  · ihave #Hcb2 := Hcb
    iunfold cnode.cliBoot at Hcb2
    icases Hcb2 with ⟨-, -, #Hd⟩
    iexact Hd
  wp_apply hMRun mp γ.conf γ.mem (uint.nat (W64 (c.n : Int))) γ.W
    $$ [$Hm $Hmux Hds0 Htok]
  · iframe Hsrv Hds0 Htok Hde Hm7 Hrh Hcs
    isplitr
    · ipureintro; exact Hthr
    ipureintro; exact worldOk_of γ γ.W HSS
  try wp_auto
  iapply HΦ; itrivial

theorem runReplica.wp_proof (D : SwNetDeps (hG := hG)) (γ : SwiftNames netDistGF) (i : Nat)
    (hi : i < nReplicas)
    (wp_awaitConf : awaitConf.spec (hG := hG)) (wp_claim : client.claimGhost.spec)
    (wp_Register : cnode.Register.spec)
    (wp_host : examples.swiftnet.host.spec (GF := netDistGF) (hG := hG))
    (wp_port : examples.swiftnet.port.spec (GF := netDistGF) (hG := hG))
    (wp_RPCAddr : examples.swiftnet.RPCAddr.spec (GF := netDistGF) (hG := hG))
    (hregister : register.spec (hG := hG)) (hmax : setMaxDesc.spec (GF := netDistGF))
    (hSNew : swift.New.spec) :
    runReplica.spec γ i := by
  intro v
  wp_start as ⟨#Hd, Hres⟩
  ihave %Hlens := swiftpaxos_dist.deployRepr_lens $$ Hd
  ihave %Hmst := swiftpaxos_dist.deployRepr_master $$ Hd
  have hnr := nReplicas_bounds
  have hlr : SwCfg.cfgD.replicas.length = (sint.Z v.Replicas'.len).toNat := Hlens.1
  have hlr0 : 0 ≤ sint.Z v.Replicas'.len := Hlens.2.1
  have hrl : v.Replicas'.len = W64 (nReplicas : Int) := by
    have h3 : SwCfg.cfgD.replicas.length ≤ 34 := hnr.2
    show v.Replicas'.len = W64 (SwCfg.cfgD.replicas.length : Int)
    rw [hlr]; word
  obtain ⟨s, hs, hra, hconf, hrpc⟩ := replica_get hi
  iunfold swiftpaxos_dist.deployRepr at Hd
  icases Hd with ⟨-, #Hrs, -⟩
  have hiz : sint.Z (W64 (i : Int)) = (i : Int) := by have := hnr.2; word
  have hi0 : 0 ≤ sint.Z (W64 (i : Int)) := by rw [hiz]; omega
  have hil : sint.Z (W64 (i : Int)) < sint.Z v.Replicas'.len := by
    rw [hiz]; have : i < SwCfg.cfgD.replicas.length := hi; omega
  have hlk : (SwCfg.cfgD.replicas.map swiftpaxos_dist.ServerAddrs.val)[(sint.Z (W64 (i : Int))).toNat]? =
      some s.val := by
    rw [hiz, Int.toNat_natCast, List.getElem?_map, hs]; rfl
  icases ownSlice_elem_acc (sint.Z (W64 (i : Int))) s.val v.Replicas' DFrac.discard _ hi0 hlk $$ Hrs
    with ⟨#Hel, -⟩
  iStructNamed Hel
  have hb : 0 ≤ sint.Z (W64 (i : Int)) ∧ sint.Z (W64 (i : Int)) < sint.Z v.Replicas'.len := ⟨hi0, hil⟩
  wp_auto
  simp only [hb, _root_.and_self, ↓reduceIte]
  wp_auto
  try simp only [hb, _root_.and_self, ↓reduceIte]
  have hok : addrOk s.addr = true := replicaAddrs_ok _ (List.mem_of_getElem? hra)
  have hap : sp.addrPort (hostOf s.addr) (W64 (portNat s.addr : Int)) = s.addr := by
    rw [master.addrPort_eq]
    have h1 : (W64 (portNat s.addr : Int)).toNat = portNat s.addr := uint_portNat hok
    rw [h1]
    have h2 := (replicaAddrs_shape hra).1
    refine Eq.trans ?_ h2.symm
    rw [List.append_assoc]; rfl
  iunfold serverRes at Hres
  icases Hres with ⟨Hsh, Hboot⟩
  iunfold serverShare at Hsh
  icases Hsh with ⟨-, Hrole, #Hcom⟩
  ihave Hrole := role_succ γ i $$ Hrole
  icases Hrole with ⟨Hrst, Hpt⟩
  iunfold srvBoot at Hboot
  icases Hboot with ⟨Hcfr, #Hcb, %Hthr, #Hsrv, Hmux, Hds0, Htok, Hrep⟩
  ihave Hrep := boot_succ i $$ Hrep
  icases Hrep with ⟨Hfr, Hglob⟩
  ihave #Henv := common_confEnv γ $$ Hcom
  iunfold confEnv at Henv
  icases Henv with ⟨#HconfP, -, -⟩
  ihave #Hcom' := Hcom
  iunfold common at Hcom'
  icases Hcom' with ⟨-, #Hlis, %HSS, #Hrpc, #Hinv⟩
  ihave #Hcp := BigSepL.bigSepL_lookup
    (Φ := fun k a => addrProto a (conf.dialP γ) (srvAckQ γ k)) hconf $$ HconfP
  wp_apply (chan.wp_make2 (V := examples.swiftnet.msg) (W64 1)) as %chl %γch ⟨#Hch, %Hcap, Hoc⟩
  · ipureintro; decide
  iapply fupd_wp
  imod start_future (V := examples.swiftnet.msg) chl γch _ (Or.inr rfl) $$ Hch Hoc
    with ⟨%γf, #Hfut, Haw⟩
  imod future_alloc_promise γf chl
    (confMsg γ (fun c cs => cs = [] ∧ c.n = nReplicas) (srvR γ (i + 1))) [] $$ Hfut Haw
    with ⟨Hful, Haw⟩
  imodintro
  try wp_auto
  try simp only [hb, _root_.and_self, ↓reduceIte]
  try wp_auto
  rw [hrl]
  wp_apply wp_fork $$ [Hful Hpt Hfr]
  · wp_apply wp_awaitConf_srv wp_awaitConf wp_claim γ (i + 1) _ nReplicas (by omega) chl γf
      $$ [$Hcp $Hfut $Hful Hpt Hfr]
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      iframe Hinv Hpt Hfr
    iintro %Hf; exact Hf.elim
  wp_apply (wp_future_await (t := examples.swiftnet.msg.ty) γf chl _) $$ [$Hfut $Haw]
    as %m %P %pre %post ⟨%Hpend, HP, -⟩
  have hP : P = confMsg γ (fun c cs => cs = [] ∧ c.n = nReplicas) (srvR γ (i + 1)) := by
    rcases pre with _ | ⟨x, r⟩
    · exact (List.cons.inj Hpend).1.symm
    · have h := congrArg List.length Hpend
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
  subst hP
  iunfold confMsg at HP
  icases HP with ⟨%c, %cs, #Hc, %Hv, -, HR⟩
  obtain ⟨Hcv, -, ⟨-, hcn⟩, Hvc⟩ := Hv
  rw [Hvc]
  have hcl := Conf.valid_lt Hcv
  have hk : i < c.n := by rw [hcn]; exact hi
  wp_apply wp_Register $$ [$Hcfr] as #Hcs
  wp_apply wp_port s.addr hok
  wp_apply wp_digits (W64 (i : Int)) as %dg -
  wp_apply wp_nodeConfig as %cfgp %cv ⟨#Hcfg, #Hcv⟩
  wp_apply wp_host s.addr
  rw [Hmst.1]
  ihave #Hmh : rpcHttp γ.W masterAddr $$ []
  · unfold rpcLis
    icases BigSepL.bigSepL_cons.1 $$ Hrpc with ⟨#Hm7, -⟩
    ihave #Hcb2 := Hcb
    iunfold cnode.cliBoot at Hcb2
    icases Hcb2 with ⟨%Hrb, #Hce, #Hde⟩
    iunfold rpcHttp; iframe Hce Hde
    isplitr
    · ipureintro; exact Hrb
    have hm : lisAccepts masterLis masterAddr :=
      Or.inr ⟨_, swiftpaxos_dist.wildPort_any _, swiftpaxos_dist.portOf_addrOk masterAddr_ok⟩
    iapply RpcHttpAddr.rpcLisP_addr γ.W masterLis _ _ masterAddr masterAddr_ok hm $$ Hm7
  ihave #Hko : net.rpc.kitCodecOk (GF := netDistGF) $$ []
  · iunfold net.rpc.kitCodecOk; itrivial
  have hra' : replicaAddrs[i]? = some (sp.addrPort (hostOf s.addr) (W64 (portNat s.addr : Int))) := by
    rw [hap]; exact hra
  wp_apply hregister γ (hostOf s.addr) (W64 (portNat s.addr : Int)) i c hra' hk
    $$ [$Hc $Hmh $Hcs $Hko] as %rid %nl %nodes %fr ⟨Hnl, #Hcfgv, %Hrid⟩
  · ipureintro; exact HSS
  rw [hap] at Hrid
  iunfold swift.mutGlobals at Hglob
  icases Hglob with ⟨%d0, %v0, %n0, HMax, HPool, HShard⟩
  wp_apply hmax (W64 (c.desc : Int)) d0
    (by obtain ⟨-, -, -, h⟩ := Hcv; have := hcl.2.2.2; word) $$ [$HMax] as HMax
  iStructNamed Hcv
  wp_auto
  ipersist «$a10»
  ihave #Hlg : dlog.quiet (GF := netDistGF) «$a10_ptr» $$ [«$a10»]
  · unfold dlog.quiet
    ihave %Hnn := typedPointsto_not_null $$ «$a10»
    iframe «$a10»
    ipureintro; exact Hnn
  iapply fupd_wp
  imod ownSlice_persist $$ Hnl with #Hnl
  imodintro
  ihave #Hc' := (conf.is_confIs γ c).1 $$ Hc
  ihave %Hcc := sp.cfg_conf (γc := γ.conf) (γm := γ.mem) nodes.length fr nodes c $$ [Hcfgv Hc']
  · iframe Hcfgv Hc'
  obtain ⟨hN, hfr⟩ := Hcc
  have hfr' : fr = decide (W64 (c.fastRead : Int) = W64 1) := by
    rw [hfr]
    have := hcl.2.1
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h; rw [h]; rfl
    · intro he; have := congrArg uint.Z he; word
  subst hfr'
  ihave #Hprotos := srv_lis_replicaAddrs (sp.inP γ.sp γ.conf γ.mem) (sp.outQ γ.sp γ.conf γ.mem) $$ Hlis
  have hlk : replicaLis[i]? = some (wildOfAddr s.addr) := (srv_replicaLis_acc hra).1
  ihave #Hlk := BigSepL.bigSepL_lookup
    (Φ := fun _ la => lisProto la (sp.inP γ.sp γ.conf γ.mem) (sp.outQ γ.sp γ.conf γ.mem))
    hlk $$ Hlis
  have hw : replica.wildOf s.addr = wildOfAddr s.addr := by
    unfold replica.wildOf; exact wildOf_eq hok
  ihave #Hlk' : lisProto (Gg := hG.goose_globalGS) (replica.wildOf s.addr)
      (sp.inP γ.sp γ.conf γ.mem) (sp.outQ γ.sp γ.conf γ.mem) $$ []
  · rw [hw]; iexact Hlk
  have hsr : srvR γ (i + 1) = client.nodeGhostOk γ.sp (sp.PNode.rep i) := by
    unfold srvR; rw [if_neg (by omega), Nat.add_sub_cancel]
  rw [hsr]
  ihave #Hng := HR
  ihave #Hip := nodeIp_intro (GF := netDistGF) (hostOf s.addr)
  wp_apply hSNew cv.Alias' rid nl nodes nodes.length i _ (W64 (c.pool : Int))
    ((W64 (c.n : Int) - W64 1) / W64 2) cfgp «$a10_ptr» γ.sp γ.conf γ.mem γ.lin
    s.addr (hostOf s.addr)
    $$ [$Hinv $Hcfgv $Hnl $Hrst $Hip $Hlk' $Hprotos $Hcfg $Hlg $Hng $Hcs HMax HPool HShard]
    as %rep Hrok
  · isplitr [HMax HPool HShard]
    · ipureintro
      refine ⟨hra, Hrid, ?_⟩
      have h := List.prefix_append (hostOf s.addr ++ [W8 58])
        ((Nat.toDigits 10 (W64 (portNat s.addr : Int)).toNat).map (fun ch => W8 ch.toNat))
      have h2 : hostOf s.addr ++ [W8 58] ++
          (Nat.toDigits 10 (W64 (portNat s.addr : Int)).toNat).map (fun ch => W8 ch.toNat) = s.addr := hap
      rw [h2] at h; exact h
    isplitr [HMax HPool HShard]
    · ipureintro
      refine ⟨?_, ?_⟩
      · obtain ⟨-, -, h, -⟩ := Hcv; have := hcl.2.2.1; word
      · rw [← hN]; have := hcl.1; obtain ⟨h, -⟩ := Hcv; word
    isplitl [HMax HPool HShard]
    · iexists _, _, _
      iframe
      ipureintro
      obtain ⟨-, -, -, h⟩ := Hcv; have := hcl.2.2.2; word
    unfold encoding.gob.codecSet; itrivial
  icases Hds0 with ⟨%γs, %γf, #Hds, Hsown⟩
  wp_apply (H.Register_spec γs γf ∅ net.rpc.RpcCodec.spec
      (interface.mkOk (go.GoType.PointerType swift.Replica.ty) #rep)
      (withErr (sp.replicaRpcSpec γ.conf γ.mem)) go!"Replica" (W8 82) go!"eplica" rfl
      ⟨by decide, by decide⟩) $$ [$Hds $Hsown $Hcs Hrok] as %err ⟨%He, #Hsr, -⟩
  · isplitr
    · ipureintro; simp [GMap.mem_iff]
    simp only [net.rpc.RpcCodec.spec] at *
    iexact Hrok
  subst He
  wp_auto
  have hra'' : swiftpaxos_dist.rpcAddrOf s.addr ∈ replicaRpcAddrs := List.mem_of_getElem? hrpc
  have hrok : addrOk (swiftpaxos_dist.rpcAddrOf s.addr) = true := replicaRpcAddrs_ok _ hra''
  unfold rpcLis
  icases BigSepL.bigSepL_cons.1 $$ Hrpc with ⟨-, #Hrr⟩
  ihave #Hrl := BigSepL.bigSepL_lookup
    (Φ := fun _ la => RpcHttpAddr.rpcLisP γ.W la (connectReq defaultRPCPath) connectAns)
    hrpc $$ Hrr
  ihave #Hss : (□ ∀ a, ⌜addrOk a = true ∧ lisAccepts (swiftpaxos_dist.rpcAddrOf s.addr) a⌝ →
      net.rpc.srvServes γs net.rpc.RpcCodec.spec γ.W a ∗
        ⌜γ.W.hs a ≠ [] ∧ γ.W.hsAns a = net.rpc.connectAns⌝ : IProp netDistGF) $$ []
  · iintro !> %a %ha
    isplitr
    · have ha' := (lisAccepts_addrOk hrok).1 ha.2
      subst ha'
      unfold net.rpc.srvServes
      iintro !> %svc %S %hS
      rw [HSS] at hS
      have hb := masterLisB_rpc _ hra''
      unfold services at hS
      rw [if_neg (fun h => by have h1 := h.1; rw [hb] at h1; exact absurd h1 (by decide))] at hS
      by_cases hsv : svc = go!"Replica"
      · rw [if_pos ⟨hra'', hsv⟩] at hS
        cases hS
        subst hsv
        iframe Hsr
        iapply withErr_errOk
      · rw [if_neg (fun h => hsv h.2)] at hS
        cases hS
    · iapply rpcLisP_hs γ.W _ a ha $$ Hrl
  ihave #Hdsa := net.rpc.defaultServerO_any γs γf $$ Hds
  ihave #Hcb2 := Hcb
  iunfold cnode.cliBoot at Hcb2
  icases Hcb2 with ⟨-, -, #Hde⟩
  iunfold dialEnv at Hde
  icases Hde with ⟨#Hhe, #Hcon⟩
  ihave #Hhttp : isPkgInit (PROP := IProp netDistGF) pkg_id.net.http $$ []
  · iPkgInit
  wp_apply (H.HandleHTTP_spec γs net.rpc.RpcCodec.spec γ.W
      (fun a => addrOk a = true ∧ lisAccepts (swiftpaxos_dist.rpcAddrOf s.addr) a) [] (by simp) (by simp))
    $$ [$Hhttp $Hmux $Hdsa $Hss $Hsrv $Hcs $Hcon] as ⟨-, #Hmh'⟩
  · ipureintro; exact Hthr
  wp_apply wp_RPCAddr s.addr hok
  ihave %Hlok := RpcHttpAddr.rpcLisP_ok γ.W _ _ _ $$ Hrl
  ihave #HnetPk : isPkgInit (PROP := IProp netDistGF) pkg_id.net $$ []
  · solve_pkg_init
  wp_apply (D.listen go!"tcp" net.tcpNet_tcp (swiftpaxos_dist.rpcAddrOf s.addr)) as %lv %lerr Hl
  · (try iframe HnetPk)
    isplitr
    · ipureintro; exact Hlok
    iapply RpcHttpAddr.rpcLisP_lis
    iexact Hrl
  icases Hl with (⟨%He, %l, #Hli, Hnl, #Hon⟩ | ⟨%x, -, #Hre⟩)
  rotate_left
  · ihave %Hne := net.resErr_netErr $$ Hre
    have hne := net.netErr_ne_nil (Hne.2 (by simp))
    rcases lerr with ei | _
    · wp_auto
      wp_for
      try rw [if_pos (decide_eq_true rfl)]
      wp_apply time.wp_Sleep
      wp_for_post
      iframe
    · exact absurd rfl hne
  subst He
  wp_auto
  iapply fupd_wp
  imod (lisInv_alloc ⊤ _ l (swiftpaxos_dist.rpcAddrOf s.addr) true) $$ Hnl with #Hli2
  imodintro
  ihave #Hrln := RpcHttpAddr.rpcLisP_net γ.W _ _ _ $$ Hrl
  wp_apply (H.Serve_spec γ.W (swiftpaxos_dist.rpcAddrOf s.addr) net.rpc.defaultRPCPath lv l
      net.rpc.litPattern_rpc net.rpc.defaultRPCPath_short)
    $$ [$Hhttp $Hhe $Hrln $Hmh' $Hli $Hon $Hli2 $Htok] as %e2 -
  · ipureintro; exact Hthr
  try wp_auto
  wp_for
  try rw [if_pos (decide_eq_true rfl)]
  wp_apply time.wp_Sleep
  wp_for_post
  iframe

theorem examples.swiftnet.Master.wp_proof
    (wp_WellFormed : examples.swiftnet.WellFormed.spec (GF := netDistGF) (hG := hG))
    (wp_runMaster : ∀ γ, runMaster.spec (hG := hG) γ) :
    examples.swiftnet.Master.spec (hG := hG) := by
  intro γ v
  wp_start as ⟨#Hd, Hres⟩
  wp_auto
  wp_apply wp_WellFormed v SwCfg.cfgD $$ [Hd]
  · iframe #
  rw [decide_eq_true SwCfg.cfgWF]
  wp_auto
  wp_apply wp_runMaster γ v $$ [Hres]
  · iframe #
    iframe Hres
  try wp_auto
  iapply HΦ; itrivial

theorem examples.swiftnet.Replica.wp_proof
    (wp_WellFormed : examples.swiftnet.WellFormed.spec (GF := netDistGF) (hG := hG))
    (wp_runReplica : ∀ γ i, i < nReplicas → runReplica.spec (hG := hG) γ i) :
    examples.swiftnet.Replica.spec (hG := hG) := by
  intro γ i v hi
  wp_start as ⟨#Hd, Hres⟩
  ihave %Hlens := swiftpaxos_dist.deployRepr_lens $$ Hd
  have hnr := nReplicas_bounds
  have hlr : SwCfg.cfgD.replicas.length = (sint.Z v.Replicas'.len).toNat := Hlens.1
  have hlr0 : 0 ≤ sint.Z v.Replicas'.len := Hlens.2.1
  have hrl : v.Replicas'.len = W64 (nReplicas : Int) := by
    have h3 : SwCfg.cfgD.replicas.length ≤ 34 := hnr.2
    show v.Replicas'.len = W64 (SwCfg.cfgD.replicas.length : Int)
    rw [hlr]; word
  wp_auto
  wp_apply wp_WellFormed v SwCfg.cfgD $$ [Hd]
  · iframe #
  rw [decide_eq_true SwCfg.cfgWF]
  wp_auto
  rw [hrl]
  have hle : ¬ uint.Z (W64 (nReplicas : Int)) ≤ uint.Z (W64 (i : Int)) := by
    have := hnr.2; word
  repeat' wp_if_destruct
  all_goals first
    | (exfalso; word)
    | (wp_apply wp_runReplica γ i hi v $$ [Hres]
       · iframe #
         iframe Hres
       iintro %Hf; exact Hf.elim)

end proof

end Perennial.github_com.imdea_software.swiftpaxos
