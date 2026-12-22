/-
Client machine `c` (`swiftnet.go`'s `newClient`, `clientNode`, `Client`; the lab's
`ClientNodeNew.lean` and `ClientNode.lean`, for the kit over remote; over the deployment `d`,
`SwCfg`, since B3b-cl of notes/swiftpaxos-plain-plan.md §8):

* `newClient(d, c)`: it waits for the configuration on the node's configuration address
  `d.Clients[c].Conf` (`awaitConf` for `len(d.Replicas)` replicas over a one-slot channel, a future
  whose contract carries the configuration fact (of `nReplicas` replicas: `awaitConf`'s check), the
  node's leader changes and the node's claimed ghost, which `awaitConf` registered before its first
  acknowledgment, `client.claimGhost.spec`), then for the start message on its start address
  `d.Clients[c].Start` (a second `awaitConf`, whose future carries every predicted node's
  registration, `sp.allPredsReg`), registers the rpc codec, builds the `Sys` (read-only `d`, `conf`;
  `mu` over `done`; `opMu` over `ops` = 0 and `b` = nil with the client's sequence number 0) and
  starts the node's leader changes (each at a replica's index: `decode`'s check);
* `clientNode(d, c)`: `newClient`, then remote's `ServeClient` at `d.Clients[c].Serve` with `op`
  (`op.spec`) over `isSysL` and the link invariant;
* `Client(d, c)`: `WellFormed(d)` (true: `SwCfg.cfgWF`), `c < len(d.Clients)`, `clientNode(d, c)`.

The addresses are read off `d` through `deployRepr` (`client_get`: client `c`'s entry of each list).
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.ClientNodeShare
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.Deps
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.Client
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.WellFormed
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Dsv
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.imdea_software.swiftpaxos.examples.swiftnet

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp netShaExts_has netShaExts_hasSha256 netShaExts_hasClock

namespace cnode

/-- A valid change of a configuration of the deployment's `nReplicas` replicas is at a replica's
index. -/
theorem changes_node [SwCfg] (cf : Conf) (cs : List Change) (hn : cf.n = nReplicas)
    (hcs : cf.changesOk cs) : ∀ ch ∈ cs.map goChange, uint.nat ch.Node' < nReplicas := by
  intro ch hch
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hch
  have h := hcs.2 x hx
  unfold Change.valid at h
  have h7 := nReplicas_bounds
  simp only [goChange]
  have : uint.nat (W64 (x.node : Int)) = x.node := by
    have : x.node < 2 ^ 64 := by omega
    word
  omega

section laws
variable [GoGlobalContext] [G : GooseGlobalGS .hasLC netDistGF] [SwiftNetPkgState netDistGF]

/-- The acknowledgment of predicted node `n`'s configuration port, once it registered. -/
theorem ackQP_of_reg (γ : SwiftNames netDistGF) (n : sp.PNode) (cid : Nat) :
    sp.predReg γ.sp n ⊢ conf.ackQP γ n cid [confAck] := by
  unfold conf.ackQP
  iintro #H
  isplitl []
  · ipureintro; exact List.prefix_refl _
  iright; iexact H

theorem ackQ_ok (cid : Nat) : (iprop(True) : IProp netDistGF) ⊢ conf.ackQ cid [confAck] := by
  unfold conf.ackQ; iintro -; ipureintro; exact List.prefix_refl _

theorem dialPC_fullX (γ : SwiftNames netDistGF) (cid : Nat) (bs : List w8)
    (hl : bs.length = confLen) :
    conf.dialPC γ cid bs ⊢ ∃ c cs, conf.is γ c ∗ iprop(True) ∗
      ⌜bs = c.encodeC cs ∧ c.valid ∧ c.changesOk cs ∧ True⌝ := by
  iintro H
  ihave ⟨%c, %cs, #Hc, %Hp⟩ := conf.dialPC_full γ cid bs hl $$ H
  iexists c, cs
  iframe Hc
  isplitr
  · itrivial
  ipureintro; exact Hp

end laws

section proof
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF]
variable [net.Assumptions] [net.rpc.Assumptions] [log.Assumptions]
  [net.http.Assumptions] [client.Assumptions] [examples.swiftnet.Assumptions] [io.Assumptions]
variable [RpcHttpAddr netDistGF] [H : RpcHttpHyp netDistGF]
variable [ρ : RemoteGS] [SwCfg]

/-- A dialer's boot state and the addresses' protocols: each address over HTTP. -/
theorem rpcHttp_all (W : net.rpc.RpcWorld netDistGF) :
    ∀ l : List GoString, cliBoot (hG := hG) ⊢
      ([∗list] a ∈ l, RpcHttpAddr.rpcAddrP W a (connectReq defaultRPCPath) connectAns) -∗
      [∗list] a ∈ l, rpcHttp W a
  | [] => by iintro - -; iapply BigSepL.bigSepL_nil.2; itrivial
  | a :: l => by
    iintro #Hb Hl
    icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨#Ha, Hl⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl []
    · iunfold cliBoot at Hb
      icases Hb with ⟨%Hrb, #Hce, #Hde⟩
      iunfold rpcHttp; iframe Hce Hde Ha; ipureintro; exact Hrb
    · iapply rpcHttp_all W l $$ Hb Hl

set_option goose.wp.extras true

theorem newClient.wp_proof (γ : SwiftNames netDistGF) (c : Nat) (hc : c < nClients)
    (wp_awaitConf : awaitConf.spec (hG := hG))
    (wp_claim : client.claimGhost.spec)
    (wp_Register : Register.spec)
    (wp_changeLeaders : Sys.changeLeaders.spec γ c) :
    newClient.spec γ c := by
  intro v
  wp_start as ⟨#Hrepr, Hsh, Hfr, Hcfr, #Hboot, #Hpool⟩
  ihave ⟨#Hcp, #Hsp, Hseq, Hpt, #Hm, #Hrpcs, %HSS, #Hreps, #Hinv⟩ :=
    clientNodeShare_split γ c hc $$ Hsh
  ihave %Hlens := swiftpaxos_dist.deployRepr_lens $$ Hrepr
  ihave #Hrepr' := Hrepr
  iunfold swiftpaxos_dist.deployRepr at Hrepr'
  icases Hrepr' with ⟨-, -, #HC⟩
  have hnr := nReplicas_bounds
  have hrl : v.Replicas'.len = W64 (nReplicas : Int) := len_eq Hlens.1 Hlens.2.1
  obtain ⟨ca, hca, -, hcf, hst⟩ := client_get hc
  have hcf' : confAddrC c = ca.conf := Option.some.inj ((confAddrC_get hc).symm.trans hcf)
  have hst' : startAddrC c = ca.start := Option.some.inj ((startAddrC_get hc).symm.trans hst)
  have hcu : uint.nat (W64 (c : Int)) = c := uint_nat_W64_lt hc
  obtain ⟨hb0, hb1, hbn⟩ := idx_lt Hlens.2.2.1 Hlens.2.2.2 (hcu ▸ hc)
  have hsel : (SwCfg.cfgD.clients.map swiftpaxos_dist.ClientAddrs.val)[(sint.Z (W64 (c : Int))).toNat]? =
      some ca.val := by
    rw [hbn, hcu]
    simp [hca]
  icases ownSlice_elem_acc (sint.Z (W64 (c : Int))) _ _ _ _ hb0 hsel $$ HC with ⟨He, -⟩
  ihave He := typedPointsto_split _ _ _ $$ He
  simp only [TypedPointsto.typedPointstoDef]
  icases He with ⟨-, #HeC, #HeS, -⟩
  ihave #Hcpkg : isPkgInit (PROP := IProp netDistGF)
      pkg_id.github_com.imdea_software.swiftpaxos.client $$ []
  · iPkgInit
  wp_auto
  -- the configuration
  wp_apply (chan.wp_make2 (V := examples.swiftnet.msg) (W64 1)) as %chl %γch ⟨#Hch, %Hcap, Hoc⟩
  · ipureintro; decide
  imod start_future (V := examples.swiftnet.msg) chl γch _ (Or.inr rfl) $$ Hch Hoc
    with ⟨%γf, #Hfut, Haw⟩
  imod future_alloc_promise γf chl
    (confMsg γ (fun c' _ => True ∧ c'.n = nReplicas) (client.nodeGhostOk γ.sp (sp.PNode.cl c)))
    [] $$ Hfut Haw with ⟨Hful, Haw⟩
  rw [ite_eq_left ⟨hb0, hb1⟩]
  wp_auto
  rw [hrl, ← hcf']
  wp_apply wp_fork $$ [Hful Hpt Hfr]
  · wp_apply wp_awaitConf γ (confAddrC c) nReplicas chl γf (conf.dialPC γ)
      (conf.ackQP γ (sp.PNode.cl c)) (fun _ _ => True)
      iprop(sp.inv γ.sp γ.conf γ.mem γ.lin ∗ sp.predTok γ.sp (sp.PNode.cl c) ∗ client.ghostFresh)
      (sp.predReg γ.sp (sp.PNode.cl c)) (client.nodeGhostOk γ.sp (sp.PNode.cl c)) iprop(True)
      (by omega) (conf.dialPC_closed γ) (dialPC_fullX γ) (ackQP_of_reg γ (sp.PNode.cl c)) ?_
      $$ [Hful Hpt Hfr]
    · iintro #Hpkg ⟨#Hi, Htok, Hfresh⟩ -
      ihave #Hcl : isPkgInit (PROP := IProp netDistGF)
          pkg_id.github_com.imdea_software.swiftpaxos.client $$ []
      · iPkgInit
      imod wp_claim γ.sp γ.conf γ.mem γ.lin (sp.PNode.cl c) $$ Hcl Hi Hfresh Htok
        with ⟨#Hreg, Hok⟩
      imodintro
      iframe Hok
      iexact Hreg
    · iframe Hcp Hfut Hful Hinv Hpt Hfr
    · iintro %Hf; exact Hf.elim
  wp_apply (wp_future_await (t := examples.swiftnet.msg.ty) γf chl _) $$ [$Hfut $Haw]
    as %mv %P %pre %post ⟨%Hpend, HP, -⟩
  have hP : P = confMsg γ (fun c' _ => True ∧ c'.n = nReplicas)
      (client.nodeGhostOk γ.sp (sp.PNode.cl c)) := by
    clear Hlens hrl hbn hcu hsel hcf' hst' hb0 hb1
    rcases pre with _ | ⟨_, _ | _⟩ <;> simp_all
  subst hP
  iunfold confMsg at HP
  icases HP with ⟨%cf, %cs, #Hcf, %Hv, Hcs, #Hgok⟩
  obtain ⟨hcv, hcs, ⟨-, hcn⟩, hvc⟩ := Hv
  -- the start message
  try wp_auto
  wp_apply (chan.wp_make2 (V := examples.swiftnet.msg) (W64 1)) as %chs %γch2 ⟨#Hch2, %Hcap2, Hoc2⟩
  · ipureintro; decide
  imod start_future (V := examples.swiftnet.msg) chs γch2 _ (Or.inr rfl) $$ Hch2 Hoc2
    with ⟨%γf2, #Hfut2, Haw2⟩
  imod future_alloc_promise γf2 chs
    (confMsg γ (fun c' cs => cs = [] ∧ c'.n = nReplicas) (sp.allPredsReg γ.sp γ.conf)) []
    $$ Hfut2 Haw2 with ⟨Hful2, Haw2⟩
  rw [ite_eq_left ⟨hb0, hb1⟩]
  wp_auto
  rw [← hst']
  wp_apply wp_fork $$ [Hful2]
  · wp_apply wp_awaitConf γ (startAddrC c) nReplicas chs γf2 (conf.startP γ) conf.ackQ
      (fun _ cs => cs = []) iprop(True) iprop(True) (sp.allPredsReg γ.sp γ.conf)
      (sp.allPredsReg γ.sp γ.conf)
      (by omega) (conf.startP_closed γ) (conf.startP_full γ) ackQ_ok ?_ $$ [Hful2]
    · iintro - - #Hr
      imodintro
      iframe Hr
      iintro !>; itrivial
    · iframe Hsp Hfut2 Hful2
    · iintro %Hf; exact Hf.elim
  wp_apply (wp_future_await (t := examples.swiftnet.msg.ty) γf2 chs _) $$ [$Hfut2 $Haw2]
    as %v2 %P2 %pre2 %post2 ⟨%Hpend2, HP2, -⟩
  have hP2 : P2 = confMsg γ (fun c' cs => cs = [] ∧ c'.n = nReplicas)
      (sp.allPredsReg γ.sp γ.conf) := by
    clear Hlens hrl hbn hcu hsel hcf' hst' hb0 hb1
    rcases pre2 with _ | ⟨_, _ | _⟩ <;> simp_all
  subst hP2
  iunfold confMsg at HP2
  icases HP2 with ⟨%cf2, %cs2, -, -, -, #Hreg⟩
  -- the codec, the `Sys`
  try wp_auto
  wp_apply wp_Register $$ [$Hcfr] as #HcodecSet
  ihave HS := typedPointsto_split _ _ _ $$ «$r0»
  simp only [TypedPointsto.typedPointstoDef]
  icases HS with ⟨Hd, Hconf, Hb, Hmu, Hdone, Hopmu, Hops, -⟩
  rw [show goConf cf = confV cf from rfl] at hvc
  rw [hvc]
  imod (typedPointsto_dfractional _ _).dfractional_persist $$ Hd with #Hd
  imod (typedPointsto_dfractional _ _).dfractional_persist $$ Hconf with #Hconf
  imod ownSlice_persist $$ Hcs with #Hcs
  imod sync.init_Mutex iprop(∃ d : w64, «$r0_ptr».[examples.swiftnet.Sys, go!"done"] ↦ d) ⊤
    _ $$ Hmu [Hdone] with #Hmutex
  · inext; iexists _; iexact Hdone
  imod sync.init_Mutex (opInv γ «$r0_ptr» c) ⊤ _ $$ Hopmu [Hops Hb Hseq] with #Hopmutex
  · inext
    iunfold opInv
    iexists _
    iframe Hops
    isplitr
    · ipureintro; unfold maxOps; simp
    iunfold clSt
    ileft
    iframe Hb
    unfold cidOf
    iexact Hseq
  ihave #HsysL : isSysL γ c «$r0_ptr» $$ []
  · iunfold isSysL
    iexists cf, v
    iframe Hd Hrepr Hconf Hcf Hmutex Hopmutex Hgok Hreg
    isplitr
    · ipureintro; exact hcn
    iunfold nodeEnv
    iunfold cliBoot at Hboot
    icases Hboot with ⟨%Hrb, #Hce, #Hde⟩
    iframe HcodecSet Hreps Hinv Hpool
    isplitr
    · iunfold rpcHttp; iframe Hce Hde Hm; ipureintro; exact Hrb
    isplitr
    · iapply rpcHttp_all γ.W replicaRpcAddrs $$ [] Hrpcs
      iunfold cliBoot; iframe Hce Hde; ipureintro; exact Hrb
    isplitr
    · ipureintro; exact HSS
    iunfold net.rpc.kitCodecOk; itrivial
  wp_apply wp_fork $$ []
  · wp_apply wp_changeLeaders «$r0_ptr» mv.cs' (cs.map goChange) (changes_node cf cs hcn hcs) $$ []
    · iframe HsysL Hcs
    itrivial
  iapply HΦ
  iframe HsysL

theorem clientNode.wp_proof (γ : SwiftNames netDistGF) (γk : GName) (c : Nat) (hc : c < nClients)
    (wp_newClient : newClient.spec γ c) (wp_op : op.spec γ γk c)
    (wp_Codec : Codec.spec (GF := netDistGF) (hG := hG))
    (wp_ServeClient : github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient.spec
      (GF := netDistGF) (hG := hG) (I := KIn) (O := BStr)) :
    clientNode.spec γ γk c := by
  intro v
  wp_start as ⟨#Hrepr, Hres⟩
  iunfold clientRes at Hres
  icases Hres with ⟨Hsh, Hfr, Hcfr, #Hboot, #Hpool, #Hlink, #Hra, #Hmap⟩
  ihave %Hlens := swiftpaxos_dist.deployRepr_lens $$ Hrepr
  ihave #Hrepr' := Hrepr
  iunfold swiftpaxos_dist.deployRepr at Hrepr'
  icases Hrepr' with ⟨-, -, #HC⟩
  obtain ⟨ca, hca, hsv, -, -⟩ := client_get hc
  have hsv' : clientAddrs.getD c go!"" = ca.serve := by
    simp [List.getD_eq_getElem?_getD, hsv]
  have hcu : uint.nat (W64 (c : Int)) = c := uint_nat_W64_lt hc
  obtain ⟨hb0, hb1, hbn⟩ := idx_lt Hlens.2.2.1 Hlens.2.2.2 (hcu ▸ hc)
  have hsel : (SwCfg.cfgD.clients.map swiftpaxos_dist.ClientAddrs.val)[(sint.Z (W64 (c : Int))).toNat]? =
      some ca.val := by
    rw [hbn, hcu]
    simp [hca]
  icases ownSlice_elem_acc (sint.Z (W64 (c : Int))) _ _ _ _ hb0 hsel $$ HC with ⟨He, -⟩
  ihave He := typedPointsto_split _ _ _ $$ He
  simp only [TypedPointsto.typedPointstoDef]
  icases He with ⟨#HeV, -, -, -⟩
  ihave #Hrp : isPkgInit (PROP := IProp netDistGF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_newClient v $$ [$Hsh $Hfr $Hcfr] as %s #Hs
  · iframe #
  ipersist s
  ipersist c
  rw [ite_eq_left ⟨hb0, hb1⟩]
  wp_auto
  rw [← hsv']
  wp_apply (wp_Codec (sysK γk) swEop) as %cd #Hcd
  wp_apply callTime.wp_proof as %d -
  wp_apply wp_ServeClient (RBase.svc (Gg := hG.goose_globalGS) (swRK γk)) _ _ _ _ cd d
    (fun sys => iprop(⌜sys = sysV s⌝)) $$ [] as ⟨⟩
  iframe #
  isplit
  · iapply codecOk_wireOk $$ Hcd
  isplit
  · iapply opMaybe_svcOp
    iapply opMaybe_ofValues
    unfold opMaybeV
    iintro %sys %i %Ψ
    iintro !> %Φr ⟨%Hsys, Hupd, -⟩ HΦr
    subst Hsys
    wp_auto
    wp_apply wp_op s i Ψ $$ [$Hupd] as %o Ho
    · iframe #
    try wp_auto
    iapply HΦr
    isplitr
    · itrivial
    icases Ho with (%Ho | ⟨%w, %Hw, HΨ⟩)
    · subst Ho
      iright
      ipureintro; rfl
    · subst Hw
      ileft
      iexists w
      iframe HΨ
      ipureintro; rfl
  · iintro %Φr HΦr
    wp_auto
    iapply HΦr
    ipureintro; rfl

end proof

end cnode

section entry
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF]
variable [net.Assumptions] [net.rpc.Assumptions] [log.Assumptions]
  [net.http.Assumptions] [client.Assumptions] [examples.swiftnet.Assumptions]
variable [RpcHttpAddr netDistGF] [H : RpcHttpHyp netDistGF]
variable [ρ : RemoteGS] [SwCfg]

set_option goose.wp.extras true

/-- `Client(d, c)` on the well-formed deployment and a client's index: `WellFormed(d)` is true
(`SwCfg.cfgWF`), `len(d.Clients) > c`, then `clientNode(d, c)`, which never returns. -/
theorem examples.swiftnet.Client.wp_proof
    (wp_WellFormed : examples.swiftnet.WellFormed.spec (GF := netDistGF) (hG := hG))
    (wp_clientNode : ∀ γ γk c, c < nClients → cnode.clientNode.spec γ γk c) :
    examples.swiftnet.Client.spec (hG := hG) := by
  intro γ γk c v hc
  wp_start as ⟨#Hrepr, Hres⟩
  ihave %Hlen := swiftpaxos_dist.deployRepr_lens v SwCfg.cfgD $$ Hrepr
  have hcu : uint.nat (W64 (c : Int)) = c := cnode.uint_nat_W64_lt hc
  have hl := cnode.len_le Hlen.2.2.1 Hlen.2.2.2 nClients_bounds.2
  have h4 : (sint.nat v.Clients'.len : Int) = sint.Z v.Clients'.len := Int.toNat_of_nonneg Hlen.2.2.2
  have hc' : (c : Int) < sint.Z v.Clients'.len := by
    have := Hlen.2.2.1; simp only [nClients] at hc; omega
  wp_auto
  wp_apply wp_WellFormed v SwCfg.cfgD $$ [Hrepr]
  · iframe #
  rw [decide_eq_true SwCfg.cfgWF]
  wp_auto
  wp_if_destruct
  · exfalso; word
  wp_apply wp_clientNode γ γk c hc v $$ [$Hrepr $Hres] as Hf
  iexfalso; iexact Hf

end entry

end Perennial.github_com.imdea_software.swiftpaxos
