/- Serving one address for KV, Lease, Watch and Maintenance, and
extracting the three Maintenance calls (and MoveLeader, #101 item 10, and Downgrade and Status, #102 item 10) from this same address. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintService
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintServedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeOffLinked
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintEndpoint
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MoveLeaderEndpoint
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.DowngradeEndpoint
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintStatusServe

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.ProofMode Net CorruptionCheck
open go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [clientSem : go_etcd_io.etcd.client.v3.Assumptions]

omit [GooseSemantics] [GooseInterp] [HasExt netExt] go_gctx hG sem clientSem in
/-- A member's KV names, congruent to the cluster's, are the same cluster's to a client. -/
theorem kvSame_of_kvCongr {a b : KVNames} (h : kvCongr a b) : kvSame a b := by
  obtain ⟨h1, h2, h3, h4, -, -, h7, h8, -, -, -, -, -, -, -, -, -, h18⟩ := h
  exact ⟨h1, h2, h3, h4, h7, h8, h18⟩

/-- The decoded endpoint at the combined protocol satisfies the exact
client predicate required by RunMaint. No second socket is assumed. -/
theorem maintService_of_addr [π : NetProtoGS] (a : GoString) (Γ : DistView)
    (wl : Option KVWl) (mid : w64) (H : w64 → w64 → w32 → IProp GF) (fl : Nat → IProp GF) (ha : Γ.auth = false) :
    etcdAddrAtMaintW (π := π) (Gg := hG.goose_globalGS) a Γ wl mid H fl ⊢
      etcd_dist_client.maintService Γ.kv H a := by
  iintro #Haddr
  iunfold etcdAddrAtMaintW at Haddr
  icases Haddr with ⟨%σ, #Ha⟩
  iunfold etcd_dist_client.maintService
  simp only [isGrpcRpcsMd]
  isplitr
  · iapply (isGrpcRpcMd_of_addr (Req := pbDefragmentRequest) (Rep := pbDefragmentResponse)
      a _ (etcdSvcMaintW Γ wl mid H fl) (maintSpecMd etcdDefragSpecV) false
      (etcdSvcMaintW_entry Γ wl mid H fl ha go!"/etcdserverpb.Maintenance/Defragment" _ rfl)) $$ Ha
  isplitr
  · iapply (isGrpcRpcMd_of_addr (Req := pbHashKVRequest) (Rep := pbHashKVResponse)
      a _ (etcdSvcMaintW Γ wl mid H fl) (maintSpecMd (etcdHashKVSpecV H)) false
      (etcdSvcMaintW_entry Γ wl mid H fl ha go!"/etcdserverpb.Maintenance/HashKV" _ rfl)) $$ Ha
  iapply (isGrpcRpcMd_of_addr (Req := pbAlarmRequest) (Rep := pbAlarmResponse)
    a _ (etcdSvcMaintW Γ wl mid H fl) (maintSpecMd (etcdAlarmSpecT Γ.kv)) false
    (etcdSvcMaintW_entry Γ wl mid H fl ha go!"/etcdserverpb.Maintenance/Alarm" _ rfl)) $$ Ha

/-- The same address protocol gives the client MoveLeader's RPC (#101 item 10), a predicate of its
own so that `maintService`'s users keep their statement. -/
theorem moveLeaderService_of_addr [π : NetProtoGS] (a : GoString) (Γ : DistView)
    (wl : Option KVWl) (mid : w64) (H : w64 → w64 → w32 → IProp GF) (fl : Nat → IProp GF) (ha : Γ.auth = false) :
    etcdAddrAtMaintW (π := π) (Gg := hG.goose_globalGS) a Γ wl mid H fl ⊢
      etcd_dist_client.moveLeaderService a := by
  iintro #Haddr
  iunfold etcdAddrAtMaintW at Haddr
  icases Haddr with ⟨%σ, #Ha⟩
  iunfold etcd_dist_client.moveLeaderService
  simp only [isGrpcRpcsMd]
  iapply (isGrpcRpcMd_of_addr (Req := pbMoveLeaderRequest) (Rep := pbMoveLeaderResponse)
    a _ (etcdSvcMaintW Γ wl mid H fl) (maintSpecMd etcdMoveLeaderSpecV) false
    (etcdSvcMaintW_entry Γ wl mid H fl ha go!"/etcdserverpb.Maintenance/MoveLeader" _ rfl)) $$ Ha

/-- The same address protocol gives the client Downgrade's RPC (#102 item 10), a predicate of its own as
`moveLeaderService`. -/
theorem downgradeService_of_addr [π : NetProtoGS] (a : GoString) (Γ : DistView)
    (wl : Option KVWl) (mid : w64) (H : w64 → w64 → w32 → IProp GF) (fl : Nat → IProp GF) (ha : Γ.auth = false) :
    etcdAddrAtMaintW (π := π) (Gg := hG.goose_globalGS) a Γ wl mid H fl ⊢
      etcd_dist_client.downgradeService a := by
  iintro #Haddr
  iunfold etcdAddrAtMaintW at Haddr
  icases Haddr with ⟨%σ, #Ha⟩
  iunfold etcd_dist_client.downgradeService
  simp only [isGrpcRpcsMd]
  iapply (isGrpcRpcMd_of_addr (Req := pbDowngradeRequest) (Rep := pbDowngradeResponse)
    a _ (etcdSvcMaintW Γ wl mid H fl) (maintSpecMd etcdDowngradeSpecV) false
    (etcdSvcMaintW_entry Γ wl mid H fl ha go!"/etcdserverpb.Maintenance/Downgrade" _ rfl)) $$ Ha

/-- What the downgrade workload needs of a member's address: Status with no downgrade enabled, and Downgrade. -/
theorem downgradeMember_of_addr [π : NetProtoGS] (a : GoString) (Γ : DistView)
    (wl : Option KVWl) (mid : w64) (H : w64 → w64 → w32 → IProp GF) (fl : Nat → IProp GF) (ha : Γ.auth = false) :
    etcdAddrAtMaintW (π := π) (Gg := hG.goose_globalGS) a Γ wl mid H fl ⊢
      etcd_dist_client.downgradeMember a := by
  iintro #Haddr
  iunfold etcd_dist_client.downgradeMember
  isplitl []
  · iapply (statusRpcs_of_addr a Γ wl mid H fl ha) $$ Haddr
  · iapply (downgradeService_of_addr a Γ wl mid H fl ha) $$ Haddr

theorem serves_maint_of_both (Γ : DistView) (wl : Option KVWl) (mid : w64)
    (H : w64 → w64 → w32 → IProp GF) (fl : Nat → IProp GF) (ha : Γ.auth = false) (c : GrpcSrvCfg GF) :
    grpcServes (etcdSvcW Γ wl mid) c.ics c.sics c.regs c.sregs ∗
      □ grpcServesEnt c.ics c.sics c.regs c.sregs go!"/etcdserverpb.KV/Range" (rangeEntF Γ.kv fl) ∗
      grpcServes (etcdMaintSvc Γ.kv H) c.ics c.sics c.regs c.sregs ⊢
      grpcServes (etcdSvcMaintW Γ wl mid H fl) c.ics c.sics c.regs c.sregs := by
  unfold grpcServes
  iintro ⟨#Hold, #Hrange, #Hnew⟩ !> %name %ent %he
  unfold etcdSvcMaintW at he
  rw [if_pos ha] at he
  by_cases hn : name = go!"/etcdserverpb.KV/Range"
  · rw [if_pos hn] at he
    have he' : rangeEntF Γ.kv fl = ent := Option.some.inj he
    subst he' hn
    iexact Hrange
  rw [if_neg hn] at he
  cases h : etcdSvcW (GF := GF) Γ wl mid name with
  | some e =>
    rw [h] at he
    have he' : e = ent := Option.some.inj he
    subst e
    iapply Hold
    ipureintro; exact h
  | none =>
    rw [h] at he
    iapply Hnew
    ipureintro; exact he

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- Use the constructor and interceptor evidence from the very registration
that supplied the ordinary entries. The client and server use one protocol
indexed by the cluster's committed history. `Range` is served at any floor `fl` the member's reads keep
(`client.rangeFloorOk`, #102 item 9). The serving thread's tokens (`srvGoRes`) come back. -/
theorem Serve_dist.servesOff_maintenanceOn [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [HasExt reflectExt] [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [ErrorStringLeaf]
    (h_kvNR : Serve_dist.kvNR.law (GF := GF) (hG := hG)) (Hms : v3rpc.ServerMethodSets)
    [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)]
    (s : Loc) (ρ : ReqNames) (E : apply.AEnv GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (mid : w64)
    (Γ : DistView) (wl : Option KVWl) (γn : NetNames GF)
    (gs : Loc) (LP : List GoString → IProp GF) (cid mid' : w64) (R : v3rpc.WSrv GF)
    (hauth : Γ.auth = false) (hau : ρ.kv.au = false)
    (hk : kvCongr ρ.rd.kv Γ.kv) (HL : srvLevels (GF := GF))
    (L : IProp GF) [Persistent L] (leaseEntries : ServesLeaseAt s E ρ Γ mid L)
    (kaReady : KaReadyAt s E Γ L)
    (γ : ServerRaftNames) (hm : v3rpc.memberOf γ Γ.kv ρ.rd)
    (hc : apply.chainCompacts ρ.rd.kv.ch0 = true)
    (fl : Nat → IProp GF) :
  (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ kvWlIs ρ.kv wl ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ srvAuthLb s E ∗
      srvRunPool s E ρ.rd ∗ srvRevokeBuilt s E ∗ srvServeFacts s E cfg ∗ L ∗
      srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ∗
      etcdstart.memberReadSlots s ρ.rd ∗ etcdstart.srvPeerCtl γn s mid ∗
      etcdstart.grpcUpMOn ρ.kv.au s E ρ ρ.rd wl gs LP cid mid' R maintenanceAt ∗
      srvVerPool s E ∗ □ v3rpc.defragCallee s iprop(mvcc.api.revRd E.γ true ∗ defragCall s E) ∗ client.rangeFloorOk E fl ∗ etcdhttp.verSrvOk s ={⊤}=∗
    ∃ (c : GrpcSrvCfg GF) (svcs : List GoString),
      grpcSrvNew gs c.ics c.sics svcs c.regs c.sregs ∗ LP svcs ∗ srvGoRes s ∗ ⌜grpcSrvNodup c⌝ ∗
      registrationAt maintenanceAt s E ρ wl c ∗
      grpcServes (etcdSvcMaintW Γ wl mid (hashAnswerOk γ Γ.kv) fl) c.ics c.sics c.regs c.sregs) := by
  iintro ⟨#Pv3, #Psrv, #Hpin, #Hreq, #Hread, #HaLb, #Hrp, #Hrev, #Hsf, #Hlr, #Hcca, Hrr, Hpc,
    Hup, #Hv, #Hdef, #Hfl, #Hver⟩
  -- (#98 Serve_dist lead, 2026-12-19) `servesOff_registered` takes only the peer control's process fact
  ihave Hpc := etcdstart.srvPeerCtl_procOk γn s mid $$ Hpc
  imod Serve_dist.servesOff_registeredOn h_kvNR Hms maintenanceAt s ρ E cfg mid Γ wl γn
      gs LP cid mid' R hauth hau hk HL L leaseEntries kaReady $$ [Hrr Hpc Hup] with
      ⟨%c, %svcs, Hnew, Hlis, Hgo, %Hnd, Hreg, #Hold, #Hrange⟩
  · iframe Hrr Hpc Hup; iframe #
  iunfold registrationAt at Hreg
  ihave #Hall := Hreg
  ihave Hreg := Hall
  icases Hreg with ⟨%C, %q, %pw, %ql, %pc, %pa, %pm, %il, %im, %iu,
    ⟨%hA, %hE, %hregs, %hics⟩, #Hil, #Him, #Hiu, -, #Hm⟩
  imodintro
  iexists c, svcs
  iframe Hnew Hlis Hgo
  isplitr
  · ipureintro; exact Hnd
  ihave #Hrange := Hrange $$ %fl Hfl
  isplitr
  · iunfold registrationAt; iexact Hall
  iapply serves_maint_of_both Γ wl mid (hashAnswerOk γ Γ.kv) fl hauth c $$ [$Hold $Hrange]
  rw [hics]
  iapply maintenance_served_at γ Γ.kv ρ hm (kvSame_of_kvCongr hk) hc s pm C E wl hA hE il im iu
    c.sics c.regs c.sregs q pw ql pc pa hregs HL
  iframe #
  iapply idCred_supply ρ.ids (ReceiptBoundLe.le (GF := GF) (2 ^ 48))

/-- `servesOff_maintenanceOn` on `etcdstart.Serve`'s own listener. -/
theorem Serve_dist.servesOff_maintenance [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [HasExt reflectExt] [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [ErrorStringLeaf]
    (h_kvNR : Serve_dist.kvNR.law (GF := GF) (hG := hG)) (Hms : v3rpc.ServerMethodSets)
    [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)]
    (s : Loc) (a : GoString) (ρ : ReqNames) (E : apply.AEnv GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (mid : w64)
    (Γ : DistView) (wl : Option KVWl) (γn : NetNames GF)
    (gs : Loc) (lis : GoInterface) (cid mid' : w64) (R : v3rpc.WSrv GF)
    (hauth : Γ.auth = false) (hau : ρ.kv.au = false)
    (hk : kvCongr ρ.rd.kv Γ.kv) (HL : srvLevels (GF := GF))
    (L : IProp GF) [Persistent L] (leaseEntries : ServesLeaseAt s E ρ Γ mid L)
    (kaReady : KaReadyAt s E Γ L)
    (γ : ServerRaftNames) (hm : v3rpc.memberOf γ Γ.kv ρ.rd)
    (hc : apply.chainCompacts ρ.rd.kv.ch0 = true)
    (fl : Nat → IProp GF) :
  (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ kvWlIs ρ.kv wl ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ srvAuthLb s E ∗
      srvRunPool s E ρ.rd ∗ srvRevokeBuilt s E ∗ srvServeFacts s E cfg ∗ L ∗
      srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ∗
      etcdstart.memberReadSlots s ρ.rd ∗ etcdstart.srvPeerCtl γn s mid ∗
      etcdstart.grpcUpMAt ρ.kv.au s E ρ ρ.rd wl gs lis a cid mid' R maintenanceAt ∗
      srvVerPool s E ∗ □ v3rpc.defragCallee s iprop(mvcc.api.revRd E.γ true ∗ defragCall s E) ∗ client.rangeFloorOk E fl ∗ etcdhttp.verSrvOk s ={⊤}=∗
    ∃ (c : GrpcSrvCfg GF) (svcs : List GoString),
      grpcSrvNew gs c.ics c.sics svcs c.regs c.sregs ∗ netListenerOpen lis a ∗ srvGoRes s ∗ ⌜grpcSrvNodup c⌝ ∗
      registrationAt maintenanceAt s E ρ wl c ∗
      grpcServes (etcdSvcMaintW Γ wl mid (hashAnswerOk γ Γ.kv) fl) c.ics c.sics c.regs c.sregs) :=
  Serve_dist.servesOff_maintenanceOn h_kvNR Hms s ρ E cfg mid Γ wl γn gs (fun _ => netListenerOpen lis a) cid mid' R hauth hau hk HL
    L leaseEntries kaReady γ hm hc fl

end Perennial.EtcdGrove.etcd_dist
end
