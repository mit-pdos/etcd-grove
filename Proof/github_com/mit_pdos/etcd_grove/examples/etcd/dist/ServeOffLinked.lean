/- Lean-first (no Rocq counterpart).

**`Serve_dist.servesOff.law`, over linked results** (#84 part 2, 2026-12-05; `notes/p2-serve.md` §6): the
law's entries, each from the member's run contracts (linked: this is a linking module, CLAUDE.md "Import
tiers: a proof takes a linked lemma as a law").
* `watchEnt_served`: the auth-off `Watch` entry (no-mode N3 m5a, 2026-12-06: at a member whose store runs, `.on γa`,
  with a create's bound `0`) (`etcdWatchSvc γk mid`), from `v3rpc.etcd_watch_served_chain` and
  `ServeOffWatch.lean`'s member facts.
* `kvEnts_served`: the five KV entries (`etcdKvSvc γk`), from `kvNR.law`'s `grpcRunNRMd`s at the registrations.
* `leaseEnts_served`: the Lease entries (`etcdLeaseSvc γl lm`), from the member's lease run contracts in its mode
  (as `etcdstart.kv_lease_served`'s), weakened to the view's specs (`etcdLease*V_M`, `grpcRunOkMd_mono_with`).
* `Serve_dist.servesOff_law_holds`: the law, the table's entries by kind, at the member id the peer control
  (`srvPeerCtl`) and the server's configuration agree on.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeOffWatch
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeOffLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Results
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ApiResults
public import Proof.go_etcd_io.etcd.client.v3.PerTypeKV
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.ServedLeaseLinked
public import Proof.go_etcd_io.etcd.client.v3.Results

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section served
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **The auth-off `Watch` entry, served by a real member** (see the file header). -/
theorem watchEnt_served [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (s pw : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (C : v3rpc.GrpcCfg GF) (R : v3rpc.WSrv GF)
    (mid : w64) (γk : KVNames) (ics : List GoFunc) (ims is : GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface))
    (hRs : R.s = s) (hRE : R.E = E) (hRw : R.wsl = C.wsl) (hmid : R.mid = mid)
    (hk : kvCongr γr.kv γk)
    (Hsreg : v3rpc.watchSReg pw ∈ sregs) (Hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (Htb : threadBound GF ≤ Int.toNat sync.rwmutex.actualMaxReaders) (HL : srvLevels (GF := GF))
    (Hms : v3rpc.ServerMethodSets) (hrb : receiptBound GF ≤ 2 ^ 62) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isServerReadM false s E γr ∗ srvServeFacts s E cfg ∗ v3rpc.grpcCfgOk s C ∗
        v3rpc.isWatchServer pw R ∗ srvStreamInterceptorOk ims iprop(True) ∗
        srvStreamInterceptorWOk is (levelTok 0) ∗ srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        auth.authPubLbM E.authMode 0 ⊢
      grpcServesEnt ics [ims, is] regs sregs go!"/etcdserverpb.Watch/Watch"
        (.stream ⟨watchReqWire, watchRespWire, watchUpV, etcdWatchDnV (GF := GF) γk mid,
          etcdWatchSpecV (GF := GF) γk mid⟩) := by
  iintro ⟨#Pv3, #Hrd, #Hsf, #Hcfg, #Hws, #Hims, #His, #Hrev, #Hrp, #Hpub⟩
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  have Hp := mvcc.api.mvccApi_persistent_law_holds (GF := GF)
  have Hr := mvcc.api.mvccApi_mvccState_reachable_law_holds (GF := GF)
  haveI := v3rpc.srvWOk_persistent Hp (etcdstart.srvWOf E γr false) R.wsl v3rpc.wsN
  ihave #HWok : v3rpc.srvWOk (etcdstart.srvWOf E γr false) R.wsl v3rpc.wsN $$ []
  · rw [hRw]
    iapply (etcdstart.srvWOk_of_up Hp Hr s E γr cfg C hrb)
    iframe #
  ihave #Hsat := watchSrvAtV_of_member γk mid s pw E γr R hmid hRE hk $$ [Hrd Hws]
  · iframe #
  subst hRs hRE
  ihave #Hwr := v3rpc.etcd_watch_served_chain pw R (etcdstart.srvWOf R.E γr false) ims is γr rfl Htb HL
    Hms.watch_impl $$ []
  · iframe #
  ihave #Hst := BigSepL.bigSepL_singleton.1 $$ Hwr
  icases Hst with ⟨#Hrun, #Hspec⟩
  unfold grpcServesEnt
  isplitr
  · ipureintro
    intro h
    have hw : (v3rpc.watchSReg pw).1 ∈ sregs.map Prod.fst := List.mem_map_of_mem Hsreg
    rw [List.map_append] at Hnd
    exact (List.nodup_append.mp Hnd).2.2 _ h _ hw rfl
  iintro %mh %srv %Hmem
  have Hs' : (go!"/etcdserverpb.Watch/Watch", functions go_etcd_io.etcd.api.v3.etcdserverpb._Watch_Watch_Handler [],
      interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.watchServer.ty) #pw) ∈ sregs := Hsreg
  obtain ⟨hmh, hsrv⟩ := grpc_sregs_unique regs sregs _ _ _ _ _ Hnd Hmem Hs'
  subst hmh hsrv
  try simp only [v3rpc.watchMethod] at *
  iexists v3rpc.pbWatchRequestT, v3rpc.pbWatchResponseT, watchUpV, etcdWatchDnV (GF := GF) γk mid,
    etcdWatchSpecV (GF := GF) γk mid, v3rpc.watchUp R,
    (fun md => v3rpc.watchSpec R (etcdstart.srvWOf R.E γr false) (auth.mdTokenOf md)),
    (fun md γs => v3rpc.watchDn γs R (etcdstart.srvWOf R.E γr false) (auth.mdTokenOf md))
  isplitr
  · ipureintro
    exact ⟨v3rpc.pbWatchRequestT_reg, v3rpc.pbWatchResponseT_reg, rfl⟩
  isplitr
  · iintro !> %i %m Hu
    iapply (watchUp_zero R i m) $$ Hpub Hu
  isplitr
  · iexact Hspec
  isplitr
  · simp only []
    iintro !> %md %γ %j %m Hd
    iapply (etcdWatchDnV_of γk mid md γ R (etcdstart.srvWOf R.E γr false) j m)
    iframe Hsat
    iapply (watchDn_true γ R (etcdstart.srvWOf R.E γr false) (auth.mdTokenOf md) j m) $$ Hd
  iexact Hrun

/-- (#90 E2, ledger Session 53) **The view's keep-alive content gives the member's** (`leaseKAUpV` to `kaUp`): the
bounds `0` from the published-index and lessor lower bounds at `0`, the real-time bound at the heap's global names, and
the grant seen at names `kvCongr` to the member's (`grantSeenK` reads only `lt`). -/
theorem kaUp_of_view (E : apply.AEnv GF) (γl : GName) (γk γk' : KVNames) (hk : kvCongr γk' γk) (j : Nat)
    (q : KaReqM) :
    auth.authPubLbM E.authMode 0 ∗ lease.lessorLb γl 0 ∗ leaseKAUpV (GF := GF) γk j q ⊢
      v3rpc.kaUp E γl γk' j q := by
  have hg : grantSeenK (GF := GF) γk q.id = grantSeenK γk' q.id := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ht⟩ := hk
    unfold grantSeenK; rw [ht]
  have hrt : realTimeLbXG (GF := GF) q.oτ ⊢ lease.realTimeLbX q.oτ := by
    cases q.oτ with
    | none => unfold lease.realTimeLbX; iintro -; itrivial
    | some τ0 =>
      unfold realTimeLbXG lease.realTimeLbX lease.reachedBy
      iintro H; iexact H
  unfold leaseKAUpV
  iintro ⟨#Hpub, #Hlb, %hq, Hrt, #Hg⟩
  obtain ⟨hnb, hmb⟩ := hq
  iunfold v3rpc.kaUp
  rw [hnb, hmb, ← hg]
  isplitr
  · imodintro; iexact Hpub
  isplitr
  · imodintro; iexact Hlb
  isplitl [Hrt]
  · iapply hrt; iexact Hrt
  imodintro
  iintro %hs -
  iapply Hg
  ipureintro; exact hs

/-- (#90 E2, ledger Session 53) **The member's keep-alive response content gives the view's** (`kaDn` to
`etcdLeaseKADnV`), at a member with auth off (`leaseEndedK`'s `au = true` disjunct refuted) in the revocable mode: the
revoke right and the expiry evidence at names `kvCongr` to the member's, and the renewal's promise as a
`validUntilK` (`∃ e, validUntilUnderK`, `validUntilUnderK_kvCongr`). -/
theorem kaDnV_of_kaDn (s : Loc) (E : apply.AEnv GF) (γl : GName) (γk γk' : KVNames) (hk : kvCongr γk' γk)
    (hau : γk'.au = false) (hlm : γk'.lm = .revocable) (md : GrpcMd) (γs : StreamNames)
    (tok : Option GoString) (j : Nat) (r : w64 × w64) :
    v3rpc.kaDn s E γl γk' γs tok j r ⊢ etcdLeaseKADnV (GF := GF) γk md γs j r := by
  have hrt : revokeTokK (GF := GF) γk' = revokeTokK γk := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -, -⟩ := hk
    funext id; unfold revokeTokK; rw [h]
  have hc : γk'.clk = γk.clk := hk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hex : expiryEvK (GF := GF) γk' = expiryEvK γk := by
    funext id
    unfold expiryEvK validUntilK realTimeLbK
    simp only [validUntilUnderK_kvCongr_eq hk, hc]
  unfold v3rpc.kaDn etcdLeaseKADnV kaUpAtV
  iintro ⟨%q, #Hup, %hid, Hr⟩
  iexists q
  iunfold upAt at Hup
  isplitr
  · iexact Hup
  isplitr
  · ipureintro; exact hid
  icases Hr with (⟨%h0, #Hend⟩ | ⟨%hpos, -, #Hp⟩)
  · ileft
    isplitr
    · ipureintro; exact h0
    imodintro
    iintro %hs
    ihave #He := Hend $$ %hs %hlm
    iunfold v3rpc.leaseEndedK at He
    icases He with (%hau' | #He)
    · exact absurd (hau.symm.trans hau') Bool.false_ne_true
    · iunfold etcd_dist.leaseEndedK
      rw [← hrt, ← hex]
      imodintro
      iexact He
  · iright
    isplitr
    · ipureintro; exact hpos
    iunfold v3rpc.renewPromise at Hp
    imodintro
    iintro %hs3 %τ0 %hτ
    ihave ⟨%e, #Hv⟩ := Hp $$ %hlm %hs3 %τ0 %hτ
    iunfold validUntilK
    iexists e
    iapply (validUntilUnderK_kvCongr hk)
    iexact Hv

/-- (#90 E2, ledger Session 53) **The auth-off `LeaseKeepAlive` entry, served by a real member** (as
`watchEnt_served`): the member's keep-alive chain (`v3rpc.etcd_ka_served_chain`) at its registration
(`v3rpc.leaseSReg q`), the view's content converted to the member's (`kaUp_of_view`) and back (`kaDnV_of_kaDn`). -/
theorem kaEnt_served [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (q lp s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (γl : GName) (γk : KVNames) (ics : List GoFunc) (ims is : GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface))
    (hk : kvCongr ρ.kv γk) (hau : ρ.kv.au = false) (hlm : ρ.kv.lm = .revocable)
    (Hsreg : v3rpc.leaseSReg q ∈ sregs) (Hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (hT : threadBound GF ≤ 2 ^ 30 - 1) (HL : srvLevels (GF := GF)) (hρ : ρ.rd = γr)
    (hlr : ρ.raft.raft.lr = true)
    (hA : A.revR = mvcc.api.mvccReaders E.γ 1) (Hms : v3rpc.ServerMethodSets) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.quotaLeaseServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩ s ∗
        v3rpc.leaseServerAt lp s A cid mid ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthAt s E ∗
        srvAuthLeaseLb s E ∗ srvLessorRd s γl ∗ lease.lessorRdPool γl ∗ srvPeerRt s ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        srvStreamInterceptorOk ims iprop(True) ∗ srvStreamInterceptorWOk is (levelTok 0) ∗
        auth.authPubLbM E.authMode 0 ∗ lease.lessorLb γl 0 ⊢
      □ grpcServesEnt ics [ims, is] regs sregs go!"/etcdserverpb.Lease/LeaseKeepAlive"
        (.stream ⟨leaseKAReqWire, leaseKARespWire, leaseKAUpV (GF := GF) γk,
          etcdLeaseKADnV (GF := GF) γk, etcdLeaseKASpecV (GF := GF) γk⟩) := by
  iintro ⟨#Pv3, #Psrv, #Hq, #Hat, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #Hb, #Hrp, #Hims, #His, #Hpub, #Hlb⟩
  imodintro
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hkr := v3rpc.etcd_ka_served_chain q lp s A cid mid E ρ γr γl ims is hT HL hρ hlr hA Hms.lease_impl $$ []
  · iframe #
  ihave #Hst := BigSepL.bigSepL_singleton.1 $$ Hkr
  icases Hst with ⟨#Hrun, #Hspec⟩
  unfold grpcServesEnt
  isplitr
  · ipureintro
    intro h
    have hw : (v3rpc.leaseSReg q).1 ∈ sregs.map Prod.fst := List.mem_map_of_mem Hsreg
    rw [List.map_append] at Hnd
    exact (List.nodup_append.mp Hnd).2.2 _ h _ hw rfl
  iintro %mh %srv %Hmem
  have Hs' : (go!"/etcdserverpb.Lease/LeaseKeepAlive",
      functions go_etcd_io.etcd.api.v3.etcdserverpb._Lease_LeaseKeepAlive_Handler [],
      interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q) ∈ sregs := Hsreg
  obtain ⟨hmh, hsrv⟩ := grpc_sregs_unique regs sregs _ _ _ _ _ Hnd Hmem Hs'
  subst hmh hsrv
  try simp only [v3rpc.kaMethod] at *
  iexists pbLeaseKeepAliveRequestT, pbLeaseKeepAliveResponseT, leaseKAUpV (GF := GF) γk,
    etcdLeaseKADnV (GF := GF) γk, etcdLeaseKASpecV (GF := GF) γk,
    v3rpc.kaUp E γl ρ.kv, (fun md => v3rpc.kaSpec s E γl ρ.kv (auth.mdTokenOf md)),
    (fun md γs => v3rpc.kaDn s E γl ρ.kv γs (auth.mdTokenOf md))
  isplitr
  · ipureintro
    exact ⟨pbLeaseKeepAliveRequestT_reg, pbLeaseKeepAliveResponseT_reg, rfl⟩
  isplitr
  · iintro !> %i %m Hu
    iapply (kaUp_of_view E γl γk ρ.kv hk i m)
    iframe #
    iexact Hu
  isplitr
  · iexact Hspec
  isplitr
  · iintro !> %md %γ %j %m Hd
    iapply (kaDnV_of_kaDn s E γl γk ρ.kv hk hau hlm md γ (auth.mdTokenOf md) j m) $$ Hd
  iexact Hrun

/-- **A registered unary method that never refuses serves its entry** (flagged `nr`): its name is no stream's
(the joint `Nodup`), every registration of the name is this one (`grpc_regs_unique`), at its registered models. -/
theorem unaryNREnt_served (ics sics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface))
    (name : GoString) (mh : GoFunc) (srv : GoInterface) (Req Rep : ProtoMsgT GF)
    (Rq Rp : ProtoMsg GF) (Spec : GrpcSpecMd Rq Rp)
    (hq : Req.toProtoMsg = Rq) (hp : Rep.toProtoMsg = Rp)
    (hReq : grpcReqModelOf GF Req.ty = some Req) (hRep : grpcRepModelOf GF Rep.ty = some Rep)
    (hmem : (name, mh, srv) ∈ regs) (hnd : ((regs ++ sregs).map Prod.fst).Nodup) :
    grpcRunNRMd #mh srv ics Spec ⊢
      grpcServesEnt ics sics regs sregs name (.unary ⟨Rq.wire, Rp.wire, Spec, true⟩) := by
  subst hq hp
  iintro #H
  simp only [grpcServesEnt]
  isplitr
  · ipureintro
    intro hs
    rw [List.map_append] at hnd
    exact (List.nodup_append.mp hnd).2.2 name (List.mem_map.2 ⟨_, hmem, rfl⟩) name hs rfl
  iintro %mh' %srv' %hin
  obtain ⟨rfl, rfl⟩ := grpc_regs_unique regs sregs name mh mh' srv srv' hnd hmem hin
  iexists Req, Rep, Spec, true
  isplitr
  · ipureintro
    exact ⟨hReq, hRep, rfl⟩
  simp only [↓reduceIte]
  iexact H

/-- **The auth-off KV entries, served** (`etcdKvSvc γk`'s five): from the five handlers' no-refusal run contracts
(`Serve_dist.kvNR.law`'s conclusion) at the registrations `kvRegs q` the server made. -/
theorem kvEnts_served (γk : KVNames) (wl : Option KVWl) (q : Loc) (il im iu : GoFunc) (sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface)) (Hkv : ∀ x ∈ v3rpc.kvRegs q, x ∈ regs)
    (hnd : ((regs ++ sregs).map Prod.fst).Nodup) (name : GoString) (ent : GrpcSvcEntry GF)
    (he : etcdKvSvcW (GF := GF) γk wl name = some ent) :
    □ (grpcRunNRMd (Req := pbPutRequest) (Rep := pbPutResponse)
          (@! go_etcd_io.etcd.api.v3.etcdserverpb._KV_Put_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
          (client.etcdPutSpecVW (GF := GF) γk wl) ∗
        grpcRunNRMd (Req := pbRangeRequest) (Rep := pbRangeResponse)
          (@! go_etcd_io.etcd.api.v3.etcdserverpb._KV_Range_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
          (client.etcdRangeSpecV (GF := GF) γk) ∗
        grpcRunNRMd (Req := pbDeleteRangeRequest) (Rep := pbDeleteRangeResponse)
          (@! go_etcd_io.etcd.api.v3.etcdserverpb._KV_DeleteRange_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
          (client.etcdDeleteSpecVW (GF := GF) γk wl) ∗
        grpcRunNRMd (Req := pbTxnRequest) (Rep := pbTxnResponse)
          (@! go_etcd_io.etcd.api.v3.etcdserverpb._KV_Txn_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
          (client.etcdTxnSpecVLW (GF := GF) γk wl) ∗
        grpcRunNRMd (Req := pbCompactionRequest) (Rep := pbCompactionResponse)
          (@! go_etcd_io.etcd.api.v3.etcdserverpb._KV_Compact_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
          (client.etcdCompactSpecV (GF := GF) γk)) ⊢
      grpcServesEnt [il, im, iu] sics regs sregs name ent := by
  unfold etcdKvSvcW at he
  split at he
  · subst_vars
    cases he
    have hm : (go!"/etcdserverpb.KV/Put", functions go_etcd_io.etcd.api.v3.etcdserverpb._KV_Put_Handler [],
        interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) ∈ regs :=
      Hkv _ (by simp [v3rpc.kvRegs])
    refine .trans ?_ (unaryNREnt_served [il, im, iu] sics regs sregs _ _ _ pbPutRequestT pbPutResponseT
      pbPutRequest pbPutResponse (client.etcdPutSpecVW (GF := GF) γk wl) rfl rfl pbPutRequestT_reg pbPutResponseT_reg hm hnd)
    iintro #⟨#H1, -, -, -, -⟩
    iexact H1
  split at he
  · subst_vars
    cases he
    have hm : (go!"/etcdserverpb.KV/Range", functions go_etcd_io.etcd.api.v3.etcdserverpb._KV_Range_Handler [],
        interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) ∈ regs :=
      Hkv _ (by simp [v3rpc.kvRegs])
    refine .trans ?_ (unaryNREnt_served [il, im, iu] sics regs sregs _ _ _ pbRangeRequestT pbRangeResponseT
      pbRangeRequest pbRangeResponse (client.etcdRangeSpecV (GF := GF) γk) rfl rfl pbRangeRequestT_reg pbRangeResponseT_reg hm hnd)
    iintro #⟨-, #H2, -, -, -⟩
    iexact H2
  split at he
  · subst_vars
    cases he
    have hm : (go!"/etcdserverpb.KV/DeleteRange", functions go_etcd_io.etcd.api.v3.etcdserverpb._KV_DeleteRange_Handler [],
        interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) ∈ regs :=
      Hkv _ (by simp [v3rpc.kvRegs])
    refine .trans ?_ (unaryNREnt_served [il, im, iu] sics regs sregs _ _ _ pbDeleteRangeRequestT pbDeleteRangeResponseT
      pbDeleteRangeRequest pbDeleteRangeResponse (client.etcdDeleteSpecVW (GF := GF) γk wl) rfl rfl pbDeleteRangeRequestT_reg pbDeleteRangeResponseT_reg hm hnd)
    iintro #⟨-, -, #H3, -, -⟩
    iexact H3
  split at he
  · subst_vars
    cases he
    have hm : (go!"/etcdserverpb.KV/Txn", functions go_etcd_io.etcd.api.v3.etcdserverpb._KV_Txn_Handler [],
        interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) ∈ regs :=
      Hkv _ (by simp [v3rpc.kvRegs])
    refine .trans ?_ (unaryNREnt_served [il, im, iu] sics regs sregs _ _ _ pbTxnRequestT pbTxnResponseT
      pbTxnRequest pbTxnResponse (client.etcdTxnSpecVLW (GF := GF) γk wl) rfl rfl pbTxnRequestT_reg pbTxnResponseT_reg hm hnd)
    iintro #⟨-, -, -, #H4, -⟩
    iexact H4
  split at he
  · subst_vars
    cases he
    have hm : (go!"/etcdserverpb.KV/Compact", functions go_etcd_io.etcd.api.v3.etcdserverpb._KV_Compact_Handler [],
        interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) ∈ regs :=
      Hkv _ (by simp [v3rpc.kvRegs])
    refine .trans ?_ (unaryNREnt_served [il, im, iu] sics regs sregs _ _ _ pbCompactionRequestT pbCompactionResponseT
      pbCompactionRequest pbCompactionResponse (client.etcdCompactSpecV (GF := GF) γk) rfl rfl pbCompactionRequestT_reg pbCompactionResponseT_reg hm hnd)
    iintro #⟨-, -, -, -, #H5⟩
    iexact H5
  cases he

-- BEGIN LEASE
/-- A run contract at a spec is one at a spec that gives it with the persistent `P` (`grpcRunOkMd_mono`
with a context). -/
theorem grpcRunOkMd_mono_with {Req Rep : ProtoMsg GF} (mh : val) (srv : GoInterface)
    (ics : List GoFunc) (P : IProp GF) [Persistent P] (S S' : GrpcSpecMd Req Rep)
    (h : ∀ md m Φ Ψe, P ∗ S' md m Φ Ψe ⊢ S md m Φ Ψe) :
    P ∗ grpcRunOkMd mh srv ics S ⊢ grpcRunOkMd mh srv ics S' := by
  iintro ⟨#HP, #Hm⟩
  unfold grpcRunOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨HT, Hlc, Hctx, Hrc, Hd, Hch, HSpec⟩ HΨ
  iapply Hm $$ %m %Φ %Ψe %ci %cd %dec %ui [HT Hlc Hctx Hrc Hd Hch HSpec] HΨ
  iframe
  iunfold grpcSpecAt at HSpec
  icases HSpec with ⟨%md, #Hmd, H⟩
  iunfold grpcSpecAt
  iexists md
  iframe Hmd
  iapply (h md m Φ Ψe)
  isplitl []
  · iexact HP
  · iexact H

/-- A plain view spec `X` gives a plain member spec `Y` at every metadata, if it does with `P`. -/
theorem leaseSpecMd_mono {Rq Rp : ProtoMsg GF} (P : IProp GF) [Persistent P]
    (X Y : Rq.M → (Rp.M → IProp GF) → IProp GF) (h : ∀ m Φ, P ∗ X m Φ ⊢ Y m Φ) (md : GrpcMd) (m : Rq.M)
    (Φ : Rp.M → IProp GF) (Ψe : GoString → IProp GF) :
    P ∗ leaseSpecMd (GF := GF) X md m Φ Ψe ⊢ GrpcSpec.md Y md m Φ Ψe := by
  simp only [leaseSpecMd, GrpcSpec.md]
  iintro ⟨#HP, H, #Hd⟩
  isplitl [H]
  · iapply (h m Φ)
    isplitl []
    · iexact HP
    · iexact H
  · iexact Hd

/-- **A unary entry not flagged `nr`, served** from its handler's run contract at a spec the entry's
gives with `P` (as `unaryNREnt_served`). -/
theorem leaseEnt_served (ics sics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface))
    (name : GoString) (mh : GoFunc) (srv : GoInterface) (Req Rep : ProtoMsgT GF)
    (Rq Rp : ProtoMsg GF) (hq : Req.toProtoMsg = Rq) (hp : Rep.toProtoMsg = Rp)
    (P : IProp GF) [Persistent P] (S S' : GrpcSpecMd Rq Rp)
    (h : ∀ md m Φ Ψe, P ∗ S' md m Φ Ψe ⊢ S md m Φ Ψe)
    (hReq : grpcReqModelOf GF Req.ty = some Req) (hRep : grpcRepModelOf GF Rep.ty = some Rep)
    (hmem : (name, mh, srv) ∈ regs) (hnd : ((regs ++ sregs).map Prod.fst).Nodup) :
    P ∗ grpcRunOkMd #mh srv ics S ⊢
      grpcServesEnt ics sics regs sregs name (.unary ⟨Rq.wire, Rp.wire, S', false⟩) := by
  subst hq hp
  iintro #H
  ihave #H := grpcRunOkMd_mono_with #mh srv ics P S S' h $$ H
  simp only [grpcServesEnt]
  isplitr
  · ipureintro
    intro hs
    rw [List.map_append] at hnd
    exact (List.nodup_append.mp hnd).2.2 name (List.mem_map.2 ⟨_, hmem, rfl⟩) name hs rfl
  iintro %mh' %srv' %hin
  obtain ⟨rfl, rfl⟩ := grpc_regs_unique regs sregs name mh mh' srv srv' hnd hmem hin
  iexists Req, Rep, S', false
  isplitr
  · ipureintro
    exact ⟨hReq, hRep, rfl⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  iexact H

/-- The `*quotaLeaseServer` `ql`'s registration of the Lease method `X`. -/
abbrev leaseReg (ql : Loc) (name : GoString) (h : GoFunc) : GoString × GoFunc × GoInterface :=
  (name, h, interface.mkOk (go.GoType.PointerType
    go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql)

/-- The `LeaseTimeToLive` handler's run contract at `S`. -/
abbrev ttlRun (ql : Loc) (ics : List GoFunc)
    (S : GrpcSpecMd (GF := GF) pbLeaseTimeToLiveRequest pbLeaseTimeToLiveResponse) : IProp GF :=
  grpcRunOkMd (Req := pbLeaseTimeToLiveRequest) (Rep := pbLeaseTimeToLiveResponse)
    (@! go_etcd_io.etcd.api.v3.etcdserverpb._Lease_LeaseTimeToLive_Handler)
    (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql) ics S

/-- The `LeaseLeases` handler's run contract at `S`. -/
abbrev leasesRun (ql : Loc) (ics : List GoFunc)
    (S : GrpcSpecMd (GF := GF) pbLeaseLeasesRequest pbLeaseLeasesResponse) : IProp GF :=
  grpcRunOkMd (Req := pbLeaseLeasesRequest) (Rep := pbLeaseLeasesResponse)
    (@! go_etcd_io.etcd.api.v3.etcdserverpb._Lease_LeaseLeases_Handler)
    (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql) ics S

/-- The `LeaseGrant` handler's run contract at `S`. -/
abbrev grantRun (ql : Loc) (ics : List GoFunc)
    (S : GrpcSpecMd (GF := GF) pbLeaseGrantRequest pbLeaseGrantResponse) : IProp GF :=
  grpcRunOkMd (Req := pbLeaseGrantRequest) (Rep := pbLeaseGrantResponse)
    (@! go_etcd_io.etcd.api.v3.etcdserverpb._Lease_LeaseGrant_Handler)
    (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql) ics S

/-- (#90 D3 (2c)) The `LeaseRevoke` handler's run contract at `S`. -/
abbrev revokeRun (ql : Loc) (ics : List GoFunc)
    (S : GrpcSpecMd (GF := GF) pbLeaseRevokeRequest pbLeaseRevokeResponse) : IProp GF :=
  grpcRunOkMd (Req := pbLeaseRevokeRequest) (Rep := pbLeaseRevokeResponse)
    (@! go_etcd_io.etcd.api.v3.etcdserverpb._Lease_LeaseRevoke_Handler)
    (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql) ics S

theorem revokeEnt_served (γl : GName) (ql : Loc) (ics sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface))
    (HLr : ∀ x ∈ v3rpc.leaseRegs ql, x ∈ regs) (hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (X : w64 → (LeaseRevokeRespM → IProp GF) → IProp GF)
    (S : GrpcSpecMd (GF := GF) pbLeaseRevokeRequest pbLeaseRevokeResponse)
    (h : ∀ md m Φ Ψe, lease.lessorLb γl 0 ∗ leaseSpecMd (GF := GF) X md m Φ Ψe ⊢ S md m Φ Ψe) :
    lease.lessorLb γl 0 ∗ revokeRun ql ics S ⊢
      grpcServesEnt ics sics regs sregs go!"/etcdserverpb.Lease/LeaseRevoke"
        (.unary ⟨leaseRevokeReqWire, leaseRevokeRespWire, leaseSpecMd X, false⟩) :=
  leaseEnt_served ics sics regs sregs _ _ _ pbLeaseRevokeRequestT pbLeaseRevokeResponseT
    pbLeaseRevokeRequest pbLeaseRevokeResponse rfl rfl (lease.lessorLb γl 0) S
    (leaseSpecMd X) h pbLeaseRevokeRequestT_reg pbLeaseRevokeResponseT_reg
    (HLr _ (by simp [v3rpc.leaseRegs])) hnd

theorem ttlEnt_served (γl : GName) (ql : Loc) (ics sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface))
    (HLr : ∀ x ∈ v3rpc.leaseRegs ql, x ∈ regs) (hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (S : GrpcSpecMd (GF := GF) pbLeaseTimeToLiveRequest pbLeaseTimeToLiveResponse)
    (h : ∀ md m Φ Ψe, lease.lessorLb γl 0 ∗ leaseSpecMd (GF := GF) etcdLeaseTTLSpecV md m Φ Ψe ⊢ S md m Φ Ψe) :
    lease.lessorLb γl 0 ∗ ttlRun ql ics S ⊢
      grpcServesEnt ics sics regs sregs go!"/etcdserverpb.Lease/LeaseTimeToLive"
        (.unary ⟨leaseTTLReqWire, leaseTTLRespWire, leaseSpecMd etcdLeaseTTLSpecV, false⟩) :=
  leaseEnt_served ics sics regs sregs _ _ _ pbLeaseTimeToLiveRequestT pbLeaseTimeToLiveResponseT
    pbLeaseTimeToLiveRequest pbLeaseTimeToLiveResponse rfl rfl (lease.lessorLb γl 0) S
    (leaseSpecMd etcdLeaseTTLSpecV) h pbLeaseTimeToLiveRequestT_reg pbLeaseTimeToLiveResponseT_reg
    (HLr _ (by simp [v3rpc.leaseRegs])) hnd

theorem leasesEnt_served (γl : GName) (ql : Loc) (ics sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface))
    (HLr : ∀ x ∈ v3rpc.leaseRegs ql, x ∈ regs) (hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (X : Unit → (LeaseLeasesRespM → IProp GF) → IProp GF)
    (S : GrpcSpecMd (GF := GF) pbLeaseLeasesRequest pbLeaseLeasesResponse)
    (h : ∀ md m Φ Ψe, lease.lessorLb γl 0 ∗ leaseSpecMd (GF := GF) X md m Φ Ψe ⊢ S md m Φ Ψe) :
    lease.lessorLb γl 0 ∗ leasesRun ql ics S ⊢
      grpcServesEnt ics sics regs sregs go!"/etcdserverpb.Lease/LeaseLeases"
        (.unary ⟨leaseLeasesReqWire, leaseLeasesRespWire, leaseSpecMd X, false⟩) :=
  leaseEnt_served ics sics regs sregs _ _ _ pbLeaseLeasesRequestT pbLeaseLeasesResponseT
    pbLeaseLeasesRequest pbLeaseLeasesResponse rfl rfl (lease.lessorLb γl 0) S
    (leaseSpecMd X) h pbLeaseLeasesRequestT_reg pbLeaseLeasesResponseT_reg
    (HLr _ (by simp [v3rpc.leaseRegs])) hnd

theorem grantEnt_served (γl : GName) (ql : Loc) (ics sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface))
    (HLr : ∀ x ∈ v3rpc.leaseRegs ql, x ∈ regs) (hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (X : w64 × w64 → (LeaseGrantRespM → IProp GF) → IProp GF)
    (S : GrpcSpecMd (GF := GF) pbLeaseGrantRequest pbLeaseGrantResponse)
    (h : ∀ md m Φ Ψe, lease.lessorLb γl 0 ∗ leaseSpecMd (GF := GF) X md m Φ Ψe ⊢ S md m Φ Ψe) :
    lease.lessorLb γl 0 ∗ grantRun ql ics S ⊢
      grpcServesEnt ics sics regs sregs go!"/etcdserverpb.Lease/LeaseGrant"
        (.unary ⟨leaseGrantReqWire, leaseGrantRespWire, leaseSpecMd X, false⟩) :=
  leaseEnt_served ics sics regs sregs _ _ _ pbLeaseGrantRequestT pbLeaseGrantResponseT
    pbLeaseGrantRequest pbLeaseGrantResponse rfl rfl (lease.lessorLb γl 0) S
    (leaseSpecMd X) h pbLeaseGrantRequestT_reg pbLeaseGrantResponseT_reg
    (HLr _ (by simp [v3rpc.leaseRegs])) hnd

/-- The TTL view spec gives the member's mode-`none`/`mono` spec. -/
theorem ttlV_W (γl : GName) (md : GrpcMd) (m : w64 × Bool) (Φ : LeaseTTLRespM → IProp GF)
    (Ψe : GoString → IProp GF) :
    lease.lessorLb γl 0 ∗ leaseSpecMd (GF := GF) etcdLeaseTTLSpecV md m Φ Ψe ⊢
      GrpcSpec.md (etcdLeaseTTLSpec (GF := GF)) md m Φ Ψe :=
  leaseSpecMd_mono (Rq := pbLeaseTimeToLiveRequest) (Rp := pbLeaseTimeToLiveResponse) _ etcdLeaseTTLSpecV
    etcdLeaseTTLSpec (fun _ _ => by
    unfold etcdLeaseTTLSpec etcdLeaseTTLSpecW etcdLeaseTTLSpecV
    iintro ⟨-, H⟩
    iexact H) md m Φ Ψe

/-- **The auth-off Lease entries in the mode `lm`, served** (`etcdLeaseSvc γl lm`): from the handlers'
run contracts at the member's specs, the view's from them (`etcdLease*V_M`) with the lessor's lower
bound `0`. -/
theorem leaseEnts_none (γl : GName) (ql : Loc) (ics sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface))
    (HLr : ∀ x ∈ v3rpc.leaseRegs ql, x ∈ regs) (hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (γk : KVNames) (name : GoString) (ent : GrpcSvcEntry GF)
    (he : etcdLeaseSvc (GF := GF) γl γk .none name = some ent) :
    □ (lease.lessorLb γl 0 ∗ ttlRun ql ics (GrpcSpec.md etcdLeaseTTLSpec) ∗
        leasesRun ql ics (GrpcSpec.md etcdLeaseLeasesSpecAny)) ⊢
      grpcServesEnt ics sics regs sregs name ent := by
  unfold etcdLeaseSvc at he
  split at he
  · simp at he
  split at he
  · subst_vars
    simp only [Option.some.injEq] at he
    subst he
    refine .trans ?_ (leasesEnt_served γl ql ics sics regs sregs HLr hnd _ _ (leaseSpecMd_mono (Rq := pbLeaseLeasesRequest) (Rp := pbLeaseLeasesResponse) _
      etcdLeaseLeasesSpecAnyW etcdLeaseLeasesSpecAny
      (fun _ _ => by unfold etcdLeaseLeasesSpecAny; iintro ⟨-, H⟩; iexact H)))
    iintro #⟨#Hlb, -, #H⟩
    iframe #
  split at he
  · subst_vars
    simp only [Option.some.injEq] at he
    subst he
    refine .trans ?_ (ttlEnt_served γl ql ics sics regs sregs HLr hnd _ (ttlV_W γl))
    iintro #⟨#Hlb, #H, -⟩
    iframe #
  split at he <;> simp at he

theorem leaseEnts_mono [EM : EtcdModel GF] (γl : GName) (ql : Loc) (ics sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface))
    (HLr : ∀ x ∈ v3rpc.leaseRegs ql, x ∈ regs) (hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (γk γk' : KVNames) (hk : kvCongr γk' γk)
    (name : GoString) (ent : GrpcSvcEntry GF) (he : etcdLeaseSvc (GF := GF) γl γk .mono name = some ent) :
    □ (lease.lessorLb γl 0 ∗ ttlRun ql ics (GrpcSpec.md etcdLeaseTTLSpec) ∗
        leasesRun ql ics (GrpcSpec.md (etcdLeaseLeasesSpec γl)) ∗
        grantRun ql ics (GrpcSpec.md (leaseRightPre γk' (etcdLeaseGrantSpec γl)))) ⊢
      grpcServesEnt ics sics regs sregs name ent := by
  unfold etcdLeaseSvc at he
  split at he
  · subst_vars
    simp only [Option.some.injEq] at he
    subst he
    refine .trans ?_ (grantEnt_served γl ql ics sics regs sregs HLr hnd _ _ (leaseSpecMd_mono (Rq := pbLeaseGrantRequest) (Rp := pbLeaseGrantResponse) _
      (etcdLeaseGrantSpecV γl γk) (leaseRightPre γk' (etcdLeaseGrantSpec γl))
      (fun m Φ => by
        have h := etcdLeaseGrantSpecV_M (Gg := hG.goose_globalGS) γl γk γk' hk m Φ
        unfold leaseRightPre at h
        unfold etcdLeaseGrantSpec leaseRightPre
        iintro ⟨-, H⟩
        iapply h $$ H)))
    iintro #⟨#Hlb, -, -, #H⟩
    iframe #
  split at he
  · subst_vars
    simp only [Option.some.injEq] at he
    subst he
    refine .trans ?_ (leasesEnt_served γl ql ics sics regs sregs HLr hnd _ _ (leaseSpecMd_mono (Rq := pbLeaseLeasesRequest) (Rp := pbLeaseLeasesResponse) _
      (etcdLeaseLeasesSpecW γl) (etcdLeaseLeasesSpec γl)
      (fun _ _ => by unfold etcdLeaseLeasesSpec; iintro ⟨-, H⟩; iexact H)))
    iintro #⟨#Hlb, -, #H, -⟩
    iframe #
  split at he
  · subst_vars
    simp only [Option.some.injEq] at he
    subst he
    refine .trans ?_ (ttlEnt_served γl ql ics sics regs sregs HLr hnd _ (ttlV_W γl))
    iintro #⟨#Hlb, #H, -, -⟩
    iframe #
  split at he <;> simp at he

theorem leaseEnts_rev [EM : EtcdModel GF] (γl : GName) (R : IProp GF) (ql : Loc) (ics sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface))
    (HLr : ∀ x ∈ v3rpc.leaseRegs ql, x ∈ regs) (hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (name : GoString) (ent : GrpcSvcEntry GF)
    (γk γk' : KVNames) (hk : kvCongr γk' γk)
    (he : etcdLeaseSvc (GF := GF) γl γk .revocable name = some ent) :
    □ (lease.lessorLb γl 0 ∗ ttlRun ql ics (GrpcSpec.md (etcdLeaseTTLSpecLive γl R)) ∗
        leasesRun ql ics (GrpcSpec.md (etcdLeaseLeasesSpecLive γl)) ∗
        grantRun ql ics (GrpcSpec.md (Req := pbLeaseGrantRequest) (Rep := pbLeaseGrantResponse)
          (leasePromisePre γk' (etcdLeaseGrantSpecLive γl))) ∗
        -- (#90 D3 (2c)) the auth-off revocation with the client's result
        revokeRun ql ics (GrpcSpec.md (Req := pbLeaseRevokeRequest) (Rep := pbLeaseRevokeResponse)
          (client.etcdLeaseRevokeSpecOff γk')) ∗
        -- (#90 E2, ledger Session 53) the keep-alive stream's entry, served (`kaEnt_served`)
        □ grpcServesEnt ics sics regs sregs go!"/etcdserverpb.Lease/LeaseKeepAlive"
          (.stream ⟨leaseKAReqWire, leaseKARespWire, leaseKAUpV (GF := GF) γk,
            etcdLeaseKADnV (GF := GF) γk, etcdLeaseKASpecV (GF := GF) γk⟩)) ⊢
      grpcServesEnt ics sics regs sregs name ent := by
  unfold etcdLeaseSvc at he
  split at he
  · subst_vars
    simp only [Option.some.injEq] at he
    subst he
    refine .trans ?_ (grantEnt_served γl ql ics sics regs sregs HLr hnd _ _ (leaseSpecMd_mono (Rq := pbLeaseGrantRequest) (Rp := pbLeaseGrantResponse) _
      (etcdLeaseGrantSpecLiveV γl γk) (leasePromisePre γk' (etcdLeaseGrantSpecLive γl))
      (fun m Φ => by
        have h := etcdLeaseGrantSpecLiveV_M (Gg := hG.goose_globalGS) γl γk γk' hk m Φ
        unfold leasePromisePre at h
        unfold etcdLeaseGrantSpecLive leasePromisePre
        iintro ⟨-, H⟩
        iapply h $$ H)))
    iintro #⟨#Hlb, -, -, #H, -, -⟩
    iframe #
  split at he
  · subst_vars
    simp only [Option.some.injEq] at he
    subst he
    refine .trans ?_ (leasesEnt_served γl ql ics sics regs sregs HLr hnd _ _ (leaseSpecMd_mono (Rq := pbLeaseLeasesRequest) (Rp := pbLeaseLeasesResponse) _
      (etcdLeaseLeasesSpecLiveV γl) (etcdLeaseLeasesSpecLive γl)
      (fun m Φ => by
        unfold etcdLeaseLeasesSpecLive
        iintro ⟨#Hlb, H⟩
        iapply (etcdLeaseLeasesSpecLiveV_M γl 0 m Φ) $$ [Hlb H]
        iframe #
        iexact H)))
    iintro #⟨#Hlb, -, #H, -, -, -⟩
    iframe #
  split at he
  · subst_vars
    simp only [Option.some.injEq] at he
    subst he
    refine .trans ?_ (ttlEnt_served γl ql ics sics regs sregs HLr hnd _ (leaseSpecMd_mono (Rq := pbLeaseTimeToLiveRequest) (Rp := pbLeaseTimeToLiveResponse) _
      etcdLeaseTTLSpecV (etcdLeaseTTLSpecLive γl R)
      (fun m Φ => by
        unfold etcdLeaseTTLSpecLive
        iintro ⟨#Hlb, H⟩
        iapply (etcdLeaseTTLSpecV_M γl R 0 m Φ) $$ [Hlb H]
        iframe #
        iexact H)))
    iintro #⟨#Hlb, #H, -, -, -, -⟩
    iframe #
  split at he
  · subst_vars
    simp only [Option.some.injEq] at he
    subst he
    refine .trans ?_ (revokeEnt_served γl ql ics sics regs sregs HLr hnd _ _ (leaseSpecMd_mono (Rq := pbLeaseRevokeRequest) (Rp := pbLeaseRevokeResponse) _
      (etcdLeaseRevokeSpecV γk) (client.etcdLeaseRevokeSpecOff γk')
      (fun m Φ => by
        have h := etcdLeaseRevokeSpecV_M (Gg := hG.goose_globalGS) γk γk' hk m Φ
        unfold client.etcdLeaseRevokeSpecOff client.etcdLeaseRevokeSpecOffW
        iintro ⟨-, H⟩
        iapply h $$ H)))
    iintro #⟨#Hlb, -, -, -, #H, -⟩
    iframe #
  split at he
  · -- (#90 E2, ledger Sessions 47 and 53) the `LeaseKeepAlive` stream entry, served by the member's keep-alive
    -- chain (`kaEnt_served`)
    subst_vars
    simp only [Option.some.injEq] at he
    subst he
    iintro #⟨-, -, -, -, -, #H⟩
    iexact H
  · cases he

-- END LEASE

-- BEGIN LEASE2
/-- **The auth-off Lease entries of a real member, served** (`etcdLeaseSvc (mvccLeases E.γ) lm`): the
handlers' run contracts at the member's specs in its lease mode `lm` (as `etcdstart.kv_lease_served`'s,
from the lease service `grpcLeaseUp` registered, the lease reads' and grant's server contracts and the
run pools), then the view's entries from them (`leaseEnts_none`/`_mono`/`_rev`). -/
theorem leaseEnts_served [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (A : v3rpc.KVAns GF) (ims is : GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface))
    (il im iu : GoFunc) (lm : lease.Mode) (hρ : ρ.rd = γr) (hm : γr.kv.lm = lm)
    (hlr : lm = .revocable → ρ.raft.raft.lr = true)
    (γk : KVNames) (hk : kvCongr ρ.kv γk)
    (hA : A.revR = mvcc.api.mvccReaders E.γ 1) (hau : ρ.kv.au = false)
    (Hrb : receiptBound GF ≤ 2 ^ 48) (HT : threadBound GF ≤ 2 ^ 30 - 1) (hP : leasePeersOk)
    (HL : srvLevels (GF := GF)) (hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (Hms : v3rpc.ServerMethodSets) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗ etcdstart.srvLeaseRd s E lm ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ∗ etcdstart.grpcLeaseUpS s A regs sregs ∗
        (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk il (srvLgReader s) Q) ∗
        (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk im iprop(True) Q) ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
        -- (#90 E2, ledger Session 53) the stream chain, for the keep-alive stream
        srvStreamInterceptorOk ims iprop(True) ∗ srvStreamInterceptorWOk is (levelTok 0) ⊢
      |={⊤}=> □ ∀ (name : GoString) (ent : GrpcSvcEntry GF),
        ⌜etcdLeaseSvc (GF := GF) (mvcc.api.mvccLeases E.γ) γk lm name = some ent⌝ -∗
        grpcServesEnt [il, im, iu] [ims, is] regs sregs name ent := by
  iintro ⟨#Pv3, #Psrv, #HreqM, #HrdM, #HaLb, #Hlr, #Hb, #Hrp, #Hlu, #Hil, #Him, #Hiu, #Hims, #His⟩
  -- the one gRPC slot, a run's bundle with its level-0 token (as `kv_lease_served_core`)
  have h1 : srvRunBundle s E γr ⊢
      (client.etcdGrpcSlot s E γr) ∗ iprop(True) := by
    iintro H
    ihave H := (client.etcdGrpcSlot_bundle s E γr).1 $$ H
    iframe
  have h2 : (client.etcdGrpcSlot s E γr) ∗ iprop(True) ⊢
      srvRunBundle s E γr := by
    iintro ⟨H, -⟩
    iapply (client.etcdGrpcSlot_bundle s E γr).2
    iexact H
  -- (no-mode N3 m5a) the store runs, `.on γa`, kept disabled by `kvInv` at `au = false`
  ihave %hM := isServerReadM_authOn ρ.kv.au s E γr $$ HrdM
  ihave #Hauth := srvAuthAt_of_viewsM ρ.kv.au s E ρ γr $$ []
  · iframe #
  ihave %hNx : ⌜E.Nx = srvApi.kvNx γr⌝ $$ []
  · ihave #Hinvs : srvKVInvs E γr $$ []
    · iunfold isServerReadM at HrdM
      icases HrdM with ⟨%v, Hv⟩
      iunfold srvReadFieldsAtM at Hv
      icases Hv with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HU, -⟩
      iapply srvKVInvsM_onPart s E γr $$ HU
    iunfold srvKVInvs at Hinvs
    icases Hinvs with ⟨-, -, -, -, -, -, %h, -⟩
    ipureintro; rw [h]; rfl
  ihave #HaLL := srvAuthLeaseLb_of_server ρ.kv.au s E γr (Or.inr hM) $$ []
  · iframe #
  icases v3rpc.srvHeaderFacts_server ρ.kv.au s E ρ $$ HreqM with ⟨%cs, %ms, #Hhf⟩
  ihave ⟨#Hlrd, #Hpool⟩ := etcdstart.srvLeaseRd_lessorRd s E lm $$ Hlr
  ihave #HLR := v3rpc.raftLeaseRead_server s E ρ γr (mvcc.api.mvccLeases E.γ) cs ms HT
      (Nat.le_trans Hrb (Nat.pow_le_pow_right (by decide) (by decide))) hP $$ []
  · iframe #
  ihave #HRI : lease.lessorRdInv (mvcc.api.mvccLeases E.γ) $$ []
  · iunfold srvLessorRd at Hlrd
    icases Hlrd with ⟨%lp, -, #Hinv⟩
    iunfold lease.lessorInv at Hinv
    icases Hinv with ⟨-, -, -, #H⟩
    iexact H
  imod (lease.lessorLb_get (mvcc.api.mvccLeases E.γ) ⊤ (fun _ _ => CoPset.mem_full)) $$ HRI with ⟨%m0, #Hlb⟩
  ihave #Hlb0 := lease.lessorLb_le (mvcc.api.mvccLeases E.γ) 0 (Nat.zero_le _) $$ Hlb
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hpub
  iunfold etcdstart.grpcLeaseUpS at Hlu
  icases Hlu with ⟨%ql, %pl, %lcid, %lmid, %HLr, #Hql, #Hlat⟩
  obtain ⟨HLr, HLs⟩ := HLr
  ihave #Hil' := Hil $$ %v3rpc.learnerReqOk
  ihave #Him' := Him $$ %v3rpc.learnerReqOk
  cases lm with
  | none =>
    ihave #Hlms := client.etcd_leaseReadMethodsOk pl ql s A lcid lmid E ρ.kv.au γr (mvcc.api.mvccLeases E.γ)
        il im iu hA $$ []
    · iframe #
    ihave #Hks := client.srvRunOks_of_slot s E γr [il, im, iu]
        (client.etcdGrpcSlot s E γr) iprop(True) h1 h2 HL
        (client.etcdLeaseReadMethods ql) $$ []
    · iframe #
    simp only [client.etcdLeaseReadMethods, pbLeaseLeasesRequestT, pbLeaseLeasesResponseT,
      pbLeaseTimeToLiveRequestT, pbLeaseTimeToLiveResponseT]
    ihave ⟨#HT1, #Hks⟩ := BigSepL.bigSepL_cons.1 $$ Hks
    ihave ⟨#HL1, -⟩ := BigSepL.bigSepL_cons.1 $$ Hks
    imodintro
    iintro !> %name %ent %he
    iapply (leaseEnts_none (mvcc.api.mvccLeases E.γ) ql [il, im, iu] [ims, is] regs sregs HLr hnd γk name ent he)
    imodintro
    iframe #
  | mono =>
    have hlg : ρ.rd.kv.lg = true := by rw [KVNames.lg_eq, hρ, hm]; decide
    icases etcdstart.srvLeaseRd_srvInv s E .mono (by decide) $$ Hlr with ⟨%on, #Hli⟩
    ihave #HGL := v3rpc.lessorGrantOkLM_server s E ρ γr iprop(client.etcdRunSlot s E γr ∗ levelTok 0)
        hlg (by rw [hρ, hm]; decide) on $$ []
    · iframe #
      isplitr
      · iintro !>
        imodintro
        iunfold idCred
        ipureintro; exact Hrb
      iintro !> ⟨HR, Ht⟩
      unfold client.etcdRunSlot
      icases HR with ⟨Hlt, Hst, Hlg, Hrr, Hrd⟩
      iframe Hlt Hrd
      iintro ⟨Hlt, Hrd⟩
      iframe
    ihave #Hlms := client.etcd_leaseGrantMethodsOk pl ql s A lcid lmid E ρ γr il im iu
        hA hau hNx (congrArg ReadNames.kv hρ) $$ []
    · iframe #
    ihave #Hks := client.srvRunOks_of_slot s E γr [il, im, iu]
        (client.etcdGrpcSlot s E γr) iprop(True) h1 h2 HL
        (client.etcdLeaseGrantMethods ql E γr) $$ []
    · iframe #
    simp only [client.etcdLeaseGrantMethods, pbLeaseGrantRequestT, pbLeaseGrantResponseT,
      pbLeaseLeasesRequestT, pbLeaseLeasesResponseT, pbLeaseTimeToLiveRequestT,
      pbLeaseTimeToLiveResponseT]
    ihave ⟨#HT1, #Hks⟩ := BigSepL.bigSepL_cons.1 $$ Hks
    ihave ⟨#HL1, #Hks⟩ := BigSepL.bigSepL_cons.1 $$ Hks
    ihave ⟨#HG1, -⟩ := BigSepL.bigSepL_cons.1 $$ Hks
    imodintro
    iintro !> %name %ent %he
    iapply (leaseEnts_mono (EM := v3rpc.etcdModelOfServer E γr false) (mvcc.api.mvccLeases E.γ) ql
      [il, im, iu] [ims, is] regs sregs HLr hnd γk γr.kv (by rw [← hρ]; exact hk) name ent he)
    imodintro
    iframe #
  | revocable =>
    have hlg : ρ.rd.kv.lg = true := by rw [KVNames.lg_eq, hρ, hm]; decide
    icases etcdstart.srvLeaseRd_srvInv s E .revocable (by decide) $$ Hlr with ⟨%on, #Hli⟩
    ihave #HGL := v3rpc.lessorGrantOkLiveM_server s E ρ γr
        iprop(client.etcdRunSlot s E γr ∗ levelTok 0) (fun q => q.2 = W64 0)
        (fun _ h _ => h) hlg $$ []
    · iframe #
      isplitr
      · iintro !>
        imodintro
        iunfold idCred
        ipureintro; exact Hrb
      iintro !> ⟨HR, Ht⟩
      unfold client.etcdRunSlot
      icases HR with ⟨Hlt, Hst, Hlg, Hrr, Hrd⟩
      iframe Hlt Hrd
      iintro ⟨Hlt, Hrd⟩
      iframe
    ihave #Hlms := client.etcd_leaseGrantPromiseMethodsOk pl ql s A lcid lmid E ρ γr il im iu
        hA hau hNx (congrArg ReadNames.kv hρ) (by have h := congrArg ReadNames.kv hρ; exact (congrArg KVNames.lm h).trans hm) $$ []
    · iframe #
    ihave #Hks := client.srvRunOks_of_slot s E γr [il, im, iu]
        (client.etcdGrpcSlot s E γr) iprop(True) h1 h2 HL
        (client.etcdLeaseGrantPromiseMethods ql s E γr) $$ []
    · iframe #
    simp only [client.etcdLeaseGrantPromiseMethods, client.etcdLeaseGrantLiveMethodsW, pbLeaseGrantRequestT, pbLeaseGrantResponseT,
      pbLeaseLeasesRequestT, pbLeaseLeasesResponseT, pbLeaseTimeToLiveRequestT,
      pbLeaseTimeToLiveResponseT]
    ihave ⟨#HT1, #Hks⟩ := BigSepL.bigSepL_cons.1 $$ Hks
    ihave ⟨#HL1, #Hks⟩ := BigSepL.bigSepL_cons.1 $$ Hks
    ihave ⟨#HG1, -⟩ := BigSepL.bigSepL_cons.1 $$ Hks
    -- (#90 D3 (2c)) the auth-off revocation with the client's result, at the KV's run slot
    have hS : ⊢ iprop(□ (client.etcdKVSlot (GF := GF) s E γr -∗ srvLeadTimeReader s ∗ E.RD ∗
        (srvLeadTimeReader s ∗ E.RD -∗ client.etcdKVSlot s E γr))) := by
      unfold client.etcdKVSlot
      iintro !> ⟨Hlt, Hm, Hrr, Hrd⟩
      iframe Hlt Hrd
      iintro ⟨Hlt, Hrd⟩
      iframe
    ihave #HRV := v3rpc.lessorRevokeOkM_server s E ρ γr (client.etcdKVSlot s E γr)
        (by unfold srvRevokesLeases; rw [hρ, hm]) $$ []
    · iframe #
      isplitr
      · iintro !>
        imodintro
        iunfold idCred
        ipureintro; exact Hrb
      iapply hS
    ihave #Hrms := client.etcd_leaseRevokeMethodsOffOk pl ql s A lcid lmid E ρ γr il im iu
        (by rw [hρ]; exact hNx) hau (congrArg ReadNames.kv hρ) $$ []
    · iframe #
    ihave #Hks2 := client.srvRunOks_of_slot s E γr [il, im, iu]
        (client.etcdGrpcSlot s E γr) iprop(True) h1 h2 HL
        (client.etcdLeaseRevokeMethodsOff ql γr.kv) $$ []
    · iframe #
    simp only [client.etcdLeaseRevokeMethodsOff, pbLeaseRevokeRequestT, pbLeaseRevokeResponseT]
    ihave ⟨#HR1, -⟩ := BigSepL.bigSepL_cons.1 $$ Hks2
    -- (#90 E2, ledger Session 53) the keep-alive stream, by the member's keep-alive chain
    ihave #Hprt := lease.srvInv_peerRt s E .revocable $$ Hli
    ihave #Hka := kaEnt_served ql pl s A lcid lmid E ρ γr (mvcc.api.mvccLeases E.γ) γk [il, im, iu] ims is
        regs sregs hk hau (by have h := congrArg ReadNames.kv hρ; exact (congrArg KVNames.lm h).trans hm)
        HLs hnd HT HL hρ (hlr rfl) hA Hms $$ []
    · iframe #
    imodintro
    iintro !> %name %ent %he
    iapply (leaseEnts_rev (EM := v3rpc.etcdModelOfServer E γr false) (mvcc.api.mvccLeases E.γ)
      (leaseTTLRow s (mvcc.api.mvccLeases E.γ)) ql [il, im, iu] [ims, is] regs sregs HLr hnd name ent γk γr.kv
      (by rw [← hρ]; exact hk) he)
    imodintro
    iframe #

-- END LEASE2

-- BEGIN LAW
/-- **In lease mode `.none` the lease table names no lessor** (Condition L in Lean, hServe 2026-12-10): its entries
are `LeaseLeases` at `etcdLeaseLeasesSpecAnyW` and `LeaseTimeToLive` at `etcdLeaseTTLSpecV`, neither of which reads
`γl` (`etcdLeaseSvc`, `S2Interim.lean`). -/
theorem etcdLeaseSvc_none_indep (γl γl' : GName) (γk : KVNames) :
    etcdLeaseSvc (GF := GF) γl γk .none = etcdLeaseSvc γl' γk .none := rfl

/-- **`Serve_dist.servesOff.law`** (see the file header): the table's entries by kind, the KV entries from
`kvNR.law` (`kvEnts_served`), the Lease entries from the member's run contracts in its mode
(`leaseEnts_served`), the `Watch` entry from the watch chain (`watchEnt_served`) at the member id the peer
control and the server's configuration agree on. -/
theorem Serve_dist.servesOff_law_holds [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt netExt] [HasExt reflectExt]
    [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [go_etcd_io.etcd.client.v3.Assumptions] :
    Serve_dist.servesOff.law (GF := GF) (hG := hG) := by
  intro h_kvNR Hms _ _ π s a ρ E cfg mid Γ wl γn gs lis cid mid' R hauth hP hau hls hlrL hk HL Hfit
  have Hrb48 : receiptBound GF ≤ 2 ^ 48 := ReceiptBoundLe.le (GF := GF) (2 ^ 48)
  have Hrb62 : receiptBound GF ≤ 2 ^ 62 :=
    Nat.le_trans Hrb48 (Nat.pow_le_pow_right (by decide) (by decide))
  have Htb : threadBound GF ≤ 2 ^ 28 := ThreadBoundLe.le (GF := GF) (2 ^ 28)
  have HT : threadBound GF ≤ 2 ^ 30 - 1 := by omega
  have Htbr : threadBound GF ≤ Int.toNat sync.rwmutex.actualMaxReaders := by
    rw [sync.rwmutex.actualMaxReaders_unseal]; omega

  have hlm : ρ.rd.kv.lm = Γ.kv.lm := hk.2.2.2.2.2.2.2.2.1
  iintro ⟨#Pv3, #Psrv, -, #Hpin, #HreqM, #HrdM, #HaLb, #Hrp, #Hrev, #Hsf, #Hlr, #Hcca, -, Hpc, Hup⟩
  iunfold etcdstart.grpcUpMAt at Hup
  icases Hup with ⟨%C, %q, %p, %pw, %pa, %il, %im, %iu, %ims, %is, %svcs, %regs, %sregs, %HC, #Hcfg,
    Hgsn, #Hq, #Hkvs, -, #Hws, #Hil, #Him, #Hiu, #Hnr, #HilNR, #Hims, #His, -, -, -, Hlis, #Hlu, -⟩
  obtain ⟨hA, hE, Hkv, -, Hwreg, hRs, hRE, hRw, -, hRm, hnd, hn⟩ := HC
  -- the member id: the peer control's and the configuration's
  iunfold etcdstart.srvPeerCtl at Hpc
  icases Hpc with ⟨%τ, #Hnm, -⟩
  iunfold srvNetMember at Hnm
  icases Hnm with ⟨⟨%γd, #Hproc⟩, -⟩
  iunfold srvProcOk at Hproc
  icases Hproc with ⟨%l, %c, %st, %γ, -, -, #Hmid, -⟩
  ihave #Hcfg' := Hcfg
  iunfold v3rpc.grpcCfgOk at Hcfg'
  icases Hcfg' with ⟨-, -, -, -, -, -, -, -, -, #HmidC, -⟩
  ihave %hmid := typedPointsto_agree_wand _ _ _ _ _ $$ HmidC Hmid
  -- the server's views, at the deployment's auth setting (auth off: the store runs at `.on γa`, kept disabled)
  ihave %hM := isServerReadM_authOn ρ.kv.au s E ρ.rd $$ HrdM
  ihave #HrdF : isServerReadM false s E ρ.rd $$ []
  · rw [← hau]; iexact HrdM
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hpub
  -- the KV entries
  ihave #Hkva := client.kvServerAt_of_is p s C.A cid mid' C.n $$ Hkvs
  ihave #HpinM : kvWlIsM ρ.kv.au ρ.kv wl $$ []
  · rw [hau, kvWlIsM_false]; iexact Hpin
  ihave #Hkvr := h_kvNR p q s E ρ ρ.rd wl cid mid' C.n il im iu Γ.kv hau rfl hk Hrb62 HL (client.sint_etcdMaxTxnOps hn) $$ []
  · iframe #
    isplitr
    · ipureintro; obtain ⟨γa, h⟩ := hM; rw [h]; intro h'; cases h'
    isplitr
    · rw [← hA]; iexact Hkva
    isplitr
    · iintro !>
      imodintro
      iunfold idCred
      ipureintro; exact Hrb48
    isplitr
    · iexact Hil
    isplitr
    · iexact Him
    iexact HilNR
  -- the Lease entries
  imod (leaseEnts_served s E ρ ρ.rd C.A ims is regs sregs il im iu Γ.kv.lm rfl hlm hlrL Γ.kv hk
      (by rw [hA]; rfl) hau Hrb48 HT hP HL hnd Hms) $$ [] with #Hlse
  · rw [← hlm]
    iframe #
  imodintro
  iexists ⟨[il, im, iu], [ims, is], regs, sregs⟩, svcs
  iframe Hgsn Hlis
  isplitr
  · ipureintro; exact hnd
  iunfold grpcServes
  iintro !> %name %ent %he
  unfold etcdSvcW at he
  rw [if_pos hauth] at he
  cases hkv : etcdKvSvcW (GF := GF) Γ.kv wl name with
  | some e =>
    rw [hkv] at he
    have he' := Option.some.inj he
    subst he'
    iapply (kvEnts_served Γ.kv wl q il im iu [ims, is] regs sregs Hkv hnd name e hkv)
    iexact Hkvr
  | none =>
    rw [hkv] at he
    cases hl : etcdLeaseSvc (GF := GF) (Γ.ls mid) Γ.kv Γ.kv.lm name with
    | some e =>
      rw [hl] at he
      have he' := Option.some.inj he
      subst he'
      -- the member's lessor where the table reads it; in mode `.none` the table names none
      have hl' : etcdLeaseSvc (GF := GF) (mvcc.api.mvccLeases E.γ) Γ.kv Γ.kv.lm name = some e := by
        by_cases hnone : Γ.kv.lm = .none
        · rw [hnone] at hl ⊢; rw [etcdLeaseSvc_none_indep _ (Γ.ls mid) Γ.kv]; exact hl
        · rw [hls hnone]; exact hl
      iapply Hlse
      ipureintro; exact hl'
    | none =>
      rw [hl] at he
      unfold etcdWatchSvc at he
      split at he
      · rename_i hn
        subst hn
        have he' := Option.some.inj he
        subst he'
        iapply (watchEnt_served s pw E ρ.rd cfg C R mid Γ.kv [il, im, iu] ims is regs sregs hRs hRE hRw
          (hRm.trans hmid) hk Hwreg hnd Htbr HL Hms Hrb62)
        iframe #
      · cases he

-- END LAW

end served

end etcd_dist
end EtcdGrove
end Perennial
