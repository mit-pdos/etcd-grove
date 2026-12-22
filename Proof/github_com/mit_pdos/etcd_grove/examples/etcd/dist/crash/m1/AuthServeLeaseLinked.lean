/- Authenticated lease RPCs at the active member's handler table. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLoggerRunB
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthReadBridge
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthServeTableLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnLeaseW
public import Proof.go_etcd_io.etcd.client.v3.AuthnServedOn
public import Proof.go_etcd_io.etcd.client.v3.LeaseReadServed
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
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt netExt] [HasExt reflectExt]
variable [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions] [go_etcd_io.etcd.client.v3.Assumptions]

open go_etcd_io.etcd.api.v3 authon
set_option maxHeartbeats 2200000

abbrev localLeaseRuns (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ql : Loc) (ics : List GoFunc) : IProp GF :=
  iprop(grpcRunOkMd (Req := pbLeaseGrantRequest) (Rep := pbLeaseGrantResponse)
      (@! etcdserverpb._Lease_LeaseGrant_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql)
      ics (client.etcdLeaseGrantSpecOn (srvTLSId s) E ρ (mvcc.api.mvccLeases E.γ)) ∗
    grpcRunOkMd (Req := pbLeaseRevokeRequest) (Rep := pbLeaseRevokeResponse)
      (@! etcdserverpb._Lease_LeaseRevoke_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql)
      ics (client.etcdLeaseRevokeSpecOn (srvTLSId s) E ρ) ∗
    grpcRunOkMd (Req := pbLeaseLeasesRequest) (Rep := pbLeaseLeasesResponse)
      (@! etcdserverpb._Lease_LeaseLeases_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql)
      ics (client.etcdLeaseLeasesSpecMd (srvTLSId s) E (mvcc.api.mvccLeases E.γ)) ∗
    grpcRunOkMd (Req := pbLeaseTimeToLiveRequest) (Rep := pbLeaseTimeToLiveResponse)
      (@! etcdserverpb._Lease_LeaseTimeToLive_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql)
      ics (client.etcdLeaseTTLSpecMd (srvTLSId s) (leaseTTLRow s (mvcc.api.mvccLeases E.γ)) E (mvcc.api.mvccLeases E.γ)))

/-- **`localLeaseRuns_of_server` from the lessor's reader side** (#98 srvd-on2, 2026-12-19): all it reads of the
member's lease readiness (`srvLessorRd`, `lessorRdPool`), which the no-crash member's `srvLeaseRdN` holds. Over a TTL
contract `wp_ttl : leaseTimeToLive.specPeer` (narrow R1, 2026-12-21; `localLeaseRuns_of_rd` is the instance at the
linked one under `leasePeersOk`). -/
theorem localLeaseRuns_of_rdP [HasExt reflectExt]
    (wp_ttl : EtcdServer.leaseTimeToLive.specPeer (GF := GF) (hG := hG)) (ql pl s : Loc) (A : v3rpc.KVAns GF)
    (lcid lmid : w64) (E : apply.AEnv GF) (ρ : ReqNames) (il im iu : GoFunc) (γa : auth.AuthNames)
    (hγa : E.authMode = .on γa) (hlm : ρ.rd.kv.lm = .revocable) (HL : srvLevels (GF := GF))
    (hau : ρ.kv.au = true) (hA : A.revR = mvcc.api.mvccReaders E.γ 1)
    (HT : threadBound GF ≤ 2 ^ 30 - 1) (Hrb : receiptBound GF ≤ 2 ^ 62) :
    srvLessorRd s (mvcc.api.mvccLeases E.γ) ∗ lease.lessorRdPool (mvcc.api.mvccLeases E.γ) ∗ srvPeerRt s ∗ srvAuthLb s E ∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ □ (|==> idCred ρ.ids 1) ∗
      v3rpc.quotaLeaseServerAt ql
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #pl⟩ s ∗
      v3rpc.leaseServerAt pl s A lcid lmid ∗
      srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗ srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
      srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
      srvRevokeBuilt s E ∗ srvRunPool s E ρ.rd ⊢
    □ localLeaseRuns s E ρ ql [il, im, iu] := by
  iintro ⟨#Hlrd, #Hpool, #Hprt, #Hlb, #Pv, #Ps, #HreqM, #HrdM, #HNR, #Hq, #Hat, #Hil, #Him, #Hiu, #Hb, #Hrpl⟩
  ihave #Hauth := srvAuthAt_of_viewsM ρ.kv.au s E ρ ρ.rd $$ []
  · iframe #
  ihave #Hwr := client.etcd_leaseRunOks_on ql pl s A lcid lmid E ρ ρ.rd il im iu γa hγa hlm rfl HL $$ []
  · rw [← hau]; iframe #
  simp only [client.etcdLeaseMethodsOn, pbLeaseGrantRequestT, pbLeaseGrantResponseT,
    pbLeaseRevokeRequestT, pbLeaseRevokeResponseT]
  ihave ⟨#HG, #Hwr⟩ := BigSepL.bigSepL_cons.1 $$ Hwr
  ihave ⟨#HR, -⟩ := BigSepL.bigSepL_cons.1 $$ Hwr
  let γr := ρ.rd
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
  ihave #HaLL := srvAuthLeaseLb_of_server ρ.kv.au s E γr (Or.inr ⟨γa, hγa⟩) $$ []
  · iframe #
  icases v3rpc.srvHeaderFacts_server ρ.kv.au s E ρ $$ HreqM with ⟨%cs, %ms, #Hhf⟩
  ihave #HLR := v3rpc.raftLeaseRead_serverP wp_ttl s E ρ γr (mvcc.api.mvccLeases E.γ) cs ms HT
      Hrb $$ []
  · iframe #
  ihave #Hms := client.etcd_leaseReadMethodsOkMd pl ql s A lcid lmid E ρ.kv.au γr
    (mvcc.api.mvccLeases E.γ) il im iu hA $$ []
  · iframe #
  ihave #Hreads := client.srvRunOks_of_slot s E γr [il, im, iu] (client.etcdGrpcSlot s E γr)
    iprop(True) h1 h2 HL (client.etcdLeaseReadMethodsMd ql s E (mvcc.api.mvccLeases E.γ)) $$ []
  · iframe #
  imodintro
  simp only [client.etcdLeaseReadMethodsMd, pbLeaseLeasesRequestT, pbLeaseLeasesResponseT,
    pbLeaseTimeToLiveRequestT, pbLeaseTimeToLiveResponseT]
  ihave ⟨#HTTL, #Hreads⟩ := BigSepL.bigSepL_cons.1 $$ Hreads
  ihave ⟨#HLs, -⟩ := BigSepL.bigSepL_cons.1 $$ Hreads
  iunfold localLeaseRuns
  iframe HG HR HLs HTTL

/-- `localLeaseRuns_of_rdP` at the linked TTL contract under the deployment's `leasePeersOk`. -/
theorem localLeaseRuns_of_rd [HasExt reflectExt] (ql pl s : Loc) (A : v3rpc.KVAns GF)
    (lcid lmid : w64) (E : apply.AEnv GF) (ρ : ReqNames) (il im iu : GoFunc) (γa : auth.AuthNames)
    (hγa : E.authMode = .on γa) (hlm : ρ.rd.kv.lm = .revocable) (HL : srvLevels (GF := GF))
    (hau : ρ.kv.au = true) (hA : A.revR = mvcc.api.mvccReaders E.γ 1)
    (HT : threadBound GF ≤ 2 ^ 30 - 1) (Hrb : receiptBound GF ≤ 2 ^ 62) (hP : leasePeersOk) :
    srvLessorRd s (mvcc.api.mvccLeases E.γ) ∗ lease.lessorRdPool (mvcc.api.mvccLeases E.γ) ∗ srvPeerRt s ∗ srvAuthLb s E ∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ □ (|==> idCred ρ.ids 1) ∗
      v3rpc.quotaLeaseServerAt ql
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #pl⟩ s ∗
      v3rpc.leaseServerAt pl s A lcid lmid ∗
      srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗ srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
      srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
      srvRevokeBuilt s E ∗ srvRunPool s E ρ.rd ⊢
    □ localLeaseRuns s E ρ ql [il, im, iu] :=
  localLeaseRuns_of_rdP (EtcdServer.wp_leaseTimeToLive hP) ql pl s A lcid lmid E ρ il im iu γa hγa hlm HL hau hA HT
    Hrb

theorem localLeaseRuns_of_server [HasExt reflectExt] (ql pl s : Loc) (A : v3rpc.KVAns GF)
    (lcid lmid : w64) (E : apply.AEnv GF) (ρ : ReqNames) (il im iu : GoFunc) (γa : auth.AuthNames)
    (hγa : E.authMode = .on γa) (hlm : ρ.rd.kv.lm = .revocable) (HL : srvLevels (GF := GF))
    (hau : ρ.kv.au = true) (hA : A.revR = mvcc.api.mvccReaders E.γ 1)
    (HT : threadBound GF ≤ 2 ^ 30 - 1) (Hrb : receiptBound GF ≤ 2 ^ 62) (hP : leasePeersOk) :
    server.memberLeaseReady s E ρ.rd .revocable ∗ srvAuthLb s E ∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ □ (|==> idCred ρ.ids 1) ∗
      v3rpc.quotaLeaseServerAt ql
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #pl⟩ s ∗
      v3rpc.leaseServerAt pl s A lcid lmid ∗
      srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗ srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
      srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
      srvRevokeBuilt s E ∗ srvRunPool s E ρ.rd ⊢
    □ localLeaseRuns s E ρ ql [il, im, iu] := by
  iintro ⟨#Hready, #Hrest⟩
  ihave #Hlr := server.memberLeaseReady_reader s E ρ.rd .revocable $$ Hready
  ihave ⟨#Hlrd, #Hpool⟩ := server.memberLeaseAt_lessorRd s E .revocable $$ Hlr
  ihave #Hprt := server.memberLeaseAt_peerRt s E .revocable $$ Hlr
  iapply (localLeaseRuns_of_rd ql pl s A lcid lmid E ρ il im iu γa hγa hlm HL hau hA HT Hrb hP)
  isplitr
  · iexact Hlrd
  isplitr
  · iexact Hpool
  isplitr
  · iexact Hprt
  iexact Hrest

/-- A call can consult the generation's floor with a crash token on entry,
and publish the successful reply with a fresh token at the last step. -/
theorem grpcRunOkMd_lease {Req Rep : ProtoMsg GF} (mh : val) (srv : GoInterface)
    (ics : List GoFunc) (P : IProp GF) [Persistent P] (S S' : GrpcSpecMd Req Rep)
    (h : ∀ md m Φ Ψe, P ∗ S' md m Φ Ψe ⊢ |NC={⊤}=> S md m (fun x => iprop(|NC={⊤}=> Φ x)) Ψe) :
    P ∗ grpcRunOkMd mh srv ics S ⊢ grpcRunOkMd mh srv ics S' := by
  iintro ⟨#HP, #Hm⟩
  unfold grpcRunOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨HT, Hlc, Hctx, Hrc, Hd, Hch, HSpec⟩ HΨ
  iunfold grpcSpecAt at HSpec
  icases HSpec with ⟨%md, #Hmd, H⟩
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod h md m Φ Ψe $$ [H] Hnc with ⟨Hnc, H⟩
  · iframe HP H
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  iapply wp_ncfupd_post _ _ rfl
  iapply Hm $$ %m %(fun x => iprop(|NC={⊤}=> Φ x)) %Ψe %ci %cd %dec %ui
    [HT Hlc Hctx Hrc Hd Hch H]
  · iframe HT Hlc Hctx Hrc Hd Hch
    iunfold grpcSpecAt; iexists md; iframe Hmd H
  inext
  iintro %resp %err ⟨HT, Hout, He, #Hse⟩ Hnc
  by_cases he : err = GoInterface.nil
  · icases Hout $$ %he with ⟨%l, %m', %hresp, Hsend, HΦ⟩
    imod HΦ $$ Hnc with ⟨Hnc, HΦ⟩
    imodintro; iframe Hnc
    iapply HΨ
    iframe HT He Hse
    iintro -
    iexists l, m'; iframe Hsend HΦ; ipureintro; exact hresp
  · imodintro; iframe Hnc
    iapply HΨ
    iframe HT He Hse
    iintro %h; contradiction

theorem readBridge_leaseCheck (γa γ : auth.AuthNames) (k : KVNames)
    (cl : Option Cluster) (tok : Option GoString) (n : Nat) (K K' : go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF) :
    readBridge γa γ k ∗ (∀ info, K info ={⊤}=∗ K' info) ∗ leaseCheckV γa cl tok n K ⊢
      |={⊤}=> leaseCheckV γ cl tok n K' := by
  unfold readBridge leaseCheckV auth.enabledVerdictFrom auth.adminVerdictFrom
  iintro ⟨⟨-, #Hst, -⟩, Hk, H⟩
  icases H with (H | H)
  · icases H with ⟨%i, %st, #Hi, %hi⟩
    imod Hst $$ %i %st Hi with #Hi'
    imodintro; ileft; iexists i, st; iframe Hi'; ipureintro; exact hi
  · icases H with ⟨%info, #Hbind, H⟩
    icases H with (H | H)
    · icases H with ⟨%i, %st, #Hi, %hi⟩
      imod Hst $$ %i %st Hi with #Hi'
      imodintro; iright; iexists info; iframe Hbind
      ileft; iexists i, st; iframe Hi'; ipureintro; exact hi
    · imod Hk $$ %info H with H
      imodintro; iright; iexists info; iframe Hbind; iright; iexact H

theorem etcdLeaseRevokeSpecVOn_live (T : IProp GF) [Persistent T] (s : Loc)
    (E : apply.AEnv GF) (ρ : ReqNames) (Γ : DistView) (mid : w64) (γa : auth.AuthNames)
    (hM : E.authMode = .on γa) (hau : ρ.kv.au = true)
    (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog) :
    ∀ md id Φ Ψe, readMember T s E ρ.rd Γ mid γa ∗ etcdLeaseRevokeSpecVOn Γ mid md id Φ Ψe ⊢
      |NC={⊤}=> client.etcdLeaseRevokeSpecOnW T E ρ md id (fun m => iprop(|NC={⊤}=> Φ m)) Ψe := by
  intro md id Φ Ψe
  unfold readMember etcdLeaseRevokeSpecVOn
  iintro ⟨⟨#Hs, #Hl, #Hw, #Hrd⟩, #HΨe, %n, #Hn, %Q, %L₀, #HL0, Hau, Hk⟩ Hnc
  imod readBridge_of_live s E ρ.rd γa (Γ.au mid) Γ.kv hM hk hr hau $$ [$Hs $Hl $Hrd] with #Hb
  simp only [auth.authPubLbM]
  imod memberFloor_watch (Γ.au mid) Γ.kv γa n $$ [$Hl $Hnc $Hn] with ⟨Hnc, #Hn'⟩
  imodintro; iframe Hnc
  iapply etcdLeaseRevokeSpecVOn_M T E ρ (memberView Γ γa) mid hM hk hh hr md id
    (fun m => iprop(|NC={⊤}=> Φ m)) Ψe (by
      intro _; iintro H Hnc; imod H with H; iapply H $$ Hnc)
  iframe Hw
  iunfold etcdLeaseRevokeSpecVOn
  iframe HΨe; iexists n; simp only [memberView, auth.authPubLbM]; iframe Hn'
  iexists Q, L₀; iframe HL0 Hau
  iintro %m Hq Hchk Hnc
  imod readBridge_leaseCheck γa (Γ.au mid) Γ.kv Γ.cl (auth.mdTokenOf md) n
    (fun _ => iprop(True)) (fun _ => iprop(True)) $$ [Hchk] with Hchk
  · iframe Hb Hchk
    iintro %i H; imodintro; iexact H
  imodintro; iframe Hnc
  iapply Hk $$ %m Hq Hchk

theorem readBridge_replyKeys (γa γ : auth.AuthNames) (k : KVNames) (n : Nat)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (keys : List GoString) :
    readBridge (GF := GF) γa γ k ∗
      ([∗list] key ∈ keys, auth.permVerdictFrom (.on γa) n info key [] .read GoInterface.nil) ⊢
      |={⊤}=> [∗list] key ∈ keys, auth.permVerdictFrom (.on γ) n info key [] .read GoInterface.nil := by
  induction keys with
  | nil => iintro -; imodintro; iapply BigSepL.bigSepL_nil.2; itrivial
  | cons x xs ih =>
    iintro ⟨#Hb, H⟩
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨H1, H⟩
    imod readBridge_perm γa γ k n info x [] .read GoInterface.nil $$ [$Hb $H1] with H1
    imod ih $$ [$Hb $H] with H
    imodintro
    iapply BigSepL.bigSepL_cons.2
    iframe H1 H

theorem etcdLeaseGrantSpecVOn_live (T : IProp GF) [Persistent T] (s : Loc)
    (E : apply.AEnv GF) (ρ : ReqNames) (Γ : DistView) (mid : w64) (γa : auth.AuthNames)
    (hM : E.authMode = .on γa) (hau : ρ.kv.au = true)
    (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog) :
    ∀ md id Φ Ψe, readMember T s E ρ.rd Γ mid γa ∗ etcdLeaseGrantSpecVOn Γ mid md id Φ Ψe ⊢
      |NC={⊤}=> client.etcdLeaseGrantSpecOnW T E ρ (mvcc.api.mvccLeases E.γ) md id (fun m => iprop(|NC={⊤}=> Φ m)) Ψe := by
  intro md id Φ Ψe
  unfold readMember etcdLeaseGrantSpecVOn
  iintro ⟨⟨#Hs, #Hl, #Hw, #Hrd⟩, #HΨe, %hz, %n, #Hn, %Q, %L₀, #HL0, Hau, Hk⟩ Hnc
  imod readBridge_of_live s E ρ.rd γa (Γ.au mid) Γ.kv hM hk hr hau $$ [$Hs $Hl $Hrd] with #Hb
  simp only [auth.authPubLbM]
  imod memberFloor_watch (Γ.au mid) Γ.kv γa n $$ [$Hl $Hnc $Hn] with ⟨Hnc, #Hn'⟩
  imodintro; iframe Hnc
  iapply etcdLeaseGrantSpecVOn_M T E ρ (mvcc.api.mvccLeases E.γ) (memberView Γ γa) mid hM hk hh hr md id
    (fun m => iprop(|NC={⊤}=> Φ m)) Ψe (by
      intro _; iintro H Hnc; imod H with H; iapply H $$ Hnc)
  iframe Hw
  iunfold etcdLeaseGrantSpecVOn
  iframe HΨe
  isplitr
  · ipureintro; exact hz
  iexists n; simp only [memberView, auth.authPubLbM]; iframe Hn'
  iexists Q, L₀; iframe HL0 Hau
  iintro %m %hid Hq Hchk Hnc
  imod readBridge_leaseCheck γa (Γ.au mid) Γ.kv Γ.cl (auth.mdTokenOf md) n
    (fun _ => iprop(True)) (fun _ => iprop(True)) $$ [Hchk] with Hchk
  · iframe Hb Hchk
    iintro %i H; imodintro; iexact H
  imodintro; iframe Hnc
  iapply Hk $$ %m %hid Hq Hchk

def leaseReadMember (T : IProp GF) (s : Loc) (E : apply.AEnv GF) (r : ReadNames)
    (Γ : DistView) (mid : w64) (γa : auth.AuthNames) : IProp GF :=
  iprop(readMember T s E r Γ mid γa ∗ lease.lessorRdInv (mvcc.api.mvccLeases E.γ))

instance leaseReadMember_persistent (T : IProp GF) [Persistent T] (s : Loc) (E : apply.AEnv GF)
    (r : ReadNames) (Γ : DistView) (mid : w64) (γa : auth.AuthNames) :
    Persistent (leaseReadMember T s E r Γ mid γa) := by
  unfold leaseReadMember; infer_instance

theorem etcdLeaseLeasesSpecVOn_live (T : IProp GF) [Persistent T] (s : Loc)
    (E : apply.AEnv GF) (ρ : ReqNames) (Γ : DistView) (mid : w64) (γa : auth.AuthNames)
    (hM : E.authMode = .on γa) (hau : ρ.kv.au = true)
    (hk : kvCongr ρ.kv Γ.kv) (hr : ρ.raft.raft.log = Γ.kv.rlog) :
    ∀ md u Φ Ψe, leaseReadMember T s E ρ.rd Γ mid γa ∗ etcdLeaseLeasesSpecVOn Γ mid md u Φ Ψe ⊢
      |NC={⊤}=> client.etcdLeaseLeasesSpecMdW T E (mvcc.api.mvccLeases E.γ) md u
        (fun m => iprop(|NC={⊤}=> Φ m)) Ψe := by
  intro md u Φ Ψe
  unfold leaseReadMember readMember etcdLeaseLeasesSpecVOn
  iintro ⟨⟨⟨#Hs, #Hl, #Hw, #Hrd⟩, #Hri⟩, #HΨe, %n, #Hn, Hk⟩ Hnc
  imod readBridge_of_live s E ρ.rd γa (Γ.au mid) Γ.kv hM hk hr hau $$ [$Hs $Hl $Hrd] with #Hb
  simp only [auth.authPubLbM]
  imod memberFloor_watch (Γ.au mid) Γ.kv γa n $$ [$Hl $Hnc $Hn] with ⟨Hnc, #Hn'⟩
  let γl := mvcc.api.mvccLeases E.γ
  imod lease.lessorLb_get γl ⊤ (fun _ _ => CoPset.mem_full) $$ Hri with ⟨%j, #Hj⟩
  imodintro; iframe Hnc
  iunfold client.etcdLeaseLeasesSpecMdW
  rw [hM]; simp only [auth.authPubLbM]
  iframe HΨe; iexists n, j; iframe Hn' Hj
  iintro %r %hnd ⟨%a, -, -, Hchk⟩ Hnc
  imod leaseCheckV_M T E γa hM Γ.cl _ n _ $$ [Hw Hchk] with Hchk
  · isplitr [Hchk]
    · iExactEq Hw; rfl
    iexact Hchk
  imod readBridge_leaseCheck γa (Γ.au mid) Γ.kv Γ.cl (auth.mdTokenOf md) n
    (fun info => iprop([∗list] id ∈ r.ids, leaseKeysVerdictFrom (.on γa) n info γl a id .read))
    (fun _ => iprop(True)) $$ [Hchk] with Hchk
  · iframe Hb Hchk
    iintro %info -; imodintro; itrivial
  imodintro; iframe Hnc
  iapply Hk $$ %r %hnd Hchk

theorem etcdLeaseTTLSpecVOn_live (T R : IProp GF) [Persistent T] (s : Loc)
    (E : apply.AEnv GF) (ρ : ReqNames) (Γ : DistView) (mid : w64) (γa : auth.AuthNames)
    (hM : E.authMode = .on γa) (hau : ρ.kv.au = true)
    (hk : kvCongr ρ.kv Γ.kv) (hr : ρ.raft.raft.log = Γ.kv.rlog) :
    ∀ md req Φ Ψe, leaseReadMember T s E ρ.rd Γ mid γa ∗ etcdLeaseTTLSpecVOn Γ mid md req Φ Ψe ⊢
      |NC={⊤}=> client.etcdLeaseTTLSpecMdW T R E (mvcc.api.mvccLeases E.γ) md req
        (fun m => iprop(|NC={⊤}=> Φ m)) Ψe := by
  intro md req Φ Ψe
  unfold leaseReadMember readMember etcdLeaseTTLSpecVOn
  iintro ⟨⟨⟨#Hs, #Hl, #Hw, #Hrd⟩, #Hri⟩, #HΨe, %n, #Hn, Hk⟩ Hnc
  imod readBridge_of_live s E ρ.rd γa (Γ.au mid) Γ.kv hM hk hr hau $$ [$Hs $Hl $Hrd] with #Hb
  simp only [auth.authPubLbM]
  imod memberFloor_watch (Γ.au mid) Γ.kv γa n $$ [$Hl $Hnc $Hn] with ⟨Hnc, #Hn'⟩
  let γl := mvcc.api.mvccLeases E.γ
  imod lease.lessorLb_get γl ⊤ (fun _ _ => CoPset.mem_full) $$ Hri with ⟨%j, #Hj⟩
  imodintro; iframe Hnc
  iunfold client.etcdLeaseTTLSpecMdW
  rw [hM]; simp only [auth.authPubLbM]
  iframe HΨe; iexists n, j; iframe Hn' Hj
  iintro %r %hid - Hchk Hkeys Hnc
  imod leaseCheckV_M T E γa hM Γ.cl _ n _ $$ [Hw Hchk] with Hchk
  · isplitr [Hchk]
    · iExactEq Hw; rfl
    iexact Hchk
  imod readBridge_leaseCheck γa (Γ.au mid) Γ.kv Γ.cl (auth.mdTokenOf md) n
    (fun info => if req.2 then leaseKeysVerdictFrom (.on γa) n info γl j req.1 .read else iprop(True))
    (fun _ => iprop(True)) $$ [Hchk] with Hchk
  · iframe Hb Hchk
    iintro %info -; imodintro; itrivial
  cases req.2 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    imodintro; iframe Hnc
    iapply Hk $$ %r %hid Hchk Hkeys
  | true =>
    simp only [↓reduceIte]
    imod leaseCheckV_M T E γa hM Γ.cl _ n _ $$ [Hw Hkeys] with Hkeys
    · isplitr [Hkeys]
      · iExactEq Hw; rfl
      iexact Hkeys
    imod readBridge_leaseCheck γa (Γ.au mid) Γ.kv Γ.cl (auth.mdTokenOf md) n
      (fun info => [∗list] k ∈ r.keys, auth.permVerdictFrom (.on γa) n info k [] .read GoInterface.nil)
      (fun info => [∗list] k ∈ r.keys, auth.permVerdictFrom (.on (Γ.au mid)) n info k [] .read GoInterface.nil)
      $$ [Hkeys] with Hkeys
    · iframe Hb Hkeys
      iintro %info H
      iapply readBridge_replyKeys γa (Γ.au mid) Γ.kv n info r.keys $$ [$Hb $H]
    imodintro; iframe Hnc
    iapply Hk $$ %r %hid Hchk Hkeys

/-- **The lease runs, given the member's four conversions** (#98 srvd-on2, 2026-12-19): `authLeaseRuns_of_server`'s
proof with its bridge abstracted to a persistent `P` converting the four runs, and the lessor's reader side in place of
the member's lease readiness; the no-crash member (`ServeOnNCLinked.lean`) has both without a bridge. Over a TTL
contract `wp_ttl : leaseTimeToLive.specPeer` (narrow R1, 2026-12-21; `authLeaseRuns_of_conv` is the instance at the linked one under
`leasePeersOk`). -/
theorem authLeaseRuns_of_convP [HasExt reflectExt]
    (wp_ttl : EtcdServer.leaseTimeToLive.specPeer (GF := GF) (hG := hG)) (ql pl s : Loc) (A : v3rpc.KVAns GF)
    (lcid lmid : w64) (E : apply.AEnv GF) (ρ : ReqNames) (il im iu : GoFunc) (γa : auth.AuthNames)
    (Γ : DistView) (mid : w64) (hk : kvCongr ρ.kv Γ.kv)
    (hM : E.authMode = .on γa) (HL : srvLevels (GF := GF))
    (hau : ρ.kv.au = true) (hA : A.revR = mvcc.api.mvccReaders E.γ 1)
    (HT : threadBound GF ≤ 2 ^ 30 - 1) (Hrb : receiptBound GF ≤ 2 ^ 62)
    (P : IProp GF) [Persistent P]
    (hGr : ∀ (mh : val) (srv : GoInterface) (ics : List GoFunc),
      P ∗ grpcRunOkMd mh srv ics (client.etcdLeaseGrantSpecOn (srvTLSId s) E ρ (mvcc.api.mvccLeases E.γ)) ⊢
        grpcRunOkMd (Req := pbLeaseGrantRequest) (Rep := pbLeaseGrantResponse) mh srv ics (etcdLeaseGrantSpecVOn Γ mid))
    (hRv : ∀ (mh : val) (srv : GoInterface) (ics : List GoFunc),
      P ∗ grpcRunOkMd mh srv ics (client.etcdLeaseRevokeSpecOn (srvTLSId s) E ρ) ⊢
        grpcRunOkMd (Req := pbLeaseRevokeRequest) (Rep := pbLeaseRevokeResponse) mh srv ics
          (etcdLeaseRevokeSpecVOn Γ mid))
    (hLs : ∀ (mh : val) (srv : GoInterface) (ics : List GoFunc),
      P ∗ grpcRunOkMd mh srv ics (client.etcdLeaseLeasesSpecMd (srvTLSId s) E (mvcc.api.mvccLeases E.γ)) ⊢
        grpcRunOkMd (Req := pbLeaseLeasesRequest) (Rep := pbLeaseLeasesResponse) mh srv ics
          (etcdLeaseLeasesSpecVOn Γ mid))
    (hTl : ∀ (mh : val) (srv : GoInterface) (ics : List GoFunc),
      P ∗ grpcRunOkMd mh srv ics (client.etcdLeaseTTLSpecMd (srvTLSId s)
          (leaseTTLRow s (mvcc.api.mvccLeases E.γ)) E (mvcc.api.mvccLeases E.γ)) ⊢
        grpcRunOkMd (Req := pbLeaseTimeToLiveRequest) (Rep := pbLeaseTimeToLiveResponse) mh srv ics
          (etcdLeaseTTLSpecVOn Γ mid)) :
    P ∗ srvLessorRd s (mvcc.api.mvccLeases E.γ) ∗ lease.lessorRdPool (mvcc.api.mvccLeases E.γ) ∗ srvPeerRt s ∗ srvAuthLb s E ∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ □ (|==> idCred ρ.ids 1) ∗
      v3rpc.quotaLeaseServerAt ql
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #pl⟩ s ∗
      v3rpc.leaseServerAt pl s A lcid lmid ∗
      srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗ srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
      srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
      srvRevokeBuilt s E ∗ srvRunPool s E ρ.rd ⊢
    □ (⌜Γ.kv.lm = .revocable⌝ -∗ authLeaseRuns Γ mid ql [il, im, iu]) := by
  iintro ⟨#HP, #Hlrd, #Hpool, #Hprt, #Hlb, #Pv, #Ps, #HreqM, #HrdM, #HNR, #Hq, #Hat, #Hil, #Him, #Hiu, #Hb, #Hrpl⟩ !> %hm
  have hlm : ρ.rd.kv.lm = .revocable := hk.2.2.2.2.2.2.2.2.1.trans hm
  ihave #Hruns := localLeaseRuns_of_rdP wp_ttl ql pl s A lcid lmid E ρ il im iu γa hM hlm HL
    hau hA HT Hrb $$ []
  · iframe #
  iunfold localLeaseRuns at Hruns
  icases Hruns with ⟨#HG, #HR, #HLs, #HTTL⟩
  iunfold authLeaseRuns
  isplitr
  · iapply hGr
    iframe HP HG
  isplitr
  · iapply hRv
    iframe HP HR
  isplitr
  · iapply hLs
    iframe HP HLs
  iapply hTl
  iframe HP HTTL

/-- `authLeaseRuns_of_convP` at the linked TTL contract under the deployment's `leasePeersOk`. -/
theorem authLeaseRuns_of_conv [HasExt reflectExt] (ql pl s : Loc) (A : v3rpc.KVAns GF)
    (lcid lmid : w64) (E : apply.AEnv GF) (ρ : ReqNames) (il im iu : GoFunc) (γa : auth.AuthNames)
    (Γ : DistView) (mid : w64) (hk : kvCongr ρ.kv Γ.kv)
    (hM : E.authMode = .on γa) (HL : srvLevels (GF := GF))
    (hau : ρ.kv.au = true) (hA : A.revR = mvcc.api.mvccReaders E.γ 1)
    (HT : threadBound GF ≤ 2 ^ 30 - 1) (Hrb : receiptBound GF ≤ 2 ^ 62) (hP : leasePeersOk)
    (P : IProp GF) [Persistent P]
    (hGr : ∀ (mh : val) (srv : GoInterface) (ics : List GoFunc),
      P ∗ grpcRunOkMd mh srv ics (client.etcdLeaseGrantSpecOn (srvTLSId s) E ρ (mvcc.api.mvccLeases E.γ)) ⊢
        grpcRunOkMd (Req := pbLeaseGrantRequest) (Rep := pbLeaseGrantResponse) mh srv ics (etcdLeaseGrantSpecVOn Γ mid))
    (hRv : ∀ (mh : val) (srv : GoInterface) (ics : List GoFunc),
      P ∗ grpcRunOkMd mh srv ics (client.etcdLeaseRevokeSpecOn (srvTLSId s) E ρ) ⊢
        grpcRunOkMd (Req := pbLeaseRevokeRequest) (Rep := pbLeaseRevokeResponse) mh srv ics
          (etcdLeaseRevokeSpecVOn Γ mid))
    (hLs : ∀ (mh : val) (srv : GoInterface) (ics : List GoFunc),
      P ∗ grpcRunOkMd mh srv ics (client.etcdLeaseLeasesSpecMd (srvTLSId s) E (mvcc.api.mvccLeases E.γ)) ⊢
        grpcRunOkMd (Req := pbLeaseLeasesRequest) (Rep := pbLeaseLeasesResponse) mh srv ics
          (etcdLeaseLeasesSpecVOn Γ mid))
    (hTl : ∀ (mh : val) (srv : GoInterface) (ics : List GoFunc),
      P ∗ grpcRunOkMd mh srv ics (client.etcdLeaseTTLSpecMd (srvTLSId s)
          (leaseTTLRow s (mvcc.api.mvccLeases E.γ)) E (mvcc.api.mvccLeases E.γ)) ⊢
        grpcRunOkMd (Req := pbLeaseTimeToLiveRequest) (Rep := pbLeaseTimeToLiveResponse) mh srv ics
          (etcdLeaseTTLSpecVOn Γ mid)) :
    P ∗ srvLessorRd s (mvcc.api.mvccLeases E.γ) ∗ lease.lessorRdPool (mvcc.api.mvccLeases E.γ) ∗ srvPeerRt s ∗ srvAuthLb s E ∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ □ (|==> idCred ρ.ids 1) ∗
      v3rpc.quotaLeaseServerAt ql
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #pl⟩ s ∗
      v3rpc.leaseServerAt pl s A lcid lmid ∗
      srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗ srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
      srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
      srvRevokeBuilt s E ∗ srvRunPool s E ρ.rd ⊢
    □ (⌜Γ.kv.lm = .revocable⌝ -∗ authLeaseRuns Γ mid ql [il, im, iu]) :=
  authLeaseRuns_of_convP (EtcdServer.wp_leaseTimeToLive hP) ql pl s A lcid lmid E ρ il im iu γa Γ mid hk hM HL hau hA HT
    Hrb P hGr hRv hLs hTl

theorem leaseReadMember_readMember (T : IProp GF) (s : Loc) (E : apply.AEnv GF) (r : ReadNames)
    (Γ : DistView) (mid : w64) (γa : auth.AuthNames) :
    leaseReadMember T s E r Γ mid γa ⊢ readMember T s E r Γ mid γa := by
  unfold leaseReadMember
  iintro ⟨H, -⟩
  iexact H

theorem authLeaseRuns_of_server [HasExt reflectExt] (ql pl s : Loc) (A : v3rpc.KVAns GF)
    (lcid lmid : w64) (E : apply.AEnv GF) (ρ : ReqNames) (il im iu : GoFunc) (γa : auth.AuthNames)
    (Γ : DistView) (mid : w64) (hk : kvCongr ρ.kv Γ.kv)
    (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hM : E.authMode = .on γa) (HL : srvLevels (GF := GF))
    (hau : ρ.kv.au = true) (hA : A.revR = mvcc.api.mvccReaders E.γ 1)
    (HT : threadBound GF ≤ 2 ^ 30 - 1) (Hrb : receiptBound GF ≤ 2 ^ 62) (hP : leasePeersOk) :
    readMember (srvTLSId s) s E ρ.rd Γ mid γa ∗
    server.memberLeaseReady s E ρ.rd Γ.kv.lm ∗ srvAuthLb s E ∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ □ (|==> idCred ρ.ids 1) ∗
      v3rpc.quotaLeaseServerAt ql
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #pl⟩ s ∗
      v3rpc.leaseServerAt pl s A lcid lmid ∗
      srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗ srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
      srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
      srvRevokeBuilt s E ∗ srvRunPool s E ρ.rd ⊢
    □ (⌜Γ.kv.lm = .revocable⌝ -∗ authLeaseRuns Γ mid ql [il, im, iu]) := by
  let T : IProp GF := srvTLSId s
  let γl := mvcc.api.mvccLeases E.γ
  have hrm := leaseReadMember_readMember T s E ρ.rd Γ mid γa
  iintro ⟨#Hmem, #Hready, #Hrest⟩
  ihave #Hlr := server.memberLeaseReady_reader s E ρ.rd Γ.kv.lm $$ Hready
  ihave ⟨#Hlrd, #Hpool⟩ := server.memberLeaseAt_lessorRd s E Γ.kv.lm $$ Hlr
  ihave #Hprt := server.memberLeaseAt_peerRt s E Γ.kv.lm $$ Hlr
  ihave #Hread : leaseReadMember T s E ρ.rd Γ mid γa $$ []
  · iunfold leaseReadMember
    ihave #Hlrd' := Hlrd
    iunfold srvLessorRd at Hlrd'
    icases Hlrd' with ⟨%lp, -, #Hinv⟩
    iunfold lease.lessorInv at Hinv
    icases Hinv with ⟨-, -, -, #Hri⟩
    iframe Hmem Hri
  iapply (authLeaseRuns_of_conv ql pl s A lcid lmid E ρ il im iu γa Γ mid hk hM HL hau hA HT Hrb hP
    (leaseReadMember T s E ρ.rd Γ mid γa)
    (fun _ _ _ => grpcRunOkMd_lease (Req := pbLeaseGrantRequest) (Rep := pbLeaseGrantResponse) _ _ _ _ _ _
      (fun md id Φ Ψe => (Iris.BI.sep_mono_left hrm).trans
        (etcdLeaseGrantSpecVOn_live T s E ρ Γ mid γa hM hau hk hh hr md id Φ Ψe)))
    (fun _ _ _ => grpcRunOkMd_lease (Req := pbLeaseRevokeRequest) (Rep := pbLeaseRevokeResponse) _ _ _ _ _ _
      (fun md id Φ Ψe => (Iris.BI.sep_mono_left hrm).trans
        (etcdLeaseRevokeSpecVOn_live T s E ρ Γ mid γa hM hau hk hh hr md id Φ Ψe)))
    (fun _ _ _ => grpcRunOkMd_lease (Req := pbLeaseLeasesRequest) (Rep := pbLeaseLeasesResponse) _ _ _ _ _ _
      (etcdLeaseLeasesSpecVOn_live T s E ρ Γ mid γa hM hau hk hr))
    (fun _ _ _ => grpcRunOkMd_lease (Req := pbLeaseTimeToLiveRequest) (Rep := pbLeaseTimeToLiveResponse) _ _ _ _ _ _
      (etcdLeaseTTLSpecVOn_live T (leaseTTLRow s γl) s E ρ Γ mid γa hM hau hk hr)))
  isplitr
  · iexact Hread
  isplitr
  · iexact Hlrd
  isplitr
  · iexact Hpool
  isplitr
  · iexact Hprt
  iexact Hrest

end served
end etcd_dist
end EtcdGrove
end Perennial

#print axioms Perennial.EtcdGrove.etcd_dist.authLeaseRuns_of_server
