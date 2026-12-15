/- Authenticated lease RPCs at the active member's handler table. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLoggerRunB
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthServeKVLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseServeAtLinked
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

variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
open go_etcd_io.etcd.api.v3 authon
set_option maxHeartbeats 2200000

abbrev localLeaseRuns (γl : GName) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ql : Loc) (ics : List GoFunc) : IProp GF :=
  iprop(grpcRunOkMd (Req := pbLeaseGrantRequest) (Rep := pbLeaseGrantResponse)
      (@! etcdserverpb._Lease_LeaseGrant_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql)
      ics (client.etcdLeaseGrantSpecOn (srvTLSId s) E ρ γl) ∗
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

theorem localLeaseRuns_of_server (ql pl s : Loc) (A : v3rpc.KVAns GF)
    (lcid lmid : w64) (E : apply.AEnv GF) (ρ : ReqNames) (il im iu : GoFunc) (γa : auth.AuthNames)
    (Γ : DistView) (mid : w64) (hk : kvCongr ρ.kv Γ.kv) (hm : Γ.kv.lm = .revocable)
    (hγa : E.authMode = .on γa) (hlm : ρ.rd.kv.lm = .revocable) (HL : srvLevels (GF := GF))
    (hau : ρ.kv.au = true) (hA : A.revR = mvcc.api.mvccReaders E.γ 1)
    (HT : threadBound GF ≤ 2 ^ 30 - 1) (Hrb : receiptBound GF ≤ 2 ^ 62) (hP : leasePeersOk) :
    serveLeaseLink Γ mid E ∗ server.memberLeaseReady s E ρ.rd .revocable ∗ srvAuthLb s E ∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ □ (|==> idCred ρ.ids 1) ∗
      v3rpc.quotaLeaseServerAt ql
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #pl⟩ s ∗
      v3rpc.leaseServerAt pl s A lcid lmid ∗
      srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗ srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
      srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
      srvRevokeBuilt s E ∗ srvRunPool s E ρ.rd ⊢
    □ localLeaseRuns (Γ.ls mid) s E ρ ql [il, im, iu] := by
  iintro ⟨#Hlink, #Hready, #Hlb, #Pv, #Ps, #HreqM, #HrdM, #HNR, #Hq, #Hat, #Hil, #Him, #Hiu, #Hb, #Hrpl⟩
  ihave #Hauth := srvAuthAt_of_viewsM ρ.kv.au s E ρ ρ.rd $$ []
  · iframe #
  have hlg : srvGrantsLeases E ρ := by
    unfold srvGrantsLeases; rw [KVNames.lg_eq, hlm]; decide
  ihave #Hgrant := v3rpc.lessorGrantOkReceipt_server (client.grantLiveAt (Γ.ls mid))
    s E ρ ρ.rd (client.etcdKVSlot s E ρ.rd) hlg (fun m => m.2 = W64 0) (fun _ h _ => h) $$ []
  · iframe #
    isplitr
    · iintro !> %m -
      iunfold client.grantLiveAt
      iapply grantObserve_live s E ρ Γ mid hk hm m $$ [$HrdM $Hlink]
    iapply client.etcdKVSlot_lease
  have hae : ρ.kv.au = E.authOn := by unfold apply.AEnv.authOn; rw [hγa, hau]; rfl
  ihave #Hwr := client.etcd_leaseRunOks_onAt (Γ.ls mid) ql pl s A lcid lmid E ρ ρ.rd il im iu γa hγa hlm rfl HL $$ []
  · rw [← hau, ← hae]; iframe #
  simp only [client.etcdLeaseMethodsOnAt, pbLeaseGrantRequestT, pbLeaseGrantResponseT,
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
  ihave #Hlr := server.memberLeaseReady_reader s E ρ.rd .revocable $$ Hready
  ihave ⟨#Hlrd, #Hpool⟩ := server.memberLeaseAt_lessorRd s E .revocable $$ Hlr
  ihave #HLR := v3rpc.raftLeaseRead_server s E ρ γr (mvcc.api.mvccLeases E.γ) cs ms HT
      Hrb hP $$ []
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
    (tok : Option GoString) (n : Nat) (K K' : go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF) :
    readBridge γa γ k ∗ (∀ info, K info ={⊤}=∗ K' info) ∗ leaseCheckV γa k.rlog tok n K ⊢
      |={⊤}=> leaseCheckV γ k.rlog tok n K' := by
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
  iapply etcdLeaseRevokeSpecVOn_M T E ρ (memberView Γ γa) mid hM hk hh hr md id _ Ψe
  iframe Hw
  iunfold etcdLeaseRevokeSpecVOn
  iframe HΨe; iexists n; simp only [memberView, auth.authPubLbM]; iframe Hn'
  iexists Q, L₀; iframe HL0 Hau
  iintro %m Hq Hchk Hnc
  imod readBridge_leaseCheck γa (Γ.au mid) Γ.kv (auth.mdTokenOf md) n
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
      |NC={⊤}=> client.etcdLeaseGrantSpecOnW T E ρ (Γ.ls mid) md id (fun m => iprop(|NC={⊤}=> Φ m)) Ψe := by
  intro md id Φ Ψe
  unfold readMember etcdLeaseGrantSpecVOn
  iintro ⟨⟨#Hs, #Hl, #Hw, #Hrd⟩, #HΨe, %hz, %n, #Hn, %Q, %L₀, #HL0, Hau, Hk⟩ Hnc
  imod readBridge_of_live s E ρ.rd γa (Γ.au mid) Γ.kv hM hk hr hau $$ [$Hs $Hl $Hrd] with #Hb
  simp only [auth.authPubLbM]
  imod memberFloor_watch (Γ.au mid) Γ.kv γa n $$ [$Hl $Hnc $Hn] with ⟨Hnc, #Hn'⟩
  imodintro; iframe Hnc
  iapply etcdLeaseGrantSpecVOn_M T E ρ (Γ.ls mid) (memberView Γ γa) mid hM hk hh hr rfl md id _ Ψe
  iframe Hw
  iunfold etcdLeaseGrantSpecVOn
  iframe HΨe
  isplitr
  · ipureintro; exact hz
  iexists n; simp only [memberView, auth.authPubLbM]; iframe Hn'
  iexists Q, L₀; iframe HL0 Hau
  iintro %m %hid Hlive Hq Hchk Hnc
  imod readBridge_leaseCheck γa (Γ.au mid) Γ.kv (auth.mdTokenOf md) n
    (fun _ => iprop(True)) (fun _ => iprop(True)) $$ [Hchk] with Hchk
  · iframe Hb Hchk
    iintro %i H; imodintro; iexact H
  imodintro; iframe Hnc
  iapply Hk $$ %m %hid Hlive Hq Hchk

/-- The lease table survives restarts by id. Authentication follows the
member's auth history. The per-key verdicts stay with the local lessor. -/
def leaseListEntry (Γ : DistView) (mid : w64) :
    GrpcMd → Unit → (LeaseLeasesRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md _ Φ Ψe =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ n m : Nat, auth.authPubLbM (.on (Γ.au mid)) n ∗ lease.lessorLb (Γ.ls mid) m ∗
      ∀ r : LeaseLeasesRespM, ⌜r.ids.Nodup⌝ -∗
        (∃ i : Nat, ⌜m ≤ i⌝ ∗ lease.leaseIdsAt (Γ.ls mid) i r.ids ∗
          leaseCheckV (Γ.au mid) Γ.kv.rlog (auth.mdTokenOf md) n (fun _ => iprop(True))) -∗ Φ r)

/-- With keys requested, the response carries the permission verdict for
every returned key in the stable auth history. -/
def leaseTTLEntry (Γ : DistView) (mid : w64) :
    GrpcMd → w64 × Bool → (LeaseTTLRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md req Φ Ψe =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ n m : Nat, auth.authPubLbM (.on (Γ.au mid)) n ∗ lease.lessorLb (Γ.ls mid) m ∗
      ∀ r : LeaseTTLRespM, ⌜r.id = req.1⌝ -∗
        leaseCheckV (Γ.au mid) Γ.kv.rlog (auth.mdTokenOf md) n (fun _ => iprop(True)) -∗
        (if req.2 then leaseCheckV (Γ.au mid) Γ.kv.rlog (auth.mdTokenOf md) n
            (fun info => [∗list] k ∈ r.keys,
              auth.permVerdictFrom (.on (Γ.au mid)) n info k [] .read GoInterface.nil)
         else iprop(True)) -∗ Φ r)

def leaseReadMember (T : IProp GF) (s : Loc) (E : apply.AEnv GF) (r : ReadNames)
    (Γ : DistView) (mid : w64) (γa : auth.AuthNames) : IProp GF :=
  iprop(readMember T s E r Γ mid γa ∗ serveLeaseLink Γ mid E ∗
    server.memberTag E r ∗ lease.lessorRdInv (mvcc.api.mvccLeases E.γ))

instance leaseReadMember_persistent (T : IProp GF) [Persistent T] (s : Loc) (E : apply.AEnv GF)
    (r : ReadNames) (Γ : DistView) (mid : w64) (γa : auth.AuthNames) :
    Persistent (leaseReadMember T s E r Γ mid γa) := by
  unfold leaseReadMember; infer_instance

theorem leaseListEntry_live (T : IProp GF) [Persistent T] (s : Loc)
    (E : apply.AEnv GF) (ρ : ReqNames) (Γ : DistView) (mid : w64) (γa : auth.AuthNames)
    (hM : E.authMode = .on γa) (hau : ρ.kv.au = true) (hm : Γ.kv.lm = .revocable)
    (hk : kvCongr ρ.kv Γ.kv) (hr : ρ.raft.raft.log = Γ.kv.rlog) :
    ∀ md u Φ Ψe, leaseReadMember T s E ρ.rd Γ mid γa ∗ leaseListEntry Γ mid md u Φ Ψe ⊢
      |NC={⊤}=> client.etcdLeaseLeasesSpecMdW T E (mvcc.api.mvccLeases E.γ) md u
        (fun m => iprop(|NC={⊤}=> Φ m)) Ψe := by
  intro md u Φ Ψe
  unfold leaseReadMember readMember leaseListEntry
  iintro ⟨⟨⟨#Hs, #Hl, #Hw, #Hrd⟩, #Hlink, #Htag, #Hri⟩, #HΨe, %n, %i, #Hn, #Hi, Hk⟩ Hnc
  imod readBridge_of_live s E ρ.rd γa (Γ.au mid) Γ.kv hM hk hr hau $$ [$Hs $Hl $Hrd] with #Hb
  simp only [auth.authPubLbM]
  imod memberFloor_watch (Γ.au mid) Γ.kv γa n $$ [$Hl $Hnc $Hn] with ⟨Hnc, #Hn'⟩
  ihave #Hstart := leaseview.listingFloor_of_server s E ρ Γ mid hk hm $$ [$Hrd $Hlink $Htag $Hri]
  have hn : Γ.kv.lm ≠ .none := by rw [hm]; decide
  simp only [serveLeaseLink, hn, ↓reduceIte]
  icases Hlink with ⟨#Hstable, #Hlive, -⟩
  let γl := mvcc.api.mvccLeases E.γ
  imod leaseview.stable_lb (Γ.ls mid) Γ.kv i ⊤ CoPset.subseteq_top $$ [$Hstable $Hi] with #Hseen
  imod Hstart $$ %i Hseen Hnc with ⟨Hnc, #Hfloor⟩
  iunfold leaseview.listingFloor at Hfloor
  icases Hfloor with ⟨%j, #Hj, #Hlater⟩
  imodintro; iframe Hnc
  iunfold client.etcdLeaseLeasesSpecMdW
  rw [hM]; simp only [auth.authPubLbM]
  iframe HΨe; iexists n, j; iframe Hn' Hj
  iintro %r %hnd ⟨%a, %hja, #Hids, Hchk⟩ Hnc
  imod Hlater $$ %a %r.ids %hja Hids with ⟨%P, #HP, #Htag', %hp⟩
  imod leaseview.ids_observe (Γ.ls mid) Γ.kv γl P r.ids a hp.2.1 hp.2.2
    $$ [$Hstable $Hlive $HP $Hids $Htag' $Hnc] with ⟨Hnc, #Hids'⟩
  ihave Hchk := leaseCheckV_M T E γa hM Γ.kv.rlog _ n _ $$ [Hw Hchk]
  · isplitr [Hchk]
    · iExactEq Hw; rfl
    iexact Hchk
  imod readBridge_leaseCheck γa (Γ.au mid) Γ.kv (auth.mdTokenOf md) n
    (fun info => iprop([∗list] id ∈ r.ids, leaseKeysVerdictFrom (.on γa) n info γl a id .read))
    (fun _ => iprop(True)) $$ [Hchk] with Hchk
  · iframe Hb Hchk
    iintro %info -; imodintro; itrivial
  imodintro; iframe Hnc
  iapply Hk $$ %r %hnd
  iexists P.length; iframe Hids' Hchk
  ipureintro; exact hp.1

theorem leaseTTLEntry_live (T R : IProp GF) [Persistent T] (s : Loc)
    (E : apply.AEnv GF) (ρ : ReqNames) (Γ : DistView) (mid : w64) (γa : auth.AuthNames)
    (hM : E.authMode = .on γa) (hau : ρ.kv.au = true)
    (hk : kvCongr ρ.kv Γ.kv) (hr : ρ.raft.raft.log = Γ.kv.rlog) :
    ∀ md req Φ Ψe, leaseReadMember T s E ρ.rd Γ mid γa ∗ leaseTTLEntry Γ mid md req Φ Ψe ⊢
      |NC={⊤}=> client.etcdLeaseTTLSpecMdW T R E (mvcc.api.mvccLeases E.γ) md req
        (fun m => iprop(|NC={⊤}=> Φ m)) Ψe := by
  intro md req Φ Ψe
  unfold leaseReadMember readMember leaseTTLEntry
  iintro ⟨⟨⟨#Hs, #Hl, #Hw, #Hrd⟩, -, -, #Hri⟩, #HΨe, %n, %i, #Hn, -, Hk⟩ Hnc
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
  ihave Hchk := leaseCheckV_M T E γa hM Γ.kv.rlog _ n _ $$ [Hw Hchk]
  · isplitr [Hchk]
    · iExactEq Hw; rfl
    iexact Hchk
  imod readBridge_leaseCheck γa (Γ.au mid) Γ.kv (auth.mdTokenOf md) n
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
    ihave Hkeys := leaseCheckV_M T E γa hM Γ.kv.rlog _ n _ $$ [Hw Hkeys]
    · isplitr [Hkeys]
      · iExactEq Hw; rfl
      iexact Hkeys
    imod readBridge_leaseCheck γa (Γ.au mid) Γ.kv (auth.mdTokenOf md) n
      (fun info => [∗list] k ∈ r.keys, auth.permVerdictFrom (.on γa) n info k [] .read GoInterface.nil)
      (fun info => [∗list] k ∈ r.keys, auth.permVerdictFrom (.on (Γ.au mid)) n info k [] .read GoInterface.nil)
      $$ [Hkeys] with Hkeys
    · iframe Hb Hkeys
      iintro %info H
      iapply readBridge_replyKeys γa (Γ.au mid) Γ.kv n info r.keys $$ [$Hb $H]
    imodintro; iframe Hnc
    iapply Hk $$ %r %hid Hchk Hkeys

abbrev authLeaseRunsAt (Γ : DistView) (mid : w64) (ql : Loc) (ics : List GoFunc) : IProp GF :=
  iprop(grpcRunOkMd (Req := pbLeaseGrantRequest) (Rep := pbLeaseGrantResponse)
      (@! etcdserverpb._Lease_LeaseGrant_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql)
      ics (etcdLeaseGrantSpecVOn Γ mid) ∗
    grpcRunOkMd (Req := pbLeaseRevokeRequest) (Rep := pbLeaseRevokeResponse)
      (@! etcdserverpb._Lease_LeaseRevoke_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql)
      ics (etcdLeaseRevokeSpecVOn Γ mid) ∗
    grpcRunOkMd (Req := pbLeaseLeasesRequest) (Rep := pbLeaseLeasesResponse)
      (@! etcdserverpb._Lease_LeaseLeases_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql)
      ics (leaseListEntry Γ mid) ∗
    grpcRunOkMd (Req := pbLeaseTimeToLiveRequest) (Rep := pbLeaseTimeToLiveResponse)
      (@! etcdserverpb._Lease_LeaseTimeToLive_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql)
      ics (leaseTTLEntry Γ mid))

theorem authLeaseRuns_of_server (ql pl s : Loc) (A : v3rpc.KVAns GF)
    (lcid lmid : w64) (E : apply.AEnv GF) (ρ : ReqNames) (il im iu : GoFunc) (γa : auth.AuthNames)
    (Γ : DistView) (mid : w64) (hk : kvCongr ρ.kv Γ.kv) (hm : Γ.kv.lm = .revocable)
    (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hM : E.authMode = .on γa) (HL : srvLevels (GF := GF))
    (hau : ρ.kv.au = true) (hA : A.revR = mvcc.api.mvccReaders E.γ 1)
    (HT : threadBound GF ≤ 2 ^ 30 - 1) (Hrb : receiptBound GF ≤ 2 ^ 62) (hP : leasePeersOk) :
    readMember (srvTLSId s) s E ρ.rd Γ mid γa ∗
    serveLeaseLink Γ mid E ∗ server.memberLeaseReady s E ρ.rd Γ.kv.lm ∗ srvAuthLb s E ∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ □ (|==> idCred ρ.ids 1) ∗
      v3rpc.quotaLeaseServerAt ql
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #pl⟩ s ∗
      v3rpc.leaseServerAt pl s A lcid lmid ∗
      srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗ srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
      srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
      srvRevokeBuilt s E ∗ srvRunPool s E ρ.rd ⊢
    □ authLeaseRunsAt Γ mid ql [il, im, iu] := by
  have hlm : ρ.rd.kv.lm = .revocable := hk.2.2.2.2.2.2.2.2.1.trans hm
  rw [hm]
  iintro ⟨#Hmem, #Hlink, #Hready, #Hlb, #Pv, #Ps, #HreqM, #HrdM, #HNR, #Hq, #Hat, #Hil, #Him, #Hiu, #Hb, #Hrpl⟩
  ihave #Hruns := localLeaseRuns_of_server ql pl s A lcid lmid E ρ il im iu γa Γ mid hk hm hM hlm HL
    hau hA HT Hrb hP $$ []
  · iframe #
  iunfold localLeaseRuns at Hruns
  icases Hruns with ⟨#HG, #HR, #HLs, #HTTL⟩
  let T : IProp GF := srvTLSId s
  let γl := mvcc.api.mvccLeases E.γ
  ihave #Hread : leaseReadMember T s E ρ.rd Γ mid γa $$ []
  · iunfold leaseReadMember
    iunfold server.memberLeaseReady at Hready
    simp only [ite_true]
    icases Hready with ⟨#Hl, #Htag⟩
    ihave ⟨#Hlrd, -⟩ := server.memberLeaseAt_lessorRd s E .revocable $$ Hl
    iunfold srvLessorRd at Hlrd
    icases Hlrd with ⟨%lp, -, #Hinv⟩
    iunfold lease.lessorInv at Hinv
    icases Hinv with ⟨-, -, -, #Hri⟩
    iframe Hmem Hlink Htag Hri
  imodintro
  iunfold authLeaseRunsAt
  isplitr
  · iapply (grpcRunOkMd_lease (Req := pbLeaseGrantRequest) (Rep := pbLeaseGrantResponse) _ _ _
      (readMember T s E ρ.rd Γ mid γa) (client.etcdLeaseGrantSpecOn T E ρ (Γ.ls mid))
      (etcdLeaseGrantSpecVOn Γ mid) (etcdLeaseGrantSpecVOn_live T s E ρ Γ mid γa hM hau hk hh hr))
    iframe Hmem HG
  isplitr
  · iapply (grpcRunOkMd_lease (Req := pbLeaseRevokeRequest) (Rep := pbLeaseRevokeResponse) _ _ _
      (readMember T s E ρ.rd Γ mid γa) (client.etcdLeaseRevokeSpecOn T E ρ)
      (etcdLeaseRevokeSpecVOn Γ mid) (etcdLeaseRevokeSpecVOn_live T s E ρ Γ mid γa hM hau hk hh hr))
    iframe Hmem HR
  isplitr
  · iapply (grpcRunOkMd_lease (Req := pbLeaseLeasesRequest) (Rep := pbLeaseLeasesResponse) _ _ _
      (leaseReadMember T s E ρ.rd Γ mid γa) (client.etcdLeaseLeasesSpecMd T E γl)
      (leaseListEntry Γ mid) (leaseListEntry_live T s E ρ Γ mid γa hM hau hm hk hr))
    iframe Hread HLs
  iapply (grpcRunOkMd_lease (Req := pbLeaseTimeToLiveRequest) (Rep := pbLeaseTimeToLiveResponse) _ _ _
    (leaseReadMember T s E ρ.rd Γ mid γa) (client.etcdLeaseTTLSpecMd T (leaseTTLRow s γl) E γl)
    (leaseTTLEntry Γ mid) (leaseTTLEntry_live T (leaseTTLRow s γl) s E ρ Γ mid γa hM hau hk hr))
  iframe Hread HTTL

end served
end etcd_dist
end EtcdGrove
end Perennial

#print axioms Perennial.EtcdGrove.etcd_dist.authLeaseRuns_of_server
