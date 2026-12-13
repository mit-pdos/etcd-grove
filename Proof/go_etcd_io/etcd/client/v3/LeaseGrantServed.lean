/-
**etcd's lease grant and listing, served at the lessor's history** (the lease-grant plan's 2.2,
2026-11-03, `notes/lease-grant-plan.md`). Lean-first (no Rocq counterpart).

The analogue of `LeaseReadServed.lean` for a cluster that grants leases: the `*LeaseServer`'s
`LeaseGrant` and `LeaseLeases`, promoted through the `*quotaLeaseServer`, meet the client's specs at
the lessor `γl`'s history (`etcdLeaseGrantSpec`, `etcdLeaseLeasesSpec`, `InvLeaseGrant.lean`):

* `etcd_leaseGrantHandlerOkL`: over the grant contract at the lessor's history
  (`v3rpc.lessorGrantOkLM`, with auth off), the reply's lease was granted at an index of the history;
* `etcd_leaseLeasesHandlerOkL`: over the lease-read contract, with auth off (Go's `LeaseLeases`
  errs, or lists nothing, only through `checkLeaseLeases`, `nil` with auth off: amendment (F3)), the
  listing is of an index no older than the caller's grants (`grants_lb`), so it has each of them
  (`grants_listed`: the lessor monotone);
* `etcd_leaseGrantMethodsOk`: `LeaseTimeToLive`, `LeaseLeases` and `LeaseGrant` as grpc runs them,
  at the KV's run slot with the level-0 token (as `etcd_leaseReadMethodsOk`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.PerTypeLease
public import Proof.go_etcd_io.etcd.client.v3.LeaseReadServed
public import Proof.go_etcd_io.etcd.client.v3.InvLeaseGrant
public import Proof.go_etcd_io.etcd.client.v3.LeaseSpecs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvLeaseGrant

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section grants
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [lease_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- **A lower bound of the history no older than each of the grants `G`** (from one bound `j`). -/
theorem grants_lb (γl : GName) (G : List w64) : ∀ j : Nat,
    lease.lessorLb (GF := GF) γl j ∗ ([∗list] id ∈ G, ∃ i : Nat, lease.leaseGrantedAt γl i id) ⊢
      ∃ m : Nat, ⌜j ≤ m⌝ ∗ lease.lessorLb γl m ∗
        [∗list] id ∈ G, ∃ i : Nat, ⌜i ≤ m⌝ ∗ lease.leaseGrantedAt γl i id := by
  induction G with
  | nil =>
    intro j
    iintro ⟨#Hj, -⟩
    iexists j
    iframe Hj
    isplitl []
    · ipureintro; exact Nat.le_refl j
    iapply BigSepL.bigSepL_nil.2
    itrivial
  | cons id G ih =>
    intro j
    iintro ⟨#Hj, HG⟩
    icases BigSepL.bigSepL_cons.1 $$ HG with ⟨⟨%i, #Hi⟩, HG⟩
    ihave #Hij := lease.leaseGrantedAt_lb_max γl i j id $$ [Hi Hj]
    · iframe #
    ihave ⟨%m, %Hm, #Hm, HG'⟩ := ih (max i j) $$ [HG]
    · iframe Hij; iexact HG
    iexists m
    iframe Hm
    isplitl []
    · ipureintro; omega
    iapply BigSepL.bigSepL_cons.2
    iframe HG'
    iexists i
    iframe Hi
    ipureintro; omega

/-- **A listing at an index no older than the grants `G` has each of them** (the lessor monotone:
`leaseGrantedAt_listed`). -/
theorem grants_listed (γl : GName) (G : List w64) (m i : Nat) (ids : List w64) (hmi : m ≤ i) :
    lease.lessorRdInv (GF := GF) γl ∗
        ([∗list] id ∈ G, ∃ k : Nat, ⌜k ≤ m⌝ ∗ lease.leaseGrantedAt γl k id) ∗
        lease.leaseIdsAt γl i ids ⊢
      |={⊤}=> ⌜∀ id ∈ G, id ∈ ids⌝ := by
  induction G with
  | nil =>
    iintro -
    imodintro
    ipureintro
    intro id h
    cases h
  | cons id G ih =>
    iintro ⟨#Hinv, HG, #Hids⟩
    icases BigSepL.bigSepL_cons.1 $$ HG with ⟨⟨%k, %Hk, #Hk⟩, HG⟩
    imod (lease.leaseGrantedAt_listed γl k i id ids ⊤ (fun _ _ => CoPset.mem_full) (by omega))
      $$ [] with %h1
    · iframe #
    imod ih $$ [HG] with %h2
    · iframe #; iexact HG
    imodintro
    ipureintro
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact h2 x hx

end grants

section served
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **etcd's `LeaseGrant` handler meets etcd's `LeaseGrant` spec at a success fact `G`**
(`grpcHandlerOwnOk`; as `etcd_leaseGrantHandlerOk`, over the grant contract at `G`,
`v3rpc.lessorGrantOkGM` with auth off (auth-lease S4, the C5′ merge: until then the auth-off
`v3rpc.lessorGrantOkG`); the lease-expiry plan's X2, 2026-11-04: until then at the history only,
`etcd_leaseGrantHandlerOkL`): the reply's lease has `G`; (E3, 2026-11-04) for the requests of the
contract's filter `R`, which the caller shows (`etcdLeaseGrantSpecGR`). -/
theorem etcd_leaseGrantHandlerOkGR (lp s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (on : Bool)
    (hNx : E.Nx = srvApi.kvNx γr) (hau : ρ.kv.au = false) (S : IProp GF)
    (G : w64 × w64 → w64 → IProp GF) [∀ m id, Persistent (G m id)] (R : w64 × w64 → Prop)
    -- (#90 lease-timing, ttl-cap) OPEN, marked: the deployment grants any TTL (not threaded to the boot yet)
    (hcap : ρ.kv.lt.cap = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.leaseServerAt lp s A cid mid ∗ v3rpc.lessorGrantOkGM ρ.kv.au s E ρ S G R ⊢
      grpcHandlerOwnOk (lp @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty @!! go!"LeaseGrant") S
        (leaseRightPre ρ.kv (etcdLeaseGrantSpecGR (EM := v3rpc.etcdModelOfServer E γr on) G R)) := by
  rw [hau]
  iintro ⟨#Pv, #Hat, #HL⟩
  unfold grpcHandlerOwnOk
  iintro %m %Φ %ci %cd %r !> %Ψ ⟨HS, #Hctx, #Hrc, #Hr, Hid, HspecR⟩ HΨ
  iunfold leaseRightPre at HspecR
  icases HspecR with ⟨#HKR, HspecR⟩
  iunfold etcdLeaseGrantSpecGR, etcdLeaseGrantSpecGRW at HspecR
  icases HspecR with ⟨%HRm, Hspec⟩
  rw [show (pbLeaseGrantRequest (GF := GF)).recv r m = v3rpc.leaseGrantReqIs r m from rfl]
  rw [show (pbLeaseGrantRequest (GF := GF)).recvOwn r m = v3rpc.leaseGrantReqIdOwn r m.2 from rfl]
  iapply wp_fupd
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hn0
  -- (auth-lease S3c) the handler's spec at auth off, the off permit
  ihave #HtokF : iprop(□ (⌜false = true⌝ → auth.ctxToken (GoInterface.ok ci) none)) $$ []
  · iintro !> %h; cases h
  ihave #Hτ0 : realTimeLbKO (GF := GF) ρ.kv none $$ []
  · rw [realTimeLbKO_none]; itrivial
  iapply (v3rpc.LeaseServer.wp_LeaseGrant lp s A cid mid false E ρ S G R ci none cd r m
      (fun _ _ => iprop(□ True)) 0 none)
    $$ [HS Hid]
  · iframe; iframe #
    isplitr
    · ipureintro; exact HRm
    iapply leaseGrantPermitM_false_of_right _ _ _ _ (fun h => by rw [hcap] at h; cases h)
    iexact HKR
  inext
  iintro %resp %err ⟨HS, Hout, Hg, #HSe⟩
  iunfold v3rpc.leaseGrantOut at Hout
  icases Hout with (⟨%Hok, Hh, #Hf, #Hrpb⟩ | %Herr)
  · icases Hg with (%Hne | ⟨%id', #Hid', Hgr, -⟩)
    · exact absurd Hok.1 Hne
    iunfold v3rpc.leaseHdrOut at Hh
    icases Hh with ⟨%h, %rv, #Hhf, Hfd, -, #Hrev, #Hreach, #Hhpb⟩
    iunfold v3rpc.hdrFilled at Hfd
    icases Hfd with ⟨%Hhn, %t, %ld, Hcid, Hmid, Ht, Hl⟩
    ipersist Hcid
    ipersist Hmid
    ipersist Ht
    ipersist Hl
    iunfold v3rpc.leaseGrantFields at Hf
    icases Hf with ⟨%id, %ttl, %e, #Hid, %Hid0, #Httl, #He⟩
    icombine Hid Hid' gives %Hii
    subst Hii
    imodintro
    iapply HΨ
    iframe HS HSe
    iintro -
    iexists (LeaseGrantRespM.mk (HdrM.mk cid mid rv t ld) id ttl e)
    isplitl []
    · simp only [pbLeaseGrantResponse]
      iapply (leaseGrantRespSend_of_cells resp h cid mid rv t ld id ttl e Hok.2)
      iframe Hhf Hid Httl He Hrpb
      unfold EtcdPb.hdrRoC EtcdPb.hdrCells EtcdPb.hdrFields
      isplitr
      · ipureintro; exact Hhn
      iframe Hcid Hmid Hrev Ht Hl Hhpb
      ipureintro; exact ufWire_nil _
    · iunfold etcdLeaseGrantSpecGW at Hspec
      iapply Hspec
      · ipureintro; exact Hid0
      · iapply v3rpc.etcdReached_of_srvRevLb E γr on rv hNx $$ Hreach
      · iexact Hgr
  · imodintro
    iapply HΨ
    iframe HS HSe
    iintro %Hnil
    exact absurd Hnil Herr.2

/-- (#90 D3, 2026-12-11; ledger "2026-12-11 D3", (3e)) **etcd's `LeaseGrant` handler meets the promise form of
etcd's `LeaseGrant` spec at a success fact `G`** (`leasePromisePre`; as `etcd_leaseGrantHandlerOkGR`, in the
revocable lease mode): the caller's `realTimeLbKO ρ.kv oτ` is handed to the grant contract, and the reply's promise
(`v3rpc.leaseGrantPromiseT`, at the response's `TTL`) goes to the caller's continuation. -/
theorem etcd_leaseGrantHandlerOkPromise (lp s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (on : Bool)
    (hNx : E.Nx = srvApi.kvNx γr) (hau : ρ.kv.au = false) (hlm : ρ.kv.lm = .revocable) (S : IProp GF)
    (G : w64 × w64 → w64 → IProp GF) [∀ m id, Persistent (G m id)] (R : w64 × w64 → Prop)
    -- (#90 lease-timing, ttl-cap) OPEN, marked: the deployment grants any TTL (not threaded to the boot yet)
    (hcap : ρ.kv.lt.cap = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.leaseServerAt lp s A cid mid ∗ v3rpc.lessorGrantOkGM ρ.kv.au s E ρ S G R ⊢
      grpcHandlerOwnOk (Req := pbLeaseGrantRequest) (Rep := pbLeaseGrantResponse) (lp @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty @!! go!"LeaseGrant") S
        (leasePromisePre ρ.kv (etcdLeaseGrantSpecGR (EM := v3rpc.etcdModelOfServer E γr on) G R)) := by
  rw [hau]
  iintro ⟨#Pv, #Hat, #HL⟩
  unfold grpcHandlerOwnOk
  iintro %m %Φ %ci %cd %r !> %Ψ ⟨HS, #Hctx, #Hrc, #Hr, Hid, HspecR⟩ HΨ
  iunfold leasePromisePre at HspecR
  icases HspecR with ⟨#HKR, %oτ, #Hτ, HspecR⟩
  iunfold etcdLeaseGrantSpecGR, etcdLeaseGrantSpecGRW at HspecR
  icases HspecR with ⟨%HRm, Hspec⟩
  rw [show (pbLeaseGrantRequest (GF := GF)).recv r m = v3rpc.leaseGrantReqIs r m from rfl]
  rw [show (pbLeaseGrantRequest (GF := GF)).recvOwn r m = v3rpc.leaseGrantReqIdOwn r m.2 from rfl]
  iapply wp_fupd
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hn0
  -- (auth-lease S3c) the handler's spec at auth off, the off permit
  ihave #HtokF : iprop(□ (⌜false = true⌝ → auth.ctxToken (GoInterface.ok ci) none)) $$ []
  · iintro !> %h; cases h
  iapply (v3rpc.LeaseServer.wp_LeaseGrant lp s A cid mid false E ρ S G R ci none cd r m
      (fun _ _ => iprop(□ True)) 0 oτ)
    $$ [HS Hid]
  · iframe; iframe #
    isplitr
    · ipureintro; exact HRm
    iapply leaseGrantPermitM_false_of_right _ _ _ _ (fun h => by rw [hcap] at h; cases h)
    iexact HKR
  inext
  iintro %resp %err ⟨HS, Hout, Hg, #HSe⟩
  iunfold v3rpc.leaseGrantOut at Hout
  icases Hout with (⟨%Hok, Hh, #Hf, #Hrpb⟩ | %Herr)
  · icases Hg with (%Hne | ⟨%id', #Hid', Hgr, Hpr, -⟩)
    · exact absurd Hok.1 Hne
    iunfold v3rpc.leaseHdrOut at Hh
    icases Hh with ⟨%h, %rv, #Hhf, Hfd, -, #Hrev, #Hreach, #Hhpb⟩
    iunfold v3rpc.hdrFilled at Hfd
    icases Hfd with ⟨%Hhn, %t, %ld, Hcid, Hmid, Ht, Hl⟩
    ipersist Hcid
    ipersist Hmid
    ipersist Ht
    ipersist Hl
    iunfold v3rpc.leaseGrantFields at Hf
    icases Hf with ⟨%id, %ttl, %e, #Hid, %Hid0, #Httl, #He⟩
    icombine Hid Hid' gives %Hii
    subst Hii
    imodintro
    iapply HΨ
    iframe HS HSe
    iintro -
    iexists (LeaseGrantRespM.mk (HdrM.mk cid mid rv t ld) id ttl e)
    isplitl []
    · simp only [pbLeaseGrantResponse]
      iapply (leaseGrantRespSend_of_cells resp h cid mid rv t ld id ttl e Hok.2)
      iframe Hhf Hid Httl He Hrpb
      unfold EtcdPb.hdrRoC EtcdPb.hdrCells EtcdPb.hdrFields
      isplitr
      · ipureintro; exact Hhn
      iframe Hcid Hmid Hrev Ht Hl Hhpb
      ipureintro; exact ufWire_nil _
    · iunfold etcdLeaseGrantSpecGW at Hspec
      iunfold v3rpc.leaseGrantPromiseT at Hpr
      ihave ⟨%t', #Ht', Hgo, Hrt, Hv⟩ := Hpr $$ %hlm
      icombine Httl Ht' gives %Htt
      subst Htt
      ihave Hk := Hspec $$ %(LeaseGrantRespM.mk (HdrM.mk cid mid rv t ld) id ttl e) [] [] [Hgr]
      · ipureintro; exact Hid0
      · iapply v3rpc.etcdReached_of_srvRevLb E γr on rv hNx $$ Hreach
      · iexact Hgr
      iapply Hk $$ Hgo Hrt Hv
  · imodintro
    iapply HΨ
    iframe HS HSe
    iintro %Hnil
    exact absurd Hnil Herr.2

/-- **etcd's `LeaseGrant` handler meets etcd's `LeaseGrant` spec with auth on**
(`grpcHandlerOwnOkMd`; auth-lease S3c, Draft §7.5; as `etcd_leaseGrantHandlerOkGR`, over the
grant contract in the environment's auth mode at the live fact, `v3rpc.lessorGrantOkGM E.authOn …
(v3rpc.grantLiveG E)`, for the requests with `ID = 0`; mode-generic, used with auth on): the caller's permit is passed to the handler at the run's token (the
metadata's, `auth.ctxToken_of_ctxInMD`), and a reply carries the live fact and the caller's result. -/
theorem etcdLeaseGrantHandlerOkMd (lp s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (ρ : ReqNames) (hNx : E.Nx = srvApi.kvNx ρ.rd) (S : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.leaseServerAt lp s A cid mid ∗
        v3rpc.lessorGrantOkGM E.authOn s E ρ S (v3rpc.grantLiveG E) (fun m => m.2 = W64 0) ⊢
      grpcHandlerOwnOkMd (lp @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty @!! go!"LeaseGrant") S
        (etcdLeaseGrantSpecOn (srvTLSId s) E ρ (mvcc.api.mvccLeases E.γ)) := by
  iintro ⟨#Pv, #Hat, #HL⟩
  unfold grpcHandlerOwnOkMd grpcSpecAt etcdLeaseGrantSpecOn etcdLeaseGrantSpecOnW
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨HS, #Hctx, #Hrc, #Hr, Hid, %md, #Hmd, ⟨#HΨe, %Hm0, %n, #Hn, %Q, Hperm, Hk⟩⟩ HΨ
  ihave #HtokC0 := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokC : iprop(□ (⌜E.authOn = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md))) $$ []
  · iintro !> -; iexact HtokC0
  rw [show (pbLeaseGrantRequest (GF := GF)).recv r m = v3rpc.leaseGrantReqIs r m from rfl]
  rw [show (pbLeaseGrantRequest (GF := GF)).recvOwn r m = v3rpc.leaseGrantReqIdOwn r m.2 from rfl]
  iapply wp_fupd
  ihave #Hτ0 : realTimeLbKO (GF := GF) ρ.kv none $$ []
  · rw [realTimeLbKO_none]; itrivial
  iapply (v3rpc.LeaseServer.wp_LeaseGrant lp s A cid mid E.authOn E ρ S (v3rpc.grantLiveG E)
      (fun m => m.2 = W64 0) ci (auth.mdTokenOf md) cd r m Q n none) $$ [HS Hid Hperm]
  · iframe HS Hid; iframe #
    isplitr [Hperm]
    · ipureintro; exact Hm0
    iexact Hperm
  inext
  iintro %resp %err ⟨HS, Hout, Hg, #HSe⟩
  iunfold v3rpc.leaseGrantOut at Hout
  icases Hout with (⟨%Hok, Hh, #Hf, #Hrpb⟩ | %Herr)
  · icases Hg with (%Hne | ⟨%id', #Hid', Hgr, -, Hres, #Hck⟩)
    · exact absurd Hok.1 Hne
    iunfold v3rpc.leaseHdrOut at Hh
    icases Hh with ⟨%h, %rv, #Hhf, Hfd, -, #Hrev, #Hreach, #Hhpb⟩
    iunfold v3rpc.hdrFilled at Hfd
    icases Hfd with ⟨%Hhn, %t, %ld, Hcid, Hmid, Ht, Hl⟩
    ipersist Hcid
    ipersist Hmid
    ipersist Ht
    ipersist Hl
    iunfold v3rpc.leaseGrantFields at Hf
    icases Hf with ⟨%id, %ttl, %e, #Hid, %Hid0, #Httl, #He⟩
    icombine Hid Hid' gives %Hii
    subst Hii
    imodintro
    iapply HΨ
    iframe HS HSe
    isplitl
    · iintro -
      iexists (LeaseGrantRespM.mk (HdrM.mk cid mid rv t ld) id ttl e)
      isplitl []
      · simp only [pbLeaseGrantResponse]
        iapply (leaseGrantRespSend_of_cells resp h cid mid rv t ld id ttl e Hok.2)
        iframe Hhf Hid Httl He Hrpb
        unfold EtcdPb.hdrRoC EtcdPb.hdrCells EtcdPb.hdrFields
        isplitr
        · ipureintro; exact Hhn
        iframe Hcid Hmid Hrev Ht Hl Hhpb
        ipureintro; exact ufWire_nil _
      · iunfold v3rpc.grantLiveG at Hgr
        ihave #Hre := v3rpc.etcdReached_of_srvRevLb E ρ.rd E.authOn rv hNx $$ Hreach
        iapply Hk $$ [] [] [Hgr] [Hres] []
        · ipureintro; exact Hid0
        · iexact Hre
        · iexact Hgr
        · iexact Hres
        · iexact Hck
    · iapply (handlerErrOut_allSrv _ err) $$ HΨe HSe
  · imodintro
    iapply HΨ
    iframe HS HSe
    isplitl
    · iintro %Hnil
      exact absurd Hnil Herr.2
    · iapply (handlerErrOut_allSrv _ err) $$ HΨe HSe

/-- **etcd's `LeaseRevoke` handler meets etcd's `LeaseRevoke` spec with auth on**
(`grpcHandlerOkMd`; auth-lease S3c, Draft §7.5; as `etcdLeaseGrantHandlerOkMd`, over the revocation
contract in the environment's auth mode, `v3rpc.lessorRevokeOkM E.authOn`; mode-generic). -/
theorem etcdLeaseRevokeHandlerOkMd (lp s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (ρ : ReqNames) (hNx : E.Nx = srvApi.kvNx ρ.rd) (S : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.leaseServerAt lp s A cid mid ∗ v3rpc.lessorRevokeOkM E.authOn s E ρ S ⊢
      grpcHandlerOkMd (lp @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty @!! go!"LeaseRevoke") S
        (etcdLeaseRevokeSpecOn (srvTLSId s) E ρ) := by
  iintro ⟨#Pv, #Hat, #HL⟩
  unfold grpcHandlerOkMd grpcSpecAt etcdLeaseRevokeSpecOn etcdLeaseRevokeSpecOnW
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨HS, #Hctx, #Hrc, #Hr, %md, #Hmd, ⟨#HΨe, %n, #Hn, %Q, Hperm, Hk⟩⟩ HΨ
  ihave #HtokC0 := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokC : iprop(□ (⌜E.authOn = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md))) $$ []
  · iintro !> -; iexact HtokC0
  rw [show (pbLeaseRevokeRequest (GF := GF)).recv r m = v3rpc.leaseRevokeReqIs r m from rfl]
  iapply wp_fupd
  iapply (v3rpc.LeaseServer.wp_LeaseRevoke lp s A cid mid E.authOn E ρ S ci (auth.mdTokenOf md) cd r m Q n) $$ [HS Hperm]
  · iframe HS; iframe #
    iexact Hperm
  inext
  iintro %resp %err ⟨HS, Hout, Hg, #HSe⟩
  iunfold v3rpc.leaseRevokeOut at Hout
  icases Hout with (⟨%Hok, Hh, #Hrpb⟩ | %Herr)
  · icases Hg with (%Hne | ⟨Hres, #Hck⟩)
    · exact absurd Hok.1 Hne
    iunfold v3rpc.leaseHdrOut at Hh
    icases Hh with ⟨%h, %rv, #Hhf, Hfd, -, #Hrev, #Hreach, #Hhpb⟩
    iunfold v3rpc.hdrFilled at Hfd
    icases Hfd with ⟨%Hhn, %t, %ld, Hcid, Hmid, Ht, Hl⟩
    ipersist Hcid
    ipersist Hmid
    ipersist Ht
    ipersist Hl
    imodintro
    iapply HΨ
    iframe HS HSe
    isplitl
    · iintro -
      iexists (LeaseRevokeRespM.mk (HdrM.mk cid mid rv t ld))
      isplitl []
      · simp only [pbLeaseRevokeResponse]
        iapply (leaseRevokeRespSend_of_cells resp h cid mid rv t ld Hok.2)
        iframe Hhf Hrpb
        unfold EtcdPb.hdrRoC EtcdPb.hdrCells EtcdPb.hdrFields
        isplitr
        · ipureintro; exact Hhn
        iframe Hcid Hmid Hrev Ht Hl Hhpb
        ipureintro; exact ufWire_nil _
      · ihave #Hre := v3rpc.etcdReached_of_srvRevLb E ρ.rd E.authOn rv hNx $$ Hreach
        iapply Hk $$ [] [Hres] []
        · iexact Hre
        · iexact Hres
        · iexact Hck
    · iapply (handlerErrOut_allSrv _ err) $$ HΨe HSe
  · imodintro
    iapply HΨ
    iframe HS HSe
    isplitl
    · iintro %Hnil
      exact absurd Hnil Herr.2
    · iapply (handlerErrOut_allSrv _ err) $$ HΨe HSe

/-- **etcd's `LeaseGrant` handler meets etcd's `LeaseGrant` spec at a success fact `G`**
(`etcd_leaseGrantHandlerOkGR` at the filter that covers every request). -/
theorem etcd_leaseGrantHandlerOkG (lp s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (on : Bool)
    (hNx : E.Nx = srvApi.kvNx γr) (hau : ρ.kv.au = false) (S : IProp GF)
    (G : w64 × w64 → w64 → IProp GF) [∀ m id, Persistent (G m id)] :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.leaseServerAt lp s A cid mid ∗ v3rpc.lessorGrantOkGM ρ.kv.au s E ρ S G ⊢
      grpcHandlerOwnOk (lp @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty @!! go!"LeaseGrant") S
        (leaseRightPre ρ.kv (etcdLeaseGrantSpecG (EM := v3rpc.etcdModelOfServer E γr on) G)) := by
  iintro #H
  ihave #Hh := etcd_leaseGrantHandlerOkGR lp s A cid mid E ρ γr on hNx hau S G (fun _ => True) $$ H
  unfold grpcHandlerOwnOk
  iintro %m %Φ %ci %cd %r !> %Ψ ⟨HS, #Hctx, #Hrc, #Hr, Hid, Hspec⟩ HΨ
  iapply Hh $$ %m %Φ %ci %cd %r [HS Hid Hspec] HΨ
  iframe; iframe #
  iunfold leaseRightPre at Hspec
  icases Hspec with ⟨#HKR, Hspec⟩
  unfold leaseRightPre etcdLeaseGrantSpecGR etcdLeaseGrantSpecGRW
  iunfold etcdLeaseGrantSpecG at Hspec
  iframe
  iexact HKR

/-- **etcd's `LeaseGrant` handler meets etcd's `LeaseGrant` spec at the lessor's history**
(`etcd_leaseGrantHandlerOkG` at the grant at the history, `v3rpc.lessorGrantOkLM`): the reply's
lease was granted at an index of `(mvcc.api.mvccLeases E.γ)`'s history. -/
theorem etcd_leaseGrantHandlerOkL (lp s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (on : Bool) (hNx : E.Nx = srvApi.kvNx γr)
    (hau : ρ.kv.au = false) (S : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.leaseServerAt lp s A cid mid ∗ v3rpc.lessorGrantOkLM ρ.kv.au s E ρ S ⊢
      grpcHandlerOwnOk (lp @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty @!! go!"LeaseGrant") S
        (leaseRightPre ρ.kv
          (etcdLeaseGrantSpec (EM := v3rpc.etcdModelOfServer E γr on) (mvcc.api.mvccLeases E.γ))) := by
  exact etcd_leaseGrantHandlerOkG lp s A cid mid E ρ γr on hNx hau S _

/-- **etcd's `LeaseLeases` handler meets etcd's `LeaseLeases` spec at the lessor `γl`'s history**
(as `etcd_leaseLeasesHandlerOk`), with auth off and the lessor's reader invariant: the call is made
at a lower bound no older than the caller's grants (`grants_lb`), and the listing, of an index no
older than it, has each of them (`grants_listed`); with auth off the server neither errs nor answers
the empty listing (amendment (F3)). -/
theorem etcd_leaseLeasesHandlerOkL (lp s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (au : Bool) (γl : GName) (S : IProp GF) (n : Nat) (hau : au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.leaseServerAt lp s A cid mid ∗ v3rpc.raftLeaseRead au s E γl S A.revR ∗
        auth.authPubLbM E.authMode n ∗ lease.lessorLb γl 0 ∗ lease.lessorRdInv γl ⊢
      grpcHandlerOk (lp @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty @!! go!"LeaseLeases")
        iprop(S ∗ A.revR) (etcdLeaseLeasesSpec γl) := by
  iintro ⟨#Pv, #Hat, #HL, #Hn, #H0, #Hinv⟩
  unfold grpcHandlerOk
  iintro %req %Φ %ci %cd %r !> %Ψ ⟨⟨HS, Hrev⟩, #Hctx, #Hrc, -, Hspec⟩ HΨ
  iunfold etcdLeaseLeasesSpec, etcdLeaseLeasesSpecW at Hspec
  icases Hspec with ⟨%G, HG, Hk⟩
  ihave ⟨%m, -, #Hm, HG⟩ := grants_lb γl G 0 $$ [HG]
  · iframe H0; iexact HG
  iapply wp_fupd
  ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrc
  ihave ⟨%tok, #HtokC0⟩ := auth.ctxToken_of_libCtxOk ci $$ Hlibc
  ihave #HtokC : iprop(□ (⌜au = true⌝ → auth.ctxToken (GoInterface.ok ci) tok)) $$ []
  · iintro !> -; iexact HtokC0
  iapply (v3rpc.LeaseServer.wp_LeaseLeases lp s A cid mid E γl S ci cd tok au r n m) $$ [HS Hrev]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, Hrev, Hout, #HSe⟩
  iunfold v3rpc.leaseLeasesOut at Hout
  icases Hout with (⟨%Hok, %w, Hw, Hres⟩ | %Herr)
  · ihave %Hnn := typedPointsto_not_null $$ Hw
    icases Hres with ⟨%i, %ids, %Hmi, #Hids, Hh, Hl, -, %Huf⟩
    ihave %Hnd := lease.leaseIdsAt_nodup γl i ids $$ Hids
    imod grants_listed γl G m i ids Hmi $$ [HG] with %HGl
    · iframe #; iexact HG
    icombine Hw Hh Hl as Hpre
    imod (leaseLeasesOut_send resp w _ cid mid ids Huf) $$ Hpre with ⟨%rv, %t, %ld, #Hs⟩
    imodintro
    iapply HΨ
    iframe HS Hrev HSe
    iintro -
    iexists (LeaseLeasesRespM.mk (HdrM.mk cid mid rv t ld) ids)
    isplitl []
    · simp only [pbLeaseLeasesResponse]
      iexact Hs
    · iapply Hk
      ipureintro; exact ⟨Hnd, HGl⟩
  · imodintro
    iapply HΨ
    iframe HS Hrev HSe
    iintro %Hnil
    exact absurd Hnil Herr.2.1

/-- **etcd's lease reads and grant at the lessor's history** as registered: `LeaseTimeToLive`,
`LeaseLeases` and `LeaseGrant`, the generated handlers of `Lease_ServiceDesc` with the
`*quotaLeaseServer` `q`, with etcd's specs at `(mvcc.api.mvccLeases E.γ)` (the listing's and the grant's). -/
def etcdLeaseGrantMethods (q : Loc) (E : apply.AEnv GF) (γr : ReadNames) : List (GrpcMethod GF) :=
  [⟨go!"/etcdserverpb.Lease/LeaseTimeToLive", pbLeaseTimeToLiveRequestT, pbLeaseTimeToLiveResponseT,
     GrpcSpec.md etcdLeaseTTLSpec, (functions etcdserverpb._Lease_LeaseTimeToLive_Handler []),
     interface.mkOk (go.GoType.PointerType
       go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q, pbLeaseTimeToLiveRequestT_reg, pbLeaseTimeToLiveResponseT_reg⟩,
   ⟨go!"/etcdserverpb.Lease/LeaseLeases", pbLeaseLeasesRequestT, pbLeaseLeasesResponseT,
     GrpcSpec.md (etcdLeaseLeasesSpec (mvcc.api.mvccLeases E.γ)),
     (functions etcdserverpb._Lease_LeaseLeases_Handler []),
     interface.mkOk (go.GoType.PointerType
       go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q, pbLeaseLeasesRequestT_reg, pbLeaseLeasesResponseT_reg⟩,
   ⟨go!"/etcdserverpb.Lease/LeaseGrant", pbLeaseGrantRequestT, pbLeaseGrantResponseT,
     GrpcSpec.md (leaseRightPre γr.kv
       (etcdLeaseGrantSpec (EM := v3rpc.etcdModelOfServer E γr false) (mvcc.api.mvccLeases E.γ))),
     (functions etcdserverpb._Lease_LeaseGrant_Handler []),
     interface.mkOk (go.GoType.PointerType
       go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q, pbLeaseGrantRequestT_reg, pbLeaseGrantResponseT_reg⟩]

/-- **The lease reads and the grant as grpc runs them, at the KV's run slot with the level-0 token**
(as `etcd_leaseReadMethodsOk`): the reads at the lease-read contract's slot, the grant at the
grant contract's `etcdRunSlot s E γr ∗ levelTok 0` (the `lgMu` reader the interceptors lend, the
quota check's `bemu` reader added by the `*quotaLeaseServer`), each rearranged into `etcdGrpcSlot s E γr ∗ levelTok 0`. -/
theorem etcd_leaseGrantMethodsOk (lp q s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (il im iu : GoFunc)
    (hA : A.revR = mvcc.api.mvccReaders E.γ 1) (hau : ρ.kv.au = false)
    (hNx : E.Nx = srvApi.kvNx γr) (hk : ρ.kv = γr.kv) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.leaseServerAt lp s A cid mid ∗
        v3rpc.raftLeaseRead ρ.kv.au s E (mvcc.api.mvccLeases E.γ) iprop(E.RD ∗ levelTok 0) (mvcc.api.mvccReaders E.γ 1) ∗
        v3rpc.lessorGrantOkLM ρ.kv.au s E ρ iprop(etcdRunSlot s E γr ∗ levelTok 0) ∗
        auth.authPubLbM E.authMode 0 ∗ lease.lessorLb (mvcc.api.mvccLeases E.γ) 0 ∗
        lease.lessorRdInv (mvcc.api.mvccLeases E.γ) ∗
        v3rpc.quotaLeaseServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩ s ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ⊢
      [∗list] m ∈ etcdLeaseGrantMethods q E γr,
        grpcMethodOkMd #m.handler m.srv [il, im, iu] (etcdGrpcSlot s E γr) m.spec := by
  iintro ⟨#Pv, #Ps, #Hat, #HL0, #HG, #Hn, #Hm, #Hinv, #Hq, #Hil, #Him, #Hiu⟩
  ihave #HL : v3rpc.raftLeaseRead ρ.kv.au s E (mvcc.api.mvccLeases E.γ) iprop(E.RD ∗ levelTok 0) A.revR $$ []
  · rw [hA]; iexact HL0
  -- the reads' handler slot: the KV slot, the quota check's `bemu` reader and the level-0 token,
  -- with the interceptors' lent resources
  have h1 : iprop((etcdKVSlot s E γr ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) ⊢
      iprop(((E.RD ∗ levelTok 0) ∗ A.revR) ∗
        (srvLeadTimeReader s ∗ srvReadReader s γr ∗ srvBemuReader s ∗
          srvLgReader s)) := by
    rw [hA]; unfold etcdKVSlot
    iintro ⟨⟨⟨Hlt, Hst, Hrr, Hrd⟩, Hbe⟩, HRs⟩
    icases (etcdIcRs_eq s).1 $$ HRs with ⟨Hlg, Ht⟩
    iframe
  have h2 : iprop(((E.RD ∗ levelTok 0) ∗ A.revR) ∗
        (srvLeadTimeReader s ∗ srvReadReader s γr ∗ srvBemuReader s ∗
          srvLgReader s)) ⊢ iprop((etcdKVSlot s E γr ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) := by
    rw [hA]; unfold etcdKVSlot
    iintro ⟨⟨⟨Hrd, Ht⟩, Hst⟩, Hlt, Hrr, Hbe, Hlg⟩
    iframe
    iapply (etcdIcRs_eq s).2
    iframe
  have h3 : (etcdGrpcSlot s E γr) ⊢ iprop(iprop((etcdKVSlot s E γr ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) ∗ True) := by
    unfold etcdGrpcSlot
    iintro ⟨Hrs, HRs⟩
    iframe
  have h4 : iprop(iprop((etcdKVSlot s E γr ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) ∗ True) ⊢ (etcdGrpcSlot s E γr) := by
    unfold etcdGrpcSlot
    iintro ⟨⟨Hrs, HRs⟩, -⟩
    iframe
  -- the grant's: the KV slot and the level-0 token, the `bemu` reader, the lent resources (the
  -- grant contract's `etcdRunSlot` is the KV slot and the lent `lgMu` reader)
  have h5 : (etcdGrpcSlot s E γr) ⊢ iprop(iprop((etcdKVSlot s E γr ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) ∗ True) := by
    unfold etcdGrpcSlot
    iintro ⟨Hrs, HRs⟩
    iframe
  have h6 : iprop(iprop((etcdKVSlot s E γr ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) ∗ True) ⊢ (etcdGrpcSlot s E γr) := by
    unfold etcdGrpcSlot
    iintro ⟨⟨Hrs, HRs⟩, -⟩
    iframe
  have hg1 : iprop((etcdKVSlot s E γr ∗ levelTok 0) ∗ srvLgReader s) ⊢
      iprop((etcdRunSlot s E γr ∗ levelTok 0) ∗ True) := by
    iintro ⟨⟨HK, Ht⟩, Hlg⟩
    isplitl [HK Hlg Ht]
    · iframe Ht
      iapply (etcdRunSlot_split s E γr).2; iframe
    itrivial
  have hg2 : iprop((etcdRunSlot s E γr ∗ levelTok 0) ∗ True) ⊢
      iprop((etcdKVSlot s E γr ∗ levelTok 0) ∗ srvLgReader s) := by
    iintro ⟨⟨H, Ht⟩, -⟩
    ihave ⟨HK, Hlg⟩ := (etcdRunSlot_split s E γr).1 $$ H
    iframe
  ihave #Ht := etcd_leaseTTLHandlerOk lp s A cid mid E ρ.kv.au (mvcc.api.mvccLeases E.γ) iprop(E.RD ∗ levelTok 0) 0 0 $$ []
  · iframe #
  ihave #Hl := etcd_leaseLeasesHandlerOkL lp s A cid mid E ρ.kv.au (mvcc.api.mvccLeases E.γ) iprop(E.RD ∗ levelTok 0) 0
    hau $$ []
  · iframe #
  have hg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.leaseServerAt lp s A cid mid ∗
        v3rpc.lessorGrantOkLM ρ.kv.au s E ρ iprop(etcdRunSlot s E γr ∗ levelTok 0) ⊢
      grpcHandlerOwnOk (lp @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty @!! go!"LeaseGrant")
        iprop(etcdRunSlot s E γr ∗ levelTok 0)
        (leaseRightPre γr.kv
          (etcdLeaseGrantSpec (EM := v3rpc.etcdModelOfServer E γr false) (mvcc.api.mvccLeases E.γ))) := by
    rw [← hk]
    exact etcd_leaseGrantHandlerOkL lp s A cid mid E ρ γr false hNx hau iprop(etcdRunSlot s E γr ∗ levelTok 0)
  ihave #Hg := hg $$ []
  · iframe #
  ihave #Hg1 := grpcHandlerOwnOk_slot _ iprop(etcdRunSlot s E γr ∗ levelTok 0)
    iprop((etcdKVSlot s E γr ∗ levelTok 0) ∗ srvLgReader s) iprop(True) _ hg1 hg2 $$ Hg
  ihave #Ht' := grpcHandlerOk_slot _ _ _ _ etcdLeaseTTLSpec h1 h2 $$ Ht
  ihave #Hl' := grpcHandlerOk_slot _ _ _ _ (etcdLeaseLeasesSpec (mvcc.api.mvccLeases E.γ)) h1 h2 $$ Hl
  ihave #Hqt := v3rpc.quotaLease_ttlHandlerOk etcdLeaseTTLSpec q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩
    iprop((etcdKVSlot s E γr ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) $$ [Hq Ht']
  · iframe #
  ihave #Hql := v3rpc.quotaLease_leasesHandlerOk (etcdLeaseLeasesSpec (mvcc.api.mvccLeases E.γ)) q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩
    iprop((etcdKVSlot s E γr ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) $$ [Hq Hl']
  · iframe #
  ihave #Hqg := v3rpc.quotaLease_grantHandlerOk_of v3rpc.quotaLeaseServer.wp_LeaseGrant
    (leaseRightPre γr.kv
      (etcdLeaseGrantSpec (EM := v3rpc.etcdModelOfServer E γr false) (mvcc.api.mvccLeases E.γ))) q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩
    iprop(etcdKVSlot s E γr ∗ levelTok 0) $$ [Hg1]
  · iframe #
  ihave #Hqg' := etcd_quotaHandlerOwn_lent0 _ (etcdKVSlot s E γr) s _ $$ Hqg
  ihave #Hics : srvInterceptorsOk (GF := GF) v3rpc.learnerReqOk [il, im, iu] (etcdIcRs s) $$ []
  · unfold etcdIcRs srvInterceptorsOk srvInterceptorsOk srvInterceptorsOk srvInterceptorsOk
    iframe #
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hmt := etcd_leaseTTLMethodOk q _ iprop(etcdKVSlot s E γr ∗ srvBemuReader s)
    _ (etcdIcRs s) $$ [Hqt Ppb Hics]
  · iframe #
  ihave #Hml := etcd_leaseLeasesMethodOk q _ iprop(etcdKVSlot s E γr ∗ srvBemuReader s)
    _ (etcdIcRs s) $$ [Hql Ppb Hics]
  · iframe #
  ihave #Hmg := etcd_leaseGrantMethodOk q _ iprop(etcdKVSlot s E γr ∗ srvBemuReader s)
    _ (etcdIcRs s) $$ [Hqg' Ppb Hics]
  · iframe #
  ihave #Hmt' := (grpcMethodOk_md _ _ _ _ _).1 $$ Hmt
  ihave #Hml' := (grpcMethodOk_md _ _ _ _ _).1 $$ Hml
  ihave #Hmg' := (grpcMethodOk_md _ _ _ _ _).1 $$ Hmg
  ihave #Hmt'' := grpcMethodOkMd_slot _ _ _ _ (etcdGrpcSlot s E γr) _ _ h3 h4 $$ Hmt'
  ihave #Hml'' := grpcMethodOkMd_slot _ _ _ _ (etcdGrpcSlot s E γr) _ _ h3 h4 $$ Hml'
  ihave #Hmg'' := grpcMethodOkMd_slot _ _ _ _ (etcdGrpcSlot s E γr) _ _ h5 h6 $$ Hmg'
  unfold etcdLeaseGrantMethods
  iapply bigSepL_cons_intro'
  isplitl []
  · change Iris.ProofMode.Entails' _ (grpcMethodOkMd (Req := pbLeaseTimeToLiveRequest)
          (Rep := pbLeaseTimeToLiveResponse) (@! etcdserverpb._Lease_LeaseTimeToLive_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q) [il, im, iu]
          (etcdGrpcSlot s E γr) (GrpcSpec.md etcdLeaseTTLSpec))
    iexact Hmt''
  iapply bigSepL_cons_intro'
  isplitl []
  · change Iris.ProofMode.Entails' _ (grpcMethodOkMd (Req := pbLeaseLeasesRequest)
          (Rep := pbLeaseLeasesResponse) (@! etcdserverpb._Lease_LeaseLeases_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q) [il, im, iu]
          (etcdGrpcSlot s E γr) (GrpcSpec.md (etcdLeaseLeasesSpec (mvcc.api.mvccLeases E.γ))))
    iexact Hml''
  iapply bigSepL_cons_intro'
  isplitl []
  · change Iris.ProofMode.Entails' _ (grpcMethodOkMd (Req := pbLeaseGrantRequest)
          (Rep := pbLeaseGrantResponse) (@! etcdserverpb._Lease_LeaseGrant_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q) [il, im, iu]
          (etcdGrpcSlot s E γr) (GrpcSpec.md (leaseRightPre γr.kv
            (etcdLeaseGrantSpec (EM := v3rpc.etcdModelOfServer E γr false) (mvcc.api.mvccLeases E.γ)))))
    iexact Hmg''
  iapply BigSepL.bigSepL_nil.2
  itrivial

/-- **etcd's `LeaseTimeToLive` handler meets the revocable mode's spec** (`etcdLeaseTTLSpecLive`;
the lease-expiry plan's E3, 2026-11-05), over the lease-read contract at the run resource `S` and the
revision reader `A.revR`, at the auth store's lower bound `n`: the call is made at the caller's lower
bound `m` of the lessor's history, and `LeaseServer.LeaseTimeToLive`'s answer (`leaseTTLOut`) carries
the server's facts under the lease-TTL row: its own TTL `-1` reply the not-found one. -/
theorem etcd_leaseTTLHandlerOkLive (lp s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (au : Bool) (γl : GName) (S : IProp GF) (n : Nat) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.leaseServerAt lp s A cid mid ∗ v3rpc.raftLeaseRead au s E γl S A.revR ∗
        auth.authPubLbM E.authMode n ⊢
      grpcHandlerOk (lp @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty @!! go!"LeaseTimeToLive")
        iprop(S ∗ A.revR) (etcdLeaseTTLSpecLive γl (leaseTTLRow s γl)) := by
  iintro ⟨#Pv, #Hat, #HL, #Hn⟩
  unfold grpcHandlerOk
  iintro %req %Φ %ci %cd %r !> %Ψ ⟨⟨HS, Hrev⟩, #Hctx, #Hrc, #Hr, Hspec⟩ HΨ
  iunfold etcdLeaseTTLSpecLive, etcdLeaseTTLSpecLiveW at Hspec
  icases Hspec with ⟨%m, #Hm, Hk⟩
  rw [show (pbLeaseTimeToLiveRequest (GF := GF)).recv r req =
      iprop(∃ v : etcdserverpb.LeaseTimeToLiveRequest, r ↦□ v ∗ ⌜(v.ID', v.Keys') = req⌝) from rfl]
  icases Hr with ⟨%v, #Hv, %Hvm⟩
  iapply wp_fupd
  ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Hnetc := netCtxOk_of_runCtx ci $$ Hrc
  ihave #Hcausec := ctxCauseOk_of_runCtx ci $$ Hrc
  ihave ⟨%tok, #HtokC0⟩ := auth.ctxToken_of_libCtxOk ci $$ Hlibc
  ihave #HtokC : iprop(□ (⌜au = true⌝ → auth.ctxToken (GoInterface.ok ci) tok)) $$ []
  · iintro !> -; iexact HtokC0
  iapply (v3rpc.LeaseServer.wp_LeaseTimeToLive lp s A cid mid E γl S ci cd tok au r DFrac.discard v n m)
    $$ [HS Hrev]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, Hrev, -, Hout, #HSe⟩
  iunfold v3rpc.leaseTTLOut at Hout
  icases Hout with (⟨%Hok, %w, Hw, %Hid, Hh, Hu, ⟨%kbs, %kss, Hkbs, Hkss, -⟩, -, -, Harm⟩ | %Herr)
  · ihave #Hf : □ (leaseTTLRow s γl -∗
        (∃ i : Nat, ⌜m ≤ i⌝ ∗ lease.leaseTTLAt γl i v.ID' w.GrantedTTL') ∨
        lease.leaseAbsentFrom γl m v.ID') $$ [Harm]
    · icases Harm with (#Hf | ⟨-, #Hnf⟩)
      · iexact Hf
      · iintro !> #Hrow
        iright
        iapply Hnf $$ Hrow
    icombine Hw Hh Hu Hkbs Hkss as Hpre
    imod (leaseTTLOut_send resp w cid mid kbs kss) $$ Hpre with ⟨%rv, %t, %ld, #Hs⟩
    imodintro
    iapply HΨ
    iframe HS Hrev HSe
    iintro -
    iexists (LeaseTTLRespM.mk (HdrM.mk cid mid rv t ld) w.ID' w.TTL' w.GrantedTTL' kss)
    isplitl []
    · simp only [pbLeaseTimeToLiveResponse]
      iexact Hs
    · have hid' : (LeaseTTLRespM.mk (HdrM.mk cid mid rv t ld) w.ID' w.TTL' w.GrantedTTL' kss).id =
          req.1 := by
        simp only; rw [Hid, ← Hvm]
      iapply Hk $$ %(LeaseTTLRespM.mk (HdrM.mk cid mid rv t ld) w.ID' w.TTL' w.GrantedTTL' kss) %hid'
      simp only
      rw [Hid]
      iexact Hf
  · imodintro
    iapply HΨ
    iframe HS Hrev HSe
    iintro %Hnil
    exact absurd Hnil Herr.2

/-- **etcd's `LeaseLeases` handler meets the revocable mode's spec** (`etcdLeaseLeasesSpecLive`; the
lease-expiry plan's E3, 2026-11-05), with auth off: the call is made at the caller's lower bound `m`
of the lessor's history, and the listing is the lessor's ids at an index `≥ m` (`leaseLeasesOut`'s;
with auth off the server answers neither an error nor the empty listing, amendment (F3)). -/
theorem etcd_leaseLeasesHandlerOkLive (lp s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (au : Bool) (γl : GName) (S : IProp GF) (n : Nat) (hau : au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.leaseServerAt lp s A cid mid ∗ v3rpc.raftLeaseRead au s E γl S A.revR ∗
        auth.authPubLbM E.authMode n ⊢
      grpcHandlerOk (lp @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty @!! go!"LeaseLeases")
        iprop(S ∗ A.revR) (etcdLeaseLeasesSpecLive γl) := by
  iintro ⟨#Pv, #Hat, #HL, #Hn⟩
  unfold grpcHandlerOk
  iintro %req %Φ %ci %cd %r !> %Ψ ⟨⟨HS, Hrev⟩, #Hctx, #Hrc, -, Hspec⟩ HΨ
  iunfold etcdLeaseLeasesSpecLive, etcdLeaseLeasesSpecLiveW at Hspec
  icases Hspec with ⟨%m, #Hm, Hk⟩
  iapply wp_fupd
  ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrc
  ihave ⟨%tok, #HtokC0⟩ := auth.ctxToken_of_libCtxOk ci $$ Hlibc
  ihave #HtokC : iprop(□ (⌜au = true⌝ → auth.ctxToken (GoInterface.ok ci) tok)) $$ []
  · iintro !> -; iexact HtokC0
  iapply (v3rpc.LeaseServer.wp_LeaseLeases lp s A cid mid E γl S ci cd tok au r n m) $$ [HS Hrev]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, Hrev, Hout, #HSe⟩
  iunfold v3rpc.leaseLeasesOut at Hout
  icases Hout with (⟨%Hok, %w, Hw, Hres⟩ | %Herr)
  · ihave %Hnn := typedPointsto_not_null $$ Hw
    icases Hres with ⟨%i, %ids, %Hmi, #Hids, Hh, Hl, -, %Huf⟩
    icombine Hw Hh Hl as Hpre
    imod (leaseLeasesOut_send resp w _ cid mid ids Huf) $$ Hpre with ⟨%rv, %t, %ld, #Hs⟩
    imodintro
    iapply HΨ
    iframe HS Hrev HSe
    iintro -
    iexists (LeaseLeasesRespM.mk (HdrM.mk cid mid rv t ld) ids)
    isplitl []
    · simp only [pbLeaseLeasesResponse]
      iexact Hs
    · iapply Hk
      iexists i
      iframe Hids
      ipureintro; exact Hmi
  · imodintro
    iapply HΨ
    iframe HS Hrev HSe
    iintro %Hnil
    exact absurd Hnil Herr.2.1

/-- **etcd's lease reads and grant in the revocable lease mode** as registered (the lease-expiry
plan's X2, 2026-11-04; the reads at the revocable mode's specs since E3, 2026-11-05):
`LeaseTimeToLive` at the lessor `(mvcc.api.mvccLeases E.γ)` and the server `s` (`etcdLeaseTTLSpecLive`), `LeaseLeases`
at the lessor's history from the caller's lower bound (`etcdLeaseLeasesSpecLive`: no grant listed, since
a revocable lessor need not list a lease it granted) and `LeaseGrant` at the spec `GS` (#90 D3, 2026-12-11: the live
spec `etcdLeaseGrantSpecLive` with the lease right, `etcdLeaseGrantLiveMethods`, or in its promise form,
`etcdLeaseGrantPromiseMethods`), the generated handlers of `Lease_ServiceDesc` with the
`*quotaLeaseServer` `q`. -/
def etcdLeaseGrantLiveMethodsW (q s : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (GS : GrpcSpec (GF := GF) pbLeaseGrantRequest pbLeaseGrantResponse) :
    List (GrpcMethod GF) :=
  [⟨go!"/etcdserverpb.Lease/LeaseTimeToLive", pbLeaseTimeToLiveRequestT, pbLeaseTimeToLiveResponseT,
     GrpcSpec.md (etcdLeaseTTLSpecLive (mvcc.api.mvccLeases E.γ) (leaseTTLRow s (mvcc.api.mvccLeases E.γ))),
     (functions etcdserverpb._Lease_LeaseTimeToLive_Handler []),
     interface.mkOk (go.GoType.PointerType
       go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q, pbLeaseTimeToLiveRequestT_reg, pbLeaseTimeToLiveResponseT_reg⟩,
   ⟨go!"/etcdserverpb.Lease/LeaseLeases", pbLeaseLeasesRequestT, pbLeaseLeasesResponseT,
     GrpcSpec.md (etcdLeaseLeasesSpecLive (mvcc.api.mvccLeases E.γ)),
     (functions etcdserverpb._Lease_LeaseLeases_Handler []),
     interface.mkOk (go.GoType.PointerType
       go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q, pbLeaseLeasesRequestT_reg, pbLeaseLeasesResponseT_reg⟩,
   ⟨go!"/etcdserverpb.Lease/LeaseGrant", pbLeaseGrantRequestT, pbLeaseGrantResponseT,
     GrpcSpec.md GS,
     (functions etcdserverpb._Lease_LeaseGrant_Handler []),
     interface.mkOk (go.GoType.PointerType
       go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q, pbLeaseGrantRequestT_reg, pbLeaseGrantResponseT_reg⟩]

/-- **The lease reads and the live grant as grpc runs them, at the KV's run slot with the level-0
token** (as `etcd_leaseGrantMethodsOk`): the reads at the revocable mode's specs
(`etcd_leaseTTLHandlerOkLive`, `etcd_leaseLeasesHandlerOkLive`, auth off), the grant over the grant
contract at the mode-free fact (`v3rpc.grantLiveG`), through `hg`, at the spec `GS`. -/
theorem etcd_leaseGrantLiveMethodsOkW (lp q s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (il im iu : GoFunc)
    (hA : A.revR = mvcc.api.mvccReaders E.γ 1) (hau : ρ.kv.au = false)
    (hNx : E.Nx = srvApi.kvNx γr) (GS : GrpcSpec (GF := GF) pbLeaseGrantRequest pbLeaseGrantResponse)
    (hg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.leaseServerAt lp s A cid mid ∗
        v3rpc.lessorGrantOkGM ρ.kv.au s E ρ iprop(etcdRunSlot s E γr ∗ levelTok 0) (v3rpc.grantLiveG E)
          (fun m => m.2 = W64 0) ⊢
      grpcHandlerOwnOk (lp @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty @!! go!"LeaseGrant")
        iprop(etcdRunSlot s E γr ∗ levelTok 0) GS) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.leaseServerAt lp s A cid mid ∗
        v3rpc.raftLeaseRead ρ.kv.au s E (mvcc.api.mvccLeases E.γ) iprop(E.RD ∗ levelTok 0) (mvcc.api.mvccReaders E.γ 1) ∗
        v3rpc.lessorGrantOkGM ρ.kv.au s E ρ iprop(etcdRunSlot s E γr ∗ levelTok 0) (v3rpc.grantLiveG E)
          (fun m => m.2 = W64 0) ∗
        auth.authPubLbM E.authMode 0 ∗ lease.lessorLb (mvcc.api.mvccLeases E.γ) 0 ∗
        v3rpc.quotaLeaseServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩ s ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ⊢
      [∗list] m ∈ etcdLeaseGrantLiveMethodsW q s E γr GS,
        grpcMethodOkMd #m.handler m.srv [il, im, iu] (etcdGrpcSlot s E γr) m.spec := by
  iintro ⟨#Pv, #Ps, #Hat, #HL0, #HG, #Hn, #Hm, #Hq, #Hil, #Him, #Hiu⟩
  ihave #HL : v3rpc.raftLeaseRead ρ.kv.au s E (mvcc.api.mvccLeases E.γ) iprop(E.RD ∗ levelTok 0) A.revR $$ []
  · rw [hA]; iexact HL0
  -- the reads' handler slot: the KV slot, the quota check's `bemu` reader and the level-0 token,
  -- with the interceptors' lent resources
  have h1 : iprop((etcdKVSlot s E γr ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) ⊢
      iprop(((E.RD ∗ levelTok 0) ∗ A.revR) ∗
        (srvLeadTimeReader s ∗ srvReadReader s γr ∗ srvBemuReader s ∗
          srvLgReader s)) := by
    rw [hA]; unfold etcdKVSlot
    iintro ⟨⟨⟨Hlt, Hst, Hrr, Hrd⟩, Hbe⟩, HRs⟩
    icases (etcdIcRs_eq s).1 $$ HRs with ⟨Hlg, Ht⟩
    iframe
  have h2 : iprop(((E.RD ∗ levelTok 0) ∗ A.revR) ∗
        (srvLeadTimeReader s ∗ srvReadReader s γr ∗ srvBemuReader s ∗
          srvLgReader s)) ⊢ iprop((etcdKVSlot s E γr ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) := by
    rw [hA]; unfold etcdKVSlot
    iintro ⟨⟨⟨Hrd, Ht⟩, Hst⟩, Hlt, Hrr, Hbe, Hlg⟩
    iframe
    iapply (etcdIcRs_eq s).2
    iframe
  have h3 : (etcdGrpcSlot s E γr) ⊢ iprop(iprop((etcdKVSlot s E γr ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) ∗ True) := by
    unfold etcdGrpcSlot
    iintro ⟨Hrs, HRs⟩
    iframe
  have h4 : iprop(iprop((etcdKVSlot s E γr ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) ∗ True) ⊢ (etcdGrpcSlot s E γr) := by
    unfold etcdGrpcSlot
    iintro ⟨⟨Hrs, HRs⟩, -⟩
    iframe
  ihave #Ht := etcd_leaseTTLHandlerOkLive lp s A cid mid E ρ.kv.au (mvcc.api.mvccLeases E.γ) iprop(E.RD ∗ levelTok 0) 0
    $$ []
  · iframe #
  ihave #Hl := etcd_leaseLeasesHandlerOkLive lp s A cid mid E ρ.kv.au (mvcc.api.mvccLeases E.γ) iprop(E.RD ∗ levelTok 0) 0
    hau $$ []
  · iframe #
  ihave #Ht' := grpcHandlerOk_slot _ _ _ _ (etcdLeaseTTLSpecLive (mvcc.api.mvccLeases E.γ) (leaseTTLRow s (mvcc.api.mvccLeases E.γ))) h1 h2 $$ Ht
  ihave #Hl' := grpcHandlerOk_slot _ _ _ _ (etcdLeaseLeasesSpecLive (mvcc.api.mvccLeases E.γ)) h1 h2 $$ Hl
  ihave #Hqt := v3rpc.quotaLease_ttlHandlerOk (etcdLeaseTTLSpecLive (mvcc.api.mvccLeases E.γ) (leaseTTLRow s (mvcc.api.mvccLeases E.γ))) q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩
    iprop((etcdKVSlot s E γr ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) $$ [Hq Ht']
  · iframe #
  ihave #Hql := v3rpc.quotaLease_leasesHandlerOk (etcdLeaseLeasesSpecLive (mvcc.api.mvccLeases E.γ)) q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩
    iprop((etcdKVSlot s E γr ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) $$ [Hq Hl']
  · iframe #
  ihave #Hics0 : srvInterceptorsOk (GF := GF) v3rpc.learnerReqOk [il, im, iu] (etcdIcRs s) $$ []
  · unfold etcdIcRs srvInterceptorsOk srvInterceptorsOk srvInterceptorsOk srvInterceptorsOk
    iframe #
  ihave #Ppb0 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hmt0 := etcd_leaseTTLMethodOk q _ iprop(etcdKVSlot s E γr ∗ srvBemuReader s)
    _ (etcdIcRs s) $$ [Hqt Ppb0 Hics0]
  · iframe #
  ihave #Hml0 := etcd_leaseLeasesMethodOk q _ iprop(etcdKVSlot s E γr ∗ srvBemuReader s)
    _ (etcdIcRs s) $$ [Hql Ppb0 Hics0]
  · iframe #
  ihave #Hmt1 := (grpcMethodOk_md _ _ _ _ _).1 $$ Hmt0
  ihave #Hml1 := (grpcMethodOk_md _ _ _ _ _).1 $$ Hml0
  ihave #Hmt := grpcMethodOkMd_slot _ _ _ _ (etcdGrpcSlot s E γr) _ _ h3 h4 $$ Hmt1
  ihave #Hml := grpcMethodOkMd_slot _ _ _ _ (etcdGrpcSlot s E γr) _ _ h3 h4 $$ Hml1
  -- the grant's: the KV slot and the level-0 token, the `bemu` reader, the lent resources (the
  -- grant contract's `etcdRunSlot` is the KV slot and the lent `lgMu` reader)
  have h5 : (etcdGrpcSlot s E γr) ⊢ iprop(iprop((etcdKVSlot s E γr ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) ∗ True) := by
    unfold etcdGrpcSlot
    iintro ⟨Hrs, HRs⟩
    iframe
  have h6 : iprop(iprop((etcdKVSlot s E γr ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) ∗ True) ⊢ (etcdGrpcSlot s E γr) := by
    unfold etcdGrpcSlot
    iintro ⟨⟨Hrs, HRs⟩, -⟩
    iframe
  have hg1 : iprop((etcdKVSlot s E γr ∗ levelTok 0) ∗ srvLgReader s) ⊢
      iprop((etcdRunSlot s E γr ∗ levelTok 0) ∗ True) := by
    iintro ⟨⟨HK, Ht⟩, Hlg⟩
    isplitl [HK Hlg Ht]
    · iframe Ht
      iapply (etcdRunSlot_split s E γr).2; iframe
    itrivial
  have hg2 : iprop((etcdRunSlot s E γr ∗ levelTok 0) ∗ True) ⊢
      iprop((etcdKVSlot s E γr ∗ levelTok 0) ∗ srvLgReader s) := by
    iintro ⟨⟨H, Ht⟩, -⟩
    ihave ⟨HK, Hlg⟩ := (etcdRunSlot_split s E γr).1 $$ H
    iframe
  ihave #Hg := hg $$ []
  · iframe #
  ihave #Hg1 := grpcHandlerOwnOk_slot _ iprop(etcdRunSlot s E γr ∗ levelTok 0)
    iprop((etcdKVSlot s E γr ∗ levelTok 0) ∗ srvLgReader s) iprop(True) _ hg1 hg2 $$ Hg
  ihave #Hqg := v3rpc.quotaLease_grantHandlerOk_of v3rpc.quotaLeaseServer.wp_LeaseGrant
    GS q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩
    iprop(etcdKVSlot s E γr ∗ levelTok 0) $$ [Hg1]
  · iframe #
  ihave #Hqg' := etcd_quotaHandlerOwn_lent0 _ (etcdKVSlot s E γr) s _ $$ Hqg
  ihave #Hmg := etcd_leaseGrantMethodOk q _ iprop(etcdKVSlot s E γr ∗ srvBemuReader s)
    _ (etcdIcRs s) $$ [Hqg' Ppb0 Hics0]
  · iframe #
  ihave #Hmg' := (grpcMethodOk_md _ _ _ _ _).1 $$ Hmg
  ihave #Hmg'' := grpcMethodOkMd_slot _ _ _ _ (etcdGrpcSlot s E γr) _ _ h5 h6 $$ Hmg'
  unfold etcdLeaseGrantLiveMethodsW
  iapply bigSepL_cons_intro'
  isplitl []
  · change Iris.ProofMode.Entails' _ (grpcMethodOkMd (Req := pbLeaseTimeToLiveRequest)
          (Rep := pbLeaseTimeToLiveResponse) (@! etcdserverpb._Lease_LeaseTimeToLive_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q) [il, im, iu]
          (etcdGrpcSlot s E γr) (GrpcSpec.md (etcdLeaseTTLSpecLive (mvcc.api.mvccLeases E.γ) (leaseTTLRow s (mvcc.api.mvccLeases E.γ)))))
    iexact Hmt
  iapply bigSepL_cons_intro'
  isplitl []
  · change Iris.ProofMode.Entails' _ (grpcMethodOkMd (Req := pbLeaseLeasesRequest)
          (Rep := pbLeaseLeasesResponse) (@! etcdserverpb._Lease_LeaseLeases_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q) [il, im, iu]
          (etcdGrpcSlot s E γr) (GrpcSpec.md (etcdLeaseLeasesSpecLive (mvcc.api.mvccLeases E.γ))))
    iexact Hml
  iapply bigSepL_cons_intro'
  isplitl []
  · change Iris.ProofMode.Entails' _ (grpcMethodOkMd (Req := pbLeaseGrantRequest)
          (Rep := pbLeaseGrantResponse) (@! etcdserverpb._Lease_LeaseGrant_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q) [il, im, iu]
          (etcdGrpcSlot s E γr) (GrpcSpec.md GS))
    iexact Hmg''
  iapply BigSepL.bigSepL_nil.2
  itrivial

/-- **`etcdLeaseGrantLiveMethodsW` at the live grant spec with the caller's lease right** (`leaseRightPre`). -/
def etcdLeaseGrantLiveMethods (q s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    List (GrpcMethod GF) :=
  etcdLeaseGrantLiveMethodsW q s E γr (leaseRightPre γr.kv
    (etcdLeaseGrantSpecLive (EM := v3rpc.etcdModelOfServer E γr false) (mvcc.api.mvccLeases E.γ)))

/-- (#90 D3, 2026-12-11) **`etcdLeaseGrantLiveMethodsW` at the live grant spec in its promise form**
(`leasePromisePre`: the caller's real-time bound in, the grant's promise out). -/
def etcdLeaseGrantPromiseMethods (q s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    List (GrpcMethod GF) :=
  etcdLeaseGrantLiveMethodsW q s E γr (leasePromisePre γr.kv
    (etcdLeaseGrantSpecLive (EM := v3rpc.etcdModelOfServer E γr false) (mvcc.api.mvccLeases E.γ)))

/-- **The lease reads and the live grant (with the caller's lease right) as grpc runs them**
(`etcd_leaseGrantLiveMethodsOkW` at `etcd_leaseGrantHandlerOkGR`). -/
theorem etcd_leaseGrantLiveMethodsOk (lp q s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (il im iu : GoFunc)
    (hA : A.revR = mvcc.api.mvccReaders E.γ 1) (hau : ρ.kv.au = false)
    (hNx : E.Nx = srvApi.kvNx γr) (hk : ρ.kv = γr.kv) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.leaseServerAt lp s A cid mid ∗
        v3rpc.raftLeaseRead ρ.kv.au s E (mvcc.api.mvccLeases E.γ) iprop(E.RD ∗ levelTok 0) (mvcc.api.mvccReaders E.γ 1) ∗
        v3rpc.lessorGrantOkGM ρ.kv.au s E ρ iprop(etcdRunSlot s E γr ∗ levelTok 0) (v3rpc.grantLiveG E)
          (fun m => m.2 = W64 0) ∗
        auth.authPubLbM E.authMode 0 ∗ lease.lessorLb (mvcc.api.mvccLeases E.γ) 0 ∗
        v3rpc.quotaLeaseServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩ s ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ⊢
      [∗list] m ∈ etcdLeaseGrantLiveMethods q s E γr,
        grpcMethodOkMd #m.handler m.srv [il, im, iu] (etcdGrpcSlot s E γr) m.spec :=
  etcd_leaseGrantLiveMethodsOkW lp q s A cid mid E ρ γr il im iu hA hau hNx _
    (by
      rw [← hk]
      exact etcd_leaseGrantHandlerOkGR lp s A cid mid E ρ γr false hNx hau iprop(etcdRunSlot s E γr ∗ levelTok 0)
        (v3rpc.grantLiveG E) (fun m => m.2 = W64 0))

/-- (#90 D3, 2026-12-11) **The lease reads and the live grant in its promise form as grpc runs them**, in the
revocable lease mode (`etcd_leaseGrantLiveMethodsOkW` at `etcd_leaseGrantHandlerOkPromise`). -/
theorem etcd_leaseGrantPromiseMethodsOk (lp q s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (il im iu : GoFunc)
    (hA : A.revR = mvcc.api.mvccReaders E.γ 1) (hau : ρ.kv.au = false)
    (hNx : E.Nx = srvApi.kvNx γr) (hk : ρ.kv = γr.kv) (hlm : ρ.kv.lm = .revocable) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.leaseServerAt lp s A cid mid ∗
        v3rpc.raftLeaseRead ρ.kv.au s E (mvcc.api.mvccLeases E.γ) iprop(E.RD ∗ levelTok 0) (mvcc.api.mvccReaders E.γ 1) ∗
        v3rpc.lessorGrantOkGM ρ.kv.au s E ρ iprop(etcdRunSlot s E γr ∗ levelTok 0) (v3rpc.grantLiveG E)
          (fun m => m.2 = W64 0) ∗
        auth.authPubLbM E.authMode 0 ∗ lease.lessorLb (mvcc.api.mvccLeases E.γ) 0 ∗
        v3rpc.quotaLeaseServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩ s ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ⊢
      [∗list] m ∈ etcdLeaseGrantPromiseMethods q s E γr,
        grpcMethodOkMd #m.handler m.srv [il, im, iu] (etcdGrpcSlot s E γr) m.spec :=
  etcd_leaseGrantLiveMethodsOkW lp q s A cid mid E ρ γr il im iu hA hau hNx _
    (by
      rw [← hk]
      exact etcd_leaseGrantHandlerOkPromise lp s A cid mid E ρ γr false hNx hau hlm
        iprop(etcdRunSlot s E γr ∗ levelTok 0) (v3rpc.grantLiveG E) (fun m => m.2 = W64 0))

/-- (#90 D3 (2c), 2026-12-11) **etcd's `LeaseRevoke` with auth off, with the client's result**: the caller hands in its
update of the revocation of `id` (`kvAu1`, the off permit), and the reply's continuation receives the update's result
`Q` at the state of a prefix of the committed log (`v3rpc.leaseRevokeResT false`, from `EtcdServer.LeaseRevoke.spec`'s off
success). (#90 keepAliveOnce N (2a)) With the lease's revoke right handed to the server (`revokeGiveK`, the off
permit's). -/
def etcdLeaseRevokeSpecOffW (γk : KVNames) : w64 → (LeaseRevokeRespM → IProp GF) → IProp GF :=
  fun (id : w64) (Φ : LeaseRevokeRespM → IProp GF) =>
    iprop(∃ Q : KVState → IProp GF, revokeGiveK γk id ∗ kvAu1 γk (kvOpStep (.leaseRevoke id)) Q ∗
      ∀ m : LeaseRevokeRespM, (∃ L : List EntryModel, Q (kvModelSt γk L)) -∗ Φ m)

/-- `etcdLeaseRevokeSpecOffW` at the messages' models. -/
def etcdLeaseRevokeSpecOff (γk : KVNames) :
    GrpcSpec (GF := GF) pbLeaseRevokeRequest pbLeaseRevokeResponse :=
  etcdLeaseRevokeSpecOffW γk

/-- (#90 D3 (2c)) **etcd's `LeaseRevoke` handler meets `etcdLeaseRevokeSpecOff` with auth off** (as
`etcd_leaseRevokeHandlerOk`, keeping the contract's result `leaseRevokeResT false`). -/
theorem etcd_leaseRevokeHandlerOkOff (lp s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (ρ : ReqNames) (hNx : E.Nx = srvApi.kvNx ρ.rd) (hau : ρ.kv.au = false) (S : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.leaseServerAt lp s A cid mid ∗ v3rpc.lessorRevokeOkM ρ.kv.au s E ρ S ⊢
      grpcHandlerOk (lp @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty @!! go!"LeaseRevoke") S
        (etcdLeaseRevokeSpecOff ρ.kv) := by
  rw [hau]
  iintro ⟨#Pv, #Hat, #HLR⟩
  unfold grpcHandlerOk
  iintro %m %Φ %ci %cd %r !> %Ψ ⟨HS, #Hctx, #Hrc, #Hr, Hspec⟩ HΨ
  iunfold etcdLeaseRevokeSpecOff, etcdLeaseRevokeSpecOffW at Hspec
  icases Hspec with ⟨%Q, Hgv, HQ, Hk⟩
  rw [show (pbLeaseRevokeRequest (GF := GF)).recv r m = v3rpc.leaseRevokeReqIs r m from rfl]
  iapply wp_fupd
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hn0
  ihave #HtokF : iprop(□ (⌜false = true⌝ → auth.ctxToken (GoInterface.ok ci) none)) $$ []
  · iintro !> %h; cases h
  iapply (v3rpc.LeaseServer.wp_LeaseRevoke lp s A cid mid false E ρ S ci none cd r m
      Q 0) $$ [HS HQ Hgv]
  · iframe HS; iframe #
    simp only [leaseRevokePermitM]
    iframe Hgv
    iexact HQ
  inext
  iintro %resp %err ⟨HS, Hout, Hg, #HSe⟩
  iunfold v3rpc.leaseRevokeOut at Hout
  icases Hout with (⟨%Hok, Hh, #Hrpb⟩ | %Herr)
  · icases Hg with (%Hne | ⟨Hres, -⟩)
    · exact absurd Hok.1 Hne
    ihave HQr := (v3rpc.leaseRevokeResT_off false rfl (srvTLSId s) E ρ none m Q).mp $$ Hres
    iunfold v3rpc.leaseHdrOut at Hh
    icases Hh with ⟨%h, %rv, #Hhf, Hfd, -, #Hrev, #Hreach, #Hhpb⟩
    iunfold v3rpc.hdrFilled at Hfd
    icases Hfd with ⟨%Hhn, %t, %ld, Hcid, Hmid, Ht, Hl⟩
    ipersist Hcid
    ipersist Hmid
    ipersist Ht
    ipersist Hl
    imodintro
    iapply HΨ
    iframe HS HSe
    iintro -
    iexists (LeaseRevokeRespM.mk (HdrM.mk cid mid rv t ld))
    isplitl []
    · simp only [pbLeaseRevokeResponse]
      iapply (leaseRevokeRespSend_of_cells resp h cid mid rv t ld Hok.2)
      iframe Hhf Hrpb
      unfold EtcdPb.hdrRoC EtcdPb.hdrCells EtcdPb.hdrFields
      isplitr
      · ipureintro; exact Hhn
      iframe Hcid Hmid Hrev Ht Hl Hhpb
      ipureintro; exact ufWire_nil _
    · iapply Hk $$ HQr
  · imodintro
    iapply HΨ
    iframe HS HSe
    iintro %Hnil
    exact absurd Hnil Herr.2

/-- (#90 D3 (2c)) **etcd's auth-off `LeaseRevoke` as a method list** (the generated `_Lease_LeaseRevoke_Handler` on the
`*quotaLeaseServer` `q`, at `etcdLeaseRevokeSpecOff γk`). -/
def etcdLeaseRevokeMethodsOff (q : Loc) (γk : KVNames) : List (GrpcMethod GF) :=
  [⟨go!"/etcdserverpb.Lease/LeaseRevoke", pbLeaseRevokeRequestT, pbLeaseRevokeResponseT,
     GrpcSpec.md (etcdLeaseRevokeSpecOff γk),
     (functions etcdserverpb._Lease_LeaseRevoke_Handler []),
     interface.mkOk (go.GoType.PointerType
       go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q, pbLeaseRevokeRequestT_reg,
       pbLeaseRevokeResponseT_reg⟩]

/-- (#90 D3 (2c)) **The auth-off `LeaseRevoke` as grpc runs it, at the KV's run slot** (as `etcd_leaseMethodsOk`'s
revocation, at `etcd_leaseRevokeHandlerOkOff`). -/
theorem etcd_leaseRevokeMethodsOffOk (lp q s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (il im iu : GoFunc)
    (hNx : E.Nx = srvApi.kvNx ρ.rd) (hau : ρ.kv.au = false) (hk : ρ.kv = γr.kv) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.leaseServerAt lp s A cid mid ∗
        v3rpc.lessorRevokeOkM ρ.kv.au s E ρ (etcdKVSlot s E γr) ∗
        v3rpc.quotaLeaseServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩ s ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ⊢
      [∗list] m ∈ etcdLeaseRevokeMethodsOff q γr.kv,
        grpcMethodOkMd #m.handler m.srv [il, im, iu] (etcdGrpcSlot s E γr) m.spec := by
  rw [← hk]
  iintro ⟨#Pv, #Hat, #HR, #Hq, #Hil, #Him, #Hiu⟩
  ihave #Hr := etcd_leaseRevokeHandlerOkOff lp s A cid mid E ρ hNx hau (etcdKVSlot s E γr) $$ []
  · iframe #
  ihave #Hr' := grpcHandlerOk_frame _ _ (v3rpc.quotaRd s) (etcdLeaseRevokeSpecOff ρ.kv) $$ Hr
  ihave #Hqr := v3rpc.quotaLease_revokeHandlerOk (etcdLeaseRevokeSpecOff ρ.kv) q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩
    iprop(etcdKVSlot s E γr ∗ v3rpc.quotaRd s) $$ [Hq Hr']
  · iframe #
  ihave #Hqr' := etcd_quotaHandlerPlain_lent _ (etcdKVSlot s E γr) s _ $$ Hqr
  ihave #Hics : srvInterceptorsOk (GF := GF) v3rpc.learnerReqOk [il, im, iu] (etcdIcRs s) $$ []
  · unfold etcdIcRs srvInterceptorsOk srvInterceptorsOk srvInterceptorsOk srvInterceptorsOk
    iframe #
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hmr := etcd_leaseRevokeMethodOk q _ iprop(etcdKVSlot s E γr ∗ srvBemuReader s) _ (etcdIcRs s)
    $$ [Hqr' Ppb Hics]
  · iframe #
  ihave #Hmr' := (grpcMethodOk_md _ _ _ _ _).1 $$ Hmr
  rw [etcdGrpcSlot_eq]
  unfold etcdLeaseRevokeMethodsOff etcdLeaseSlot
  iapply bigSepL_cons_intro'
  isplitl []
  · change Iris.ProofMode.Entails' _ (grpcMethodOkMd (Req := pbLeaseRevokeRequest)
          (Rep := pbLeaseRevokeResponse) (@! etcdserverpb._Lease_LeaseRevoke_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q) [il, im, iu]
          iprop((etcdKVSlot s E γr ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R)
          (GrpcSpec.md (etcdLeaseRevokeSpecOff ρ.kv)))
    iexact Hmr'
  iapply BigSepL.bigSepL_nil.2
  itrivial

end served

end client
end EtcdGrove
end Perennial
