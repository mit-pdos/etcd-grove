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
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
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
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **etcd's `LeaseGrant` handler meets etcd's `LeaseGrant` spec at a success fact `G`**
(`grpcHandlerOwnOk`; as `etcd_leaseGrantHandlerOk`, over the grant contract at `G`,
`v3rpc.lessorGrantOkGM` with auth off (auth-lease S4, the C5′ merge: until then the auth-off
`v3rpc.lessorGrantOkG`); the lease-expiry plan's X2, 2026-11-04: until then at the history only,
`etcd_leaseGrantHandlerOkL`): the reply's lease has `G`; (E3, 2026-11-04) for the requests of the
contract's filter `R`, which the caller shows (`etcdLeaseGrantSpecGR`). -/
theorem etcd_leaseGrantHandlerOkGR (lp s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (on : Bool)
    (hNx : E.Nx = srvApi.kvNx γr on) (hoff : E.authOn = false) (S : IProp GF)
    (G : w64 × w64 → w64 → IProp GF) [∀ m id, Persistent (G m id)] (R : w64 × w64 → Prop) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.leaseServerAt lp s A cid mid ∗ v3rpc.lessorGrantOkGM E.authOn s E ρ S G R ⊢
      grpcHandlerOwnOkT (lp @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty @!! go!"LeaseGrant") S
        (etcdLeaseGrantSpecGR (EM := v3rpc.etcdModelOfServer E γr on) G R) (reqIdTok ρ) := by
  rw [hoff]
  iintro ⟨#Pv, #Hat, #HL⟩
  unfold grpcHandlerOwnOkT
  iintro %m %Φ %ci %cd %r !> %Ψ ⟨HS, #Hctx, #Hrc, HT, #Hr, Hid, HspecR⟩ HΨ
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
      (fun _ _ => iprop(True)) 0)
    $$ [HS Hid HT]
  · iframe; iframe #
    isplitr
    · ipureintro; exact HRm
    iapply leaseGrantPermitM_false
  inext
  iintro %resp %err ⟨HS, Hout, Hg, #HSe⟩
  iunfold v3rpc.leaseGrantOut at Hout
  icases Hout with (⟨%Hok, Hh, #Hf⟩ | %Herr)
  · icases Hg with (%Hne | ⟨%id', #Hid', Hgr, -⟩)
    · exact absurd Hok.1 Hne
    iunfold v3rpc.leaseHdrOut at Hh
    icases Hh with ⟨%h, %rv, #Hhf, Hfd, -, #Hrev, #Hreach⟩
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
    rotate_left
    · ipureintro; intro h; first | exact absurd Hok h | exact absurd Hok.1 h | exact Herr.1
    iintro -
    iexists (LeaseGrantRespM.mk (HdrM.mk cid mid rv t ld) id ttl e)
    isplitl []
    · simp only [pbLeaseGrantResponse]
      unfold leaseGrantRespMsg hdrFull
      isplitl []
      · ipureintro; exact Hok.2
      iexists h
      iframe #
      ipureintro; exact Hhn
    · iunfold etcdLeaseGrantSpecGW at Hspec
      iapply Hspec
      · ipureintro; exact Hid0
      · iapply v3rpc.etcdReached_of_srvRevLb E γr on rv hNx $$ Hreach
      · iexact Hgr
  · imodintro
    iapply HΨ
    iframe HS HSe
    isplitl
    · iintro %Hnil
      exact absurd Hnil Herr.2
    · ipureintro; intro h; first | exact absurd Hok h | exact absurd Hok.1 h | exact Herr.1

/-- **etcd's `LeaseGrant` handler meets etcd's `LeaseGrant` spec with auth on**
(`grpcHandlerOwnOkMd`; auth-lease S3c, Draft §7.5; as `etcd_leaseGrantHandlerOkGR`, over the
grant contract in the environment's auth mode at the live fact, `v3rpc.lessorGrantOkGM E.authOn …
(v3rpc.grantLiveG E)`, for the requests with `ID = 0`; mode-generic, used with auth on): the caller's permit is passed to the handler at the run's token (the
metadata's, `auth.ctxToken_of_ctxInMD`), and a reply carries the live fact and the caller's result. -/
theorem etcdLeaseGrantHandlerOkMd (lp s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (ρ : ReqNames) (hNx : E.Nx = srvApi.kvNx ρ.rd E.authOn) (S : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.leaseServerAt lp s A cid mid ∗
        v3rpc.lessorGrantOkGM E.authOn s E ρ S (v3rpc.grantLiveG E) (fun m => m.2 = W64 0) ⊢
      grpcHandlerOwnOkMdT (lp @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty @!! go!"LeaseGrant") S
        (etcdLeaseGrantSpecOn (srvTLSId s) E ρ (mvcc.api.mvccLeases E.γ)) (reqIdTok ρ) := by
  iintro ⟨#Pv, #Hat, #HL⟩
  unfold grpcHandlerOwnOkMdT grpcSpecAt etcdLeaseGrantSpecOn etcdLeaseGrantSpecOnW
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨HS, #Hctx, #Hrc, HT, #Hr, Hid, %md, #Hmd, ⟨#HΨe, %Hm0, %n, #Hn, %Q, Hperm, Hk⟩⟩ HΨ
  ihave #HtokC0 := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokC : iprop(□ (⌜E.authOn = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md))) $$ []
  · iintro !> -; iexact HtokC0
  rw [show (pbLeaseGrantRequest (GF := GF)).recv r m = v3rpc.leaseGrantReqIs r m from rfl]
  rw [show (pbLeaseGrantRequest (GF := GF)).recvOwn r m = v3rpc.leaseGrantReqIdOwn r m.2 from rfl]
  iapply wp_fupd
  iapply (v3rpc.LeaseServer.wp_LeaseGrant lp s A cid mid E.authOn E ρ S (v3rpc.grantLiveG E)
      (fun m => m.2 = W64 0) ci (auth.mdTokenOf md) cd r m Q n) $$ [HS Hid Hperm HT]
  · iframe HS Hid HT; iframe #
    isplitr [Hperm]
    · ipureintro; exact Hm0
    iexact Hperm
  inext
  iintro %resp %err ⟨HS, Hout, Hg, #HSe⟩
  iunfold v3rpc.leaseGrantOut at Hout
  icases Hout with (⟨%Hok, Hh, #Hf⟩ | %Herr)
  · icases Hg with (%Hne | ⟨%id', #Hid', Hgr, Hres, #Hck⟩)
    · exact absurd Hok.1 Hne
    iunfold v3rpc.leaseHdrOut at Hh
    icases Hh with ⟨%h, %rv, #Hhf, Hfd, -, #Hrev, #Hreach⟩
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
        unfold leaseGrantRespMsg hdrFull
        isplitl []
        · ipureintro; exact Hok.2
        iexists h
        iframe #
        ipureintro; exact Hhn
      · iunfold v3rpc.grantLiveG at Hgr
        ihave #Hre := v3rpc.etcdReached_of_srvRevLb E ρ.rd E.authOn rv hNx $$ Hreach
        iapply Hk $$ [] [] [Hgr] [Hres] []
        · ipureintro; exact Hid0
        · iexact Hre
        · iexact Hgr
        · iexact Hres
        · iexact Hck
    · isplitr
      · ipureintro; intro h; first | exact absurd Hok h | exact absurd Hok.1 h | exact Herr.1
      iapply (handlerErrOut_allSrv _ err) $$ HΨe HSe
  · imodintro
    iapply HΨ
    iframe HS HSe
    isplitl
    · iintro %Hnil
      exact absurd Hnil Herr.2
    · isplitr
      · ipureintro; intro h; first | exact absurd Hok h | exact absurd Hok.1 h | exact Herr.1
      iapply (handlerErrOut_allSrv _ err) $$ HΨe HSe

/-- **etcd's `LeaseRevoke` handler meets etcd's `LeaseRevoke` spec with auth on**
(`grpcHandlerOkMd`; auth-lease S3c, Draft §7.5; as `etcdLeaseGrantHandlerOkMd`, over the revocation
contract in the environment's auth mode, `v3rpc.lessorRevokeOkM E.authOn`; mode-generic). -/
theorem etcdLeaseRevokeHandlerOkMd (lp s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (ρ : ReqNames) (hNx : E.Nx = srvApi.kvNx ρ.rd E.authOn) (S : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.leaseServerAt lp s A cid mid ∗ v3rpc.lessorRevokeOkM E.authOn s E ρ S ⊢
      grpcHandlerOkMdT (lp @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty @!! go!"LeaseRevoke") S
        (etcdLeaseRevokeSpecOn (srvTLSId s) E ρ) (reqIdTok ρ) := by
  iintro ⟨#Pv, #Hat, #HL⟩
  unfold grpcHandlerOkMdT grpcSpecAt etcdLeaseRevokeSpecOn etcdLeaseRevokeSpecOnW
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨HS, #Hctx, #Hrc, HT, #Hr, %md, #Hmd, ⟨#HΨe, %n, #Hn, %Q, Hperm, Hk⟩⟩ HΨ
  ihave #HtokC0 := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokC : iprop(□ (⌜E.authOn = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md))) $$ []
  · iintro !> -; iexact HtokC0
  rw [show (pbLeaseRevokeRequest (GF := GF)).recv r m = v3rpc.leaseRevokeReqIs r m from rfl]
  iapply wp_fupd
  iapply (v3rpc.LeaseServer.wp_LeaseRevoke lp s A cid mid E.authOn E ρ S ci (auth.mdTokenOf md) cd r m Q n) $$ [HS Hperm HT]
  · iframe HS HT; iframe #
    iexact Hperm
  inext
  iintro %resp %err ⟨HS, Hout, Hg, #HSe⟩
  iunfold v3rpc.leaseRevokeOut at Hout
  icases Hout with (⟨%Hok, Hh⟩ | %Herr)
  · icases Hg with (%Hne | ⟨Hres, #Hck⟩)
    · exact absurd Hok.1 Hne
    iunfold v3rpc.leaseHdrOut at Hh
    icases Hh with ⟨%h, %rv, #Hhf, Hfd, -, #Hrev, #Hreach⟩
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
        unfold leaseRevokeRespMsg hdrFull
        isplitl []
        · ipureintro; exact Hok.2
        iexists h
        iframe #
        ipureintro; exact Hhn
      · ihave #Hre := v3rpc.etcdReached_of_srvRevLb E ρ.rd E.authOn rv hNx $$ Hreach
        iapply Hk $$ [] [Hres] []
        · iexact Hre
        · iexact Hres
        · iexact Hck
    · isplitr
      · ipureintro; intro h; first | exact absurd Hok h | exact absurd Hok.1 h | exact Herr.1
      iapply (handlerErrOut_allSrv _ err) $$ HΨe HSe
  · imodintro
    iapply HΨ
    iframe HS HSe
    isplitl
    · iintro %Hnil
      exact absurd Hnil Herr.2
    · isplitr
      · ipureintro; intro h; first | exact absurd Hok h | exact absurd Hok.1 h | exact Herr.1
      iapply (handlerErrOut_allSrv _ err) $$ HΨe HSe

/-- **etcd's `LeaseGrant` handler meets etcd's `LeaseGrant` spec at a success fact `G`**
(`etcd_leaseGrantHandlerOkGR` at the filter that covers every request). -/
theorem etcd_leaseGrantHandlerOkG (lp s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (on : Bool)
    (hNx : E.Nx = srvApi.kvNx γr on) (hoff : E.authOn = false) (S : IProp GF)
    (G : w64 × w64 → w64 → IProp GF) [∀ m id, Persistent (G m id)] :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.leaseServerAt lp s A cid mid ∗ v3rpc.lessorGrantOkGM E.authOn s E ρ S G ⊢
      grpcHandlerOwnOkT (lp @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty @!! go!"LeaseGrant") S
        (etcdLeaseGrantSpecG (EM := v3rpc.etcdModelOfServer E γr on) G) (reqIdTok ρ) := by
  iintro #H
  ihave #Hh := etcd_leaseGrantHandlerOkGR lp s A cid mid E ρ γr on hNx hoff S G (fun _ => True) $$ H
  unfold grpcHandlerOwnOkT
  iintro %m %Φ %ci %cd %r !> %Ψ ⟨HS, #Hctx, #Hrc, HT, #Hr, Hid, Hspec⟩ HΨ
  iapply Hh $$ %m %Φ %ci %cd %r [HS Hid Hspec HT] HΨ
  iframe; iframe #
  unfold etcdLeaseGrantSpecGR etcdLeaseGrantSpecGRW
  iunfold etcdLeaseGrantSpecG at Hspec
  iframe

/-- **etcd's `LeaseGrant` handler meets etcd's `LeaseGrant` spec at the lessor's history**
(`etcd_leaseGrantHandlerOkG` at the grant at the history, `v3rpc.lessorGrantOkLM`): the reply's
lease was granted at an index of `(mvcc.api.mvccLeases E.γ)`'s history. -/
theorem etcd_leaseGrantHandlerOkL (lp s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (on : Bool) (hNx : E.Nx = srvApi.kvNx γr on)
    (hoff : E.authOn = false) (S : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.leaseServerAt lp s A cid mid ∗ v3rpc.lessorGrantOkLM E.authOn s E ρ S ⊢
      grpcHandlerOwnOkT (lp @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty @!! go!"LeaseGrant") S
        (etcdLeaseGrantSpec (EM := v3rpc.etcdModelOfServer E γr on) (mvcc.api.mvccLeases E.γ)) (reqIdTok ρ) := by
  exact etcd_leaseGrantHandlerOkG lp s A cid mid E ρ γr on hNx hoff S _

/-- **etcd's `LeaseLeases` handler meets etcd's `LeaseLeases` spec at the lessor `γl`'s history**
(as `etcd_leaseLeasesHandlerOk`), with auth off and the lessor's reader invariant: the call is made
at a lower bound no older than the caller's grants (`grants_lb`), and the listing, of an index no
older than it, has each of them (`grants_listed`); with auth off the server neither errs nor answers
the empty listing (amendment (F3)). -/
theorem etcd_leaseLeasesHandlerOkL (T : GoInterfaceOk → IProp GF) (lp s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (γl : GName) (S : IProp GF) (n : Nat) (hoff : E.authOn = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.leaseServerAt lp s A cid mid ∗ v3rpc.raftLeaseRead s E γl S A.revR ∗
        auth.authPubLbM E.authMode n ∗ lease.lessorLb γl 0 ∗ lease.lessorRdInv γl ⊢
      grpcHandlerOkT (lp @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty @!! go!"LeaseLeases")
        iprop(S ∗ A.revR) (etcdLeaseLeasesSpec γl) T := by
  iintro ⟨#Pv, #Hat, #HL, #Hn, #H0, #Hinv⟩
  unfold grpcHandlerOkT
  iintro %req %Φ %ci %cd %r !> %Ψ ⟨⟨HS, Hrev⟩, #Hctx, #Hrc, -, -, Hspec⟩ HΨ
  iunfold etcdLeaseLeasesSpec, etcdLeaseLeasesSpecW at Hspec
  icases Hspec with ⟨%G, HG, Hk⟩
  ihave ⟨%m, -, #Hm, HG⟩ := grants_lb γl G 0 $$ [HG]
  · iframe H0; iexact HG
  iapply wp_fupd
  ihave #Hlibc := libCtxOk_of_runCtxW ci $$ Hrc
  ihave ⟨%tok, #HtokC0⟩ := auth.ctxToken_of_libCtxOk ci $$ Hlibc
  ihave #HtokC : iprop(□ (⌜E.authOn = true⌝ → auth.ctxToken (GoInterface.ok ci) tok)) $$ []
  · iintro !> -; iexact HtokC0
  iapply (v3rpc.LeaseServer.wp_LeaseLeases lp s A cid mid E γl S ci cd tok r n m) $$ [HS Hrev]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, Hrev, Hout, #HSe⟩
  iunfold v3rpc.leaseLeasesOut at Hout
  icases Hout with (⟨%Hok, %w, Hw, Hres⟩ | %Herr)
  · ihave %Hnn := typedPointsto_not_null $$ Hw
    iStructNamedSuffix Hw "_f"
    ipersist Header_f
    ipersist Leases_f
    icases Hres with ⟨%i, %ids, %Hmi, #Hids, Hh, Hl, -⟩
    ihave %Hnd := lease.leaseIdsAt_nodup γl i ids $$ Hids
    imod grants_listed γl G m i ids Hmi $$ [HG] with %HGl
    · iframe #; iexact HG
    iunfold v3rpc.leasesHdrDone at Hh
    icases Hh with ⟨Hfd, %dq, %rv, %log, Hrv, -, -⟩
    iunfold v3rpc.hdrFilled at Hfd
    icases Hfd with ⟨%Hhn, %t, %ld, Hcid, Hmid, Ht, Hld⟩
    ipersist Hcid
    ipersist Hmid
    ipersist Ht
    ipersist Hld
    ipersist Hrv
    iunfold leasesListIs at Hl
    icases Hl with ⟨%ps, Hsl, %Hlen, Hps⟩
    ipersist Hsl
    ihave Hps' : |==> [∗list] k ↦ x ∈ ps, iprop(∃ id : w64, ⌜ids[k]? = some id⌝ ∗
        structFieldRef etcdserverpb.LeaseStatus go!"ID" x ↦□ id) $$ [Hps]
    · iapply BigSepL.bigSepL_bupd
      iapply (BigSepL.bigSepL_mono (fun {k x} _ => leaseStatus_persist x ids k)) $$ Hps
    imod Hps' with #Hps'
    imodintro
    iapply HΨ
    iframe HS Hrev HSe
    isplitl
    rotate_left
    · ipureintro; intro h; first | exact absurd Hok h | exact absurd Hok.1 h | exact Herr.1
    iintro -
    iexists (LeaseLeasesRespM.mk (HdrM.mk cid mid rv t ld) ids)
    isplitl []
    · simp only [pbLeaseLeasesResponse]
      unfold leaseLeasesRespMsg hdrFull
      isplitl []
      · ipureintro; exact Hnn
      iexists w.Header', w.Leases', ps
      iframe #
      ipureintro; exact ⟨Hhn, Hlen⟩
    · iapply Hk
      ipureintro; exact ⟨Hnd, HGl⟩
  · imodintro
    iapply HΨ
    iframe HS Hrev HSe
    isplitl
    · iintro %Hnil
      exact absurd Hnil Herr.2.1
    · ipureintro; intro h; first | exact absurd Hok h | exact absurd Hok.1 h | exact Herr.1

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
     GrpcSpec.md (etcdLeaseGrantSpec (EM := v3rpc.etcdModelOfServer E γr false) (mvcc.api.mvccLeases E.γ)),
     (functions etcdserverpb._Lease_LeaseGrant_Handler []),
     interface.mkOk (go.GoType.PointerType
       go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q, pbLeaseGrantRequestT_reg, pbLeaseGrantResponseT_reg⟩]

/-- **The lease reads and the grant as grpc runs them, at the KV's run slot with the level-0 token**
(as `etcd_leaseReadMethodsOk`): the reads at the lease-read contract's slot, the grant at the
grant contract's `etcdRunSlot s E γr ∗ levelTok 0` (the `lgMu` reader the interceptors lend, the
quota check's `bemu` reader added by the `*quotaLeaseServer`), each rearranged into `etcdGrpcSlot s E γr ∗ levelTok 0`. -/
theorem etcd_leaseGrantMethodsOk (lp q s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (il im iu : GoFunc)
    (hA : A.revR = mvcc.api.mvccReaders E.γ 1) (hoff : E.authOn = false)
    (hNx : E.Nx = srvApi.kvNx γr false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.leaseServerAt lp s A cid mid ∗
        v3rpc.raftLeaseRead s E (mvcc.api.mvccLeases E.γ) iprop(E.RD ∗ levelTok 0) (mvcc.api.mvccReaders E.γ 1) ∗
        v3rpc.lessorGrantOkLM E.authOn s E ρ iprop(etcdRunSlot s E γr ∗ levelTok 0) ∗
        auth.authPubLbM E.authMode 0 ∗ lease.lessorLb (mvcc.api.mvccLeases E.γ) 0 ∗
        lease.lessorRdInv (mvcc.api.mvccLeases E.γ) ∗
        v3rpc.quotaLeaseServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩ s ∗
        □ (|==> idCred ρ.ids 1) ∗ v3rpc.logIcOk il s ρ ∗
        (□ ∀ (Q Qr : GoInterface → IProp GF) (T : GoInterfaceOk → IProp GF), srvInterceptorOkT im iprop(True) Q Qr T) ∗
        v3rpc.unaryIcOk iu ⊢
      [∗list] m ∈ etcdLeaseGrantMethods q E γr,
        grpcMethodOkMd #m.handler m.srv [il, im, iu] (etcdGrpcSlot s E γr) m.spec := by
  iintro ⟨#Pv, #Ps, #Hat, #HL0, #HG, #Hn, #Hm, #Hinv, #Hq, #HNR, #Hil, #Him, #Hiu⟩
  ihave #HL : v3rpc.raftLeaseRead s E (mvcc.api.mvccLeases E.γ) iprop(E.RD ∗ levelTok 0) A.revR $$ []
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
  ihave #Ht := etcd_leaseTTLHandlerOk (reqIdTok ρ) lp s A cid mid E (mvcc.api.mvccLeases E.γ) iprop(E.RD ∗ levelTok 0) 0 0 $$ []
  · iframe #
  ihave #Hl := etcd_leaseLeasesHandlerOkL (reqIdTok ρ) lp s A cid mid E (mvcc.api.mvccLeases E.γ) iprop(E.RD ∗ levelTok 0) 0
    hoff $$ []
  · iframe #
  ihave #Hg := etcd_leaseGrantHandlerOkL lp s A cid mid E ρ γr false hNx hoff iprop(etcdRunSlot s E γr ∗ levelTok 0)
    $$ []
  · iframe #
  ihave #HgM := grpcHandlerOwnOkT_md _ _ _ _ $$ Hg
  ihave #Hg1 := grpcHandlerOwnOkMdT_slot _ iprop(etcdRunSlot s E γr ∗ levelTok 0)
    iprop((etcdKVSlot s E γr ∗ levelTok 0) ∗ srvLgReader s) iprop(True) _ _ hg1 hg2 $$ HgM
  ihave #HtM := grpcHandlerOkT_md _ _ _ _ $$ Ht
  ihave #Ht' := grpcHandlerOkMdT_slot _ _ _ _ _ _ h1 h2 $$ HtM
  ihave #HlM := grpcHandlerOkT_md _ _ _ _ $$ Hl
  ihave #Hl' := grpcHandlerOkMdT_slot _ _ _ _ _ _ h1 h2 $$ HlM
  ihave #Hqt := v3rpc.quotaLease_ttlHandlerOkMd (reqIdTok ρ) (GrpcSpec.md etcdLeaseTTLSpec) q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩
    iprop((etcdKVSlot s E γr ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) $$ [Hq Ht']
  · iframe #
  ihave #Hql := v3rpc.quotaLease_leasesHandlerOkMd (reqIdTok ρ) (GrpcSpec.md (etcdLeaseLeasesSpec (mvcc.api.mvccLeases E.γ))) q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩
    iprop((etcdKVSlot s E γr ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) $$ [Hq Hl']
  · iframe #
  ihave #Hqg := v3rpc.quotaLease_grantHandlerOkMd_of v3rpc.quotaLeaseServer.wp_LeaseGrant (reqIdTok ρ)
    (GrpcSpec.md (etcdLeaseGrantSpec (EM := v3rpc.etcdModelOfServer E γr false) (mvcc.api.mvccLeases E.γ))) q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩
    iprop(etcdKVSlot s E γr ∗ levelTok 0) $$ [Hg1]
  · iframe #
  ihave #Hqg' := etcd_quotaHandlerOwnMd_lent0 _ (etcdKVSlot s E γr) s _ _ $$ Hqg
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Pproto : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave #HicsT := etcdIcsT il im iu s ρ $$ [Hil Him Hiu]
  · iframe #
  ihave #HlT := v3rpc.logRespLaws_respQr proto.SizeReply.wp_proof pbLeaseTimeToLiveResponse pbLeaseTimeToLiveResponseT rfl pbLeaseTimeToLiveResponseT_reg
    (by simp [pbLeaseTimeToLiveResponseT, pbLeaseTimeToLiveResponse, etcdserverpb.LeaseTimeToLiveResponse.ty, etcdserverpb.RangeResponse.ty])
    (by simp [pbLeaseTimeToLiveResponseT, pbLeaseTimeToLiveResponse, etcdserverpb.LeaseTimeToLiveResponse.ty, etcdserverpb.DeleteRangeResponse.ty]) $$ Pproto
  ihave #HlL := v3rpc.logRespLaws_respQr proto.SizeReply.wp_proof pbLeaseLeasesResponse pbLeaseLeasesResponseT rfl pbLeaseLeasesResponseT_reg
    (by simp [pbLeaseLeasesResponseT, pbLeaseLeasesResponse, etcdserverpb.LeaseLeasesResponse.ty, etcdserverpb.RangeResponse.ty])
    (by simp [pbLeaseLeasesResponseT, pbLeaseLeasesResponse, etcdserverpb.LeaseLeasesResponse.ty, etcdserverpb.DeleteRangeResponse.ty]) $$ Pproto
  ihave #HlG := v3rpc.logRespLaws_respQr proto.SizeReply.wp_proof pbLeaseGrantResponse pbLeaseGrantResponseT rfl pbLeaseGrantResponseT_reg
    (by simp [pbLeaseGrantResponseT, pbLeaseGrantResponse, etcdserverpb.LeaseGrantResponse.ty, etcdserverpb.RangeResponse.ty])
    (by simp [pbLeaseGrantResponseT, pbLeaseGrantResponse, etcdserverpb.LeaseGrantResponse.ty, etcdserverpb.DeleteRangeResponse.ty]) $$ Pproto
  ihave #HicsT0 := HicsT $$ %(respQr (GF := GF) pbLeaseTimeToLiveResponse)
  ihave #HicsTT := HicsT0 $$ HlT
  ihave #HicsL0 := HicsT $$ %(respQr (GF := GF) pbLeaseLeasesResponse)
  ihave #HicsLL := HicsL0 $$ HlL
  ihave #HicsG0 := HicsT $$ %(respQr (GF := GF) pbLeaseGrantResponse)
  ihave #HicsGG := HicsG0 $$ HlG
  ihave #Hmt := etcd_leaseTTLMethodOkMd q _ iprop(etcdKVSlot s E γr ∗ srvBemuReader s)
    _ (etcdIcRs s) ρ $$ [Hqt Ppb HNR HicsTT]
  · iframe #
  ihave #Hml := etcd_leaseLeasesMethodOkMd q _ iprop(etcdKVSlot s E γr ∗ srvBemuReader s)
    _ (etcdIcRs s) ρ $$ [Hql Ppb HNR HicsLL]
  · iframe #
  ihave #Hmg := etcd_leaseGrantMethodOkMd q _ iprop(etcdKVSlot s E γr ∗ srvBemuReader s)
    _ (etcdIcRs s) ρ $$ [Hqg' Ppb HNR HicsGG]
  · iframe #
  ihave #Hmt' := Hmt
  ihave #Hml' := Hml
  ihave #Hmg' := Hmg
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
          (etcdGrpcSlot s E γr) (GrpcSpec.md (etcdLeaseGrantSpec (EM := v3rpc.etcdModelOfServer E γr false) (mvcc.api.mvccLeases E.γ))))
    iexact Hmg''
  iapply BigSepL.bigSepL_nil.2
  itrivial

/-- **etcd's `LeaseTimeToLive` handler meets the revocable mode's spec** (`etcdLeaseTTLSpecLive`;
the lease-expiry plan's E3, 2026-11-05), over the lease-read contract at the run resource `S` and the
revision reader `A.revR`, at the auth store's lower bound `n`: the call is made at the caller's lower
bound `m` of the lessor's history, and `LeaseServer.LeaseTimeToLive`'s answer (`leaseTTLOut`) carries
the server's facts under the lease-TTL row: its own TTL `-1` reply the not-found one. -/
theorem etcd_leaseTTLHandlerOkLive (T : GoInterfaceOk → IProp GF) (lp s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (γl : GName) (S : IProp GF) (n : Nat) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.leaseServerAt lp s A cid mid ∗ v3rpc.raftLeaseRead s E γl S A.revR ∗
        auth.authPubLbM E.authMode n ⊢
      grpcHandlerOkT (lp @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty @!! go!"LeaseTimeToLive")
        iprop(S ∗ A.revR) (etcdLeaseTTLSpecLive γl (leaseTTLRow s γl)) T := by
  iintro ⟨#Pv, #Hat, #HL, #Hn⟩
  unfold grpcHandlerOkT
  iintro %req %Φ %ci %cd %r !> %Ψ ⟨⟨HS, Hrev⟩, #Hctx, #Hrc, -, #Hr, Hspec⟩ HΨ
  iunfold etcdLeaseTTLSpecLive, etcdLeaseTTLSpecLiveW at Hspec
  icases Hspec with ⟨%m, #Hm, Hk⟩
  rw [show (pbLeaseTimeToLiveRequest (GF := GF)).recv r req =
      iprop(∃ v : etcdserverpb.LeaseTimeToLiveRequest, r ↦□ v ∗ ⌜(v.ID', v.Keys') = req⌝) from rfl]
  icases Hr with ⟨%v, #Hv, %Hvm⟩
  iapply wp_fupd
  ihave #Hlibc := libCtxOk_of_runCtxW ci $$ Hrc
  ihave #Hnetc := netCtxOk_of_runCtxW ci $$ Hrc
  ihave #Hcausec := ctxCauseOk_of_runCtxW ci $$ Hrc
  ihave ⟨%tok, #HtokC0⟩ := auth.ctxToken_of_libCtxOk ci $$ Hlibc
  ihave #HtokC : iprop(□ (⌜E.authOn = true⌝ → auth.ctxToken (GoInterface.ok ci) tok)) $$ []
  · iintro !> -; iexact HtokC0
  iapply (v3rpc.LeaseServer.wp_LeaseTimeToLive lp s A cid mid E γl S ci cd tok r DFrac.discard v n m)
    $$ [HS Hrev]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, Hrev, -, Hout, #HSe⟩
  iunfold v3rpc.leaseTTLOut at Hout
  icases Hout with (⟨%Hok, %w, Hw, %Hid, Hh, -, -, Harm⟩ | %Herr)
  · ihave #Hf : □ (leaseTTLRow s γl -∗
        (∃ i : Nat, ⌜m ≤ i⌝ ∗ lease.leaseTTLAt γl i v.ID' w.GrantedTTL') ∨
        lease.leaseAbsentFrom γl m v.ID') $$ [Harm]
    · icases Harm with (#Hf | ⟨-, #Hnf⟩)
      · iexact Hf
      · iintro !> #Hrow
        iright
        iapply Hnf $$ Hrow
    ihave %Hnn := typedPointsto_not_null $$ Hw
    iunfold v3rpc.leaseHdrDone at Hh
    icases Hh with ⟨Hfd, %dq, %rv, Hrv⟩
    iunfold v3rpc.hdrFilled at Hfd
    icases Hfd with ⟨%Hhn, %t, %ld, Hcid, Hmid, Ht, Hl⟩
    ipersist Hcid
    ipersist Hmid
    ipersist Ht
    ipersist Hl
    ipersist Hrv
    iStructNamedSuffix Hw "_f"
    ipersist Header_f
    ipersist ID_f
    ipersist TTL_f
    ipersist GrantedTTL_f
    ipersist Keys_f
    imodintro
    iapply HΨ
    iframe HS Hrev HSe
    isplitl
    rotate_left
    · ipureintro; intro h; first | exact absurd Hok h | exact absurd Hok.1 h | exact Herr.1
    iintro -
    iexists (LeaseTTLRespM.mk (HdrM.mk cid mid rv t ld) w.ID' w.TTL' w.GrantedTTL')
    isplitl []
    · simp only [pbLeaseTimeToLiveResponse]
      unfold leaseTTLRespMsg hdrFull
      isplitl []
      · ipureintro; exact Hnn
      iexists w.Header', w.Keys'
      iframe #
      ipureintro; exact Hhn
    · have hid' : (LeaseTTLRespM.mk (HdrM.mk cid mid rv t ld) w.ID' w.TTL' w.GrantedTTL').id =
          req.1 := by
        simp only; rw [Hid, ← Hvm]
      iapply Hk $$ %(LeaseTTLRespM.mk (HdrM.mk cid mid rv t ld) w.ID' w.TTL' w.GrantedTTL') %hid'
      simp only
      rw [Hid]
      iexact Hf
  · imodintro
    iapply HΨ
    iframe HS Hrev HSe
    isplitl
    · iintro %Hnil
      exact absurd Hnil Herr.2
    · ipureintro; intro h; first | exact absurd Hok h | exact absurd Hok.1 h | exact Herr.1

/-- **etcd's `LeaseLeases` handler meets the revocable mode's spec** (`etcdLeaseLeasesSpecLive`; the
lease-expiry plan's E3, 2026-11-05), with auth off: the call is made at the caller's lower bound `m`
of the lessor's history, and the listing is the lessor's ids at an index `≥ m` (`leaseLeasesOut`'s;
with auth off the server answers neither an error nor the empty listing, amendment (F3)). -/
theorem etcd_leaseLeasesHandlerOkLive (T : GoInterfaceOk → IProp GF) (lp s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (γl : GName) (S : IProp GF) (n : Nat) (hoff : E.authOn = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.leaseServerAt lp s A cid mid ∗ v3rpc.raftLeaseRead s E γl S A.revR ∗
        auth.authPubLbM E.authMode n ⊢
      grpcHandlerOkT (lp @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty @!! go!"LeaseLeases")
        iprop(S ∗ A.revR) (etcdLeaseLeasesSpecLive γl) T := by
  iintro ⟨#Pv, #Hat, #HL, #Hn⟩
  unfold grpcHandlerOkT
  iintro %req %Φ %ci %cd %r !> %Ψ ⟨⟨HS, Hrev⟩, #Hctx, #Hrc, -, -, Hspec⟩ HΨ
  iunfold etcdLeaseLeasesSpecLive, etcdLeaseLeasesSpecLiveW at Hspec
  icases Hspec with ⟨%m, #Hm, Hk⟩
  iapply wp_fupd
  ihave #Hlibc := libCtxOk_of_runCtxW ci $$ Hrc
  ihave ⟨%tok, #HtokC0⟩ := auth.ctxToken_of_libCtxOk ci $$ Hlibc
  ihave #HtokC : iprop(□ (⌜E.authOn = true⌝ → auth.ctxToken (GoInterface.ok ci) tok)) $$ []
  · iintro !> -; iexact HtokC0
  iapply (v3rpc.LeaseServer.wp_LeaseLeases lp s A cid mid E γl S ci cd tok r n m) $$ [HS Hrev]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, Hrev, Hout, #HSe⟩
  iunfold v3rpc.leaseLeasesOut at Hout
  icases Hout with (⟨%Hok, %w, Hw, Hres⟩ | %Herr)
  · ihave %Hnn := typedPointsto_not_null $$ Hw
    iStructNamedSuffix Hw "_f"
    ipersist Header_f
    ipersist Leases_f
    icases Hres with ⟨%i, %ids, %Hmi, #Hids, Hh, Hl, -⟩
    iunfold v3rpc.leasesHdrDone at Hh
    icases Hh with ⟨Hfd, %dq, %rv, %log, Hrv, -, -⟩
    iunfold v3rpc.hdrFilled at Hfd
    icases Hfd with ⟨%Hhn, %t, %ld, Hcid, Hmid, Ht, Hld⟩
    ipersist Hcid
    ipersist Hmid
    ipersist Ht
    ipersist Hld
    ipersist Hrv
    iunfold leasesListIs at Hl
    icases Hl with ⟨%ps, Hsl, %Hlen, Hps⟩
    ipersist Hsl
    ihave Hps' : |==> [∗list] k ↦ x ∈ ps, iprop(∃ id : w64, ⌜ids[k]? = some id⌝ ∗
        structFieldRef etcdserverpb.LeaseStatus go!"ID" x ↦□ id) $$ [Hps]
    · iapply BigSepL.bigSepL_bupd
      iapply (BigSepL.bigSepL_mono (fun {k x} _ => leaseStatus_persist x ids k)) $$ Hps
    imod Hps' with #Hps'
    imodintro
    iapply HΨ
    iframe HS Hrev HSe
    isplitl
    rotate_left
    · ipureintro; intro h; first | exact absurd Hok h | exact absurd Hok.1 h | exact Herr.1
    iintro -
    iexists (LeaseLeasesRespM.mk (HdrM.mk cid mid rv t ld) ids)
    isplitl []
    · simp only [pbLeaseLeasesResponse]
      unfold leaseLeasesRespMsg hdrFull
      isplitl []
      · ipureintro; exact Hnn
      iexists w.Header', w.Leases', ps
      iframe #
      ipureintro; exact ⟨Hhn, Hlen⟩
    · iapply Hk
      iexists i
      iframe Hids
      ipureintro; exact Hmi
  · imodintro
    iapply HΨ
    iframe HS Hrev HSe
    isplitl
    · iintro %Hnil
      exact absurd Hnil Herr.2.1
    · ipureintro; intro h; first | exact absurd Hok h | exact absurd Hok.1 h | exact Herr.1

/-- **etcd's lease reads and grant in the revocable lease mode** as registered (the lease-expiry
plan's X2, 2026-11-04; the reads at the revocable mode's specs since E3, 2026-11-05):
`LeaseTimeToLive` at the lessor `(mvcc.api.mvccLeases E.γ)` and the server `s` (`etcdLeaseTTLSpecLive`), `LeaseLeases`
at the lessor's history from the caller's lower bound (`etcdLeaseLeasesSpecLive`: no grant listed, since
a revocable lessor need not list a lease it granted) and `LeaseGrant` at the live spec
(`etcdLeaseGrantSpecLive`), the generated handlers of `Lease_ServiceDesc` with the
`*quotaLeaseServer` `q`. -/
def etcdLeaseGrantLiveMethods (q s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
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
     GrpcSpec.md (etcdLeaseGrantSpecLive (EM := v3rpc.etcdModelOfServer E γr false) (mvcc.api.mvccLeases E.γ)),
     (functions etcdserverpb._Lease_LeaseGrant_Handler []),
     interface.mkOk (go.GoType.PointerType
       go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #q, pbLeaseGrantRequestT_reg, pbLeaseGrantResponseT_reg⟩]

/-- **The lease reads and the live grant as grpc runs them, at the KV's run slot with the level-0
token** (as `etcd_leaseGrantMethodsOk`): the reads at the revocable mode's specs
(`etcd_leaseTTLHandlerOkLive`, `etcd_leaseLeasesHandlerOkLive`, auth off), the grant over the grant
contract at the mode-free fact (`v3rpc.grantLiveG`). -/
theorem etcd_leaseGrantLiveMethodsOk (lp q s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (il im iu : GoFunc)
    (hA : A.revR = mvcc.api.mvccReaders E.γ 1) (hoff : E.authOn = false)
    (hNx : E.Nx = srvApi.kvNx γr false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.leaseServerAt lp s A cid mid ∗
        v3rpc.raftLeaseRead s E (mvcc.api.mvccLeases E.γ) iprop(E.RD ∗ levelTok 0) (mvcc.api.mvccReaders E.γ 1) ∗
        v3rpc.lessorGrantOkGM E.authOn s E ρ iprop(etcdRunSlot s E γr ∗ levelTok 0) (v3rpc.grantLiveG E)
          (fun m => m.2 = W64 0) ∗
        auth.authPubLbM E.authMode 0 ∗ lease.lessorLb (mvcc.api.mvccLeases E.γ) 0 ∗
        v3rpc.quotaLeaseServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩ s ∗
        □ (|==> idCred ρ.ids 1) ∗ v3rpc.logIcOk il s ρ ∗
        (□ ∀ (Q Qr : GoInterface → IProp GF) (T : GoInterfaceOk → IProp GF), srvInterceptorOkT im iprop(True) Q Qr T) ∗
        v3rpc.unaryIcOk iu ⊢
      [∗list] m ∈ etcdLeaseGrantLiveMethods q s E γr,
        grpcMethodOkMd #m.handler m.srv [il, im, iu] (etcdGrpcSlot s E γr) m.spec := by
  iintro ⟨#Pv, #Ps, #Hat, #HL0, #HG, #Hn, #Hm, #Hq, #HNR, #Hil, #Him, #Hiu⟩
  ihave #HL : v3rpc.raftLeaseRead s E (mvcc.api.mvccLeases E.γ) iprop(E.RD ∗ levelTok 0) A.revR $$ []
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
  ihave #Ht := etcd_leaseTTLHandlerOkLive (reqIdTok ρ) lp s A cid mid E (mvcc.api.mvccLeases E.γ) iprop(E.RD ∗ levelTok 0) 0
    $$ []
  · iframe #
  ihave #Hl := etcd_leaseLeasesHandlerOkLive (reqIdTok ρ) lp s A cid mid E (mvcc.api.mvccLeases E.γ) iprop(E.RD ∗ levelTok 0) 0
    hoff $$ []
  · iframe #
  ihave #HtM := grpcHandlerOkT_md _ _ _ _ $$ Ht
  ihave #Ht' := grpcHandlerOkMdT_slot _ _ _ _ _ _ h1 h2 $$ HtM
  ihave #HlM := grpcHandlerOkT_md _ _ _ _ $$ Hl
  ihave #Hl' := grpcHandlerOkMdT_slot _ _ _ _ _ _ h1 h2 $$ HlM
  ihave #Hqt := v3rpc.quotaLease_ttlHandlerOkMd (reqIdTok ρ) (GrpcSpec.md (etcdLeaseTTLSpecLive (mvcc.api.mvccLeases E.γ) (leaseTTLRow s (mvcc.api.mvccLeases E.γ)))) q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩
    iprop((etcdKVSlot s E γr ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) $$ [Hq Ht']
  · iframe #
  ihave #Hql := v3rpc.quotaLease_leasesHandlerOkMd (reqIdTok ρ) (GrpcSpec.md (etcdLeaseLeasesSpecLive (mvcc.api.mvccLeases E.γ))) q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩
    iprop((etcdKVSlot s E γr ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) $$ [Hq Hl']
  · iframe #
  ihave #Ppb0 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Pproto : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave #HicsT := etcdIcsT il im iu s ρ $$ [Hil Him Hiu]
  · iframe #
  ihave #HlT := v3rpc.logRespLaws_respQr proto.SizeReply.wp_proof pbLeaseTimeToLiveResponse pbLeaseTimeToLiveResponseT rfl pbLeaseTimeToLiveResponseT_reg
    (by simp [pbLeaseTimeToLiveResponseT, pbLeaseTimeToLiveResponse, etcdserverpb.LeaseTimeToLiveResponse.ty, etcdserverpb.RangeResponse.ty])
    (by simp [pbLeaseTimeToLiveResponseT, pbLeaseTimeToLiveResponse, etcdserverpb.LeaseTimeToLiveResponse.ty, etcdserverpb.DeleteRangeResponse.ty]) $$ Pproto
  ihave #HlL := v3rpc.logRespLaws_respQr proto.SizeReply.wp_proof pbLeaseLeasesResponse pbLeaseLeasesResponseT rfl pbLeaseLeasesResponseT_reg
    (by simp [pbLeaseLeasesResponseT, pbLeaseLeasesResponse, etcdserverpb.LeaseLeasesResponse.ty, etcdserverpb.RangeResponse.ty])
    (by simp [pbLeaseLeasesResponseT, pbLeaseLeasesResponse, etcdserverpb.LeaseLeasesResponse.ty, etcdserverpb.DeleteRangeResponse.ty]) $$ Pproto
  ihave #HlG := v3rpc.logRespLaws_respQr proto.SizeReply.wp_proof pbLeaseGrantResponse pbLeaseGrantResponseT rfl pbLeaseGrantResponseT_reg
    (by simp [pbLeaseGrantResponseT, pbLeaseGrantResponse, etcdserverpb.LeaseGrantResponse.ty, etcdserverpb.RangeResponse.ty])
    (by simp [pbLeaseGrantResponseT, pbLeaseGrantResponse, etcdserverpb.LeaseGrantResponse.ty, etcdserverpb.DeleteRangeResponse.ty]) $$ Pproto
  ihave #HicsT0 := HicsT $$ %(respQr (GF := GF) pbLeaseTimeToLiveResponse)
  ihave #HicsTT := HicsT0 $$ HlT
  ihave #HicsL0 := HicsT $$ %(respQr (GF := GF) pbLeaseLeasesResponse)
  ihave #HicsLL := HicsL0 $$ HlL
  ihave #HicsG0 := HicsT $$ %(respQr (GF := GF) pbLeaseGrantResponse)
  ihave #HicsGG := HicsG0 $$ HlG
  ihave #Hmt0 := etcd_leaseTTLMethodOkMd q _ iprop(etcdKVSlot s E γr ∗ srvBemuReader s)
    _ (etcdIcRs s) ρ $$ [Hqt Ppb0 HNR HicsTT]
  · iframe #
  ihave #Hml0 := etcd_leaseLeasesMethodOkMd q _ iprop(etcdKVSlot s E γr ∗ srvBemuReader s)
    _ (etcdIcRs s) ρ $$ [Hql Ppb0 HNR HicsLL]
  · iframe #
  ihave #Hmt1 := Hmt0
  ihave #Hml1 := Hml0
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
  have hg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.leaseServerAt lp s A cid mid ∗
        v3rpc.lessorGrantOkGM E.authOn s E ρ iprop(etcdRunSlot s E γr ∗ levelTok 0) (v3rpc.grantLiveG E)
          (fun m => m.2 = W64 0) ⊢
      grpcHandlerOwnOkT (lp @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty @!! go!"LeaseGrant")
        iprop(etcdRunSlot s E γr ∗ levelTok 0)
        (etcdLeaseGrantSpecLive (EM := v3rpc.etcdModelOfServer E γr false) (mvcc.api.mvccLeases E.γ)) (reqIdTok ρ) :=
    etcd_leaseGrantHandlerOkGR lp s A cid mid E ρ γr false hNx hoff iprop(etcdRunSlot s E γr ∗ levelTok 0)
      (v3rpc.grantLiveG E) (fun m => m.2 = W64 0)
  ihave #Hg := hg $$ []
  · iframe #
  ihave #HgM := grpcHandlerOwnOkT_md _ _ _ _ $$ Hg
  ihave #Hg1 := grpcHandlerOwnOkMdT_slot _ iprop(etcdRunSlot s E γr ∗ levelTok 0)
    iprop((etcdKVSlot s E γr ∗ levelTok 0) ∗ srvLgReader s) iprop(True) _ _ hg1 hg2 $$ HgM
  ihave #Hqg := v3rpc.quotaLease_grantHandlerOkMd_of v3rpc.quotaLeaseServer.wp_LeaseGrant (reqIdTok ρ)
    (GrpcSpec.md (etcdLeaseGrantSpecLive (EM := v3rpc.etcdModelOfServer E γr false) (mvcc.api.mvccLeases E.γ))) q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #lp⟩
    iprop(etcdKVSlot s E γr ∗ levelTok 0) $$ [Hg1]
  · iframe #
  ihave #Hqg' := etcd_quotaHandlerOwnMd_lent0 _ (etcdKVSlot s E γr) s _ _ $$ Hqg
  ihave #Hmg := etcd_leaseGrantMethodOkMd q _ iprop(etcdKVSlot s E γr ∗ srvBemuReader s)
    _ (etcdIcRs s) ρ $$ [Hqg' Ppb0 HNR HicsGG]
  · iframe #
  ihave #Hmg' := Hmg
  ihave #Hmg'' := grpcMethodOkMd_slot _ _ _ _ (etcdGrpcSlot s E γr) _ _ h5 h6 $$ Hmg'
  unfold etcdLeaseGrantLiveMethods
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
          (etcdGrpcSlot s E γr) (GrpcSpec.md (etcdLeaseGrantSpecLive (EM := v3rpc.etcdModelOfServer E γr false) (mvcc.api.mvccLeases E.γ))))
    iexact Hmg''
  iapply BigSepL.bigSepL_nil.2
  itrivial

end served

end client
end EtcdGrove
end Perennial
