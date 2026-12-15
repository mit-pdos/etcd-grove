/-
**The server's `LeaseGrant` meets the handler's contract at the lessor's history** (the lease-grant
plan's 2.4, `notes/lease-grant-plan.md`): `lessorGrantOkLM ρ.kv.au s E ρ S` (`InvLeaseGrant.lean`) from the
server's `EtcdServer.LeaseGrant.spec`, in a cluster that grants leases, at a run's resource `S`
lending the request path's readers. Lean-first (no Rocq counterpart).
-/
module

public import Proof.context.ReqKeys
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvLeaseGrant
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerKV
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__LeaseGrant
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseApi
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.GrantReceipt

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- Keep both the lessor history and the observation selected by the caller. -/
private theorem lessorGrantOkBoth_of_server (G : w64 × w64 → w64 → IProp GF)
    (hLG : EtcdServer.LeaseGrant.specAt (GF := GF) (hG := hG) G)
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (S : IProp GF) (h : srvGrantsLeases E ρ)
    (R : w64 × w64 → Prop) (hR : ∀ m, R m → ρ.rd.kv.lm = .revocable → m.2 = W64 0) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthAt s E ∗ □ (|==> idCred ρ.ids 1) ∗
      (□ ∀ m : w64 × w64, ⌜R m⌝ -∗ grantObserve E ρ G m) ∗
      □ (S -∗ srvLeadTimeReader s ∗ E.RD ∗ (srvLeadTimeReader s ∗ E.RD -∗ S)) ⊢
      lessorGrantOkGM ρ.kv.au s E ρ S (fun m id => iprop(grantLiveG E m id ∗ G m id)) R := by
  iintro ⟨#Hpkg, #Hq, #Hrd, #Hau, #Hcred, #Hobs, #HS⟩
  ihave #Hdis := isServerReadM_disabledGate ρ.kv.au s E γr $$ Hrd
  unfold lessorGrantOkGM
  iintro %ci %tok %cd %r %m %Q %n !> %Φ ⟨HSr, #Hn, #Hctx, #Hrun, #HtokC, #Hreq, Hid, %HRm, Hp⟩ HΦ
  ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrun
  ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrun
  ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrun
  ihave ⟨Hlt, HRD, Hback⟩ := HS $$ HSr
  -- the permit at the server's context form (`hdrBoundM_tok`)
  ihave Hp := leaseGrantPermitM_mono ρ.kv.au ρ.raft ρ.kv _ (hdrBoundM true s E tok) m.1 Q
    (fun hm => hdrBoundM_tok s E tok hm) $$ Hp
  wp_apply (hLG s E ρ ci cd tok r m.1 m.2 Q n none) $$ [Hlt HRD Hid Hp] as %resp %err ⟨Hlt, HRD, Hans⟩
  · iframe # Hlt HRD
    isplitr
    · ipureintro; exact ⟨h, hR m HRm⟩
    isplitl [Hid]
    · iunfold leaseGrantReqOwn
      iunfold leaseGrantReqIs at Hreq
      iunfold leaseGrantReqIdOwn at Hid
      icases Hreq with ⟨%Hrn, #Httl, #Hlu⟩
      iframe Httl Hid Hlu
      ipureintro; exact Hrn
    iframe Hp
    rw [realTimeLbKO_none]
    isplitr
    · itrivial
    iapply Hobs $$ %m %HRm
  ihave HSr := Hback $$ [Hlt HRD]
  · iframe Hlt HRD
  iapply HΦ
  iframe HSr
  icases Hans with (⟨%He, Hresp, -, #Hfr, ⟨%gid, #Hgi, HG⟩, Hres, -⟩ | ⟨%He, #HaE⟩)
  · obtain ⟨rfl, hnn⟩ := He
    iunfold leaseGrantedResp at Hresp
    icases Hresp with ⟨%id, %ttl, %e, %i, %hh, %rv, #Hh, #Hrv, %Hrv0, #Hlb, Hown, #Hid', %Hid0,
      #Httl, #He', #Hhpb, #Hrpb, #Hgr⟩
    iunfold txn.respHdrOwn at Hown
    icases Hown with ⟨%h', #Hh', %Hnn', %c, %mm, %t, %l, Hc, Hm, Ht, Hl⟩
    icombine Hh Hh' gives %Hhh
    subst Hhh
    isplitl [Hc Hm Ht Hl]
    · iunfold leaseGrantAns
      ileft
      isplitr
      · ipureintro; exact ⟨rfl, hnn⟩
      isplitl
      · iunfold leaseHdrAns
        iexists hh, rv
        iframe Hh Hrv Hlb Hhpb
        isplitl
        · iunfold hdrW
          isplitr
          · ipureintro; exact Hnn'
          iexists c, mm, t, l
          iframe Hc Hm Ht Hl
        ipureintro; exact Hrv0
      iframe Hrpb
      iunfold leaseGrantFields
      iexists id, ttl, e
      iframe Hid' Httl He'
      ipureintro; exact Hid0
    iright
    iexists id
    iframe Hid'
    icombine Hid' Hgi gives %heq
    subst heq
    isplitl [HG]
    · isplitr [HG]
      rotate_left
      · cases m; iexact HG
      iunfold grantLiveG
      icases Hgr with ⟨%l, #Hgl, #Hgreq⟩
      iexists i, l
      iframe Hgl Hgreq
    isplitl [Hres]
    rotate_left
    · iapply leaseCheckFrom_of_authedFrom $$ Hfr
    cases hon : ρ.kv.au
    · iapply leaseGrantResT_false
    · ihave ⟨%id', #Hid2, HT⟩ := leaseGrantResT_true s E ρ tok m.1 resp Q $$ Hres
      icombine Hid' Hid2 gives %Hii
      subst Hii
      iexact HT
  · obtain ⟨rfl, hne⟩ := He
    isplitl
    · iunfold leaseGrantAns
      iright
      iapply srvErrIs_of_applyErrIs _ hne $$ HaE
    ileft; ipureintro; exact hne

/-- The successful RPC returns the selected observation at the response id. -/
theorem lessorGrantOkReceipt_of_server (G : w64 × w64 → w64 → IProp GF)
    (hLG : EtcdServer.LeaseGrant.specAt (GF := GF) (hG := hG) G)
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (S : IProp GF) (h : srvGrantsLeases E ρ)
    (R : w64 × w64 → Prop) (hR : ∀ m, R m → ρ.rd.kv.lm = .revocable → m.2 = W64 0) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthAt s E ∗ □ (|==> idCred ρ.ids 1) ∗
      (□ ∀ m : w64 × w64, ⌜R m⌝ -∗ grantObserve E ρ G m) ∗
      □ (S -∗ srvLeadTimeReader s ∗ E.RD ∗ (srvLeadTimeReader s ∗ E.RD -∗ S)) ⊢
      lessorGrantOkGM ρ.kv.au s E ρ S G R := by
  iintro H
  ihave #HL := lessorGrantOkBoth_of_server G hLG s E ρ γr S h R hR $$ H
  iapply lessorGrantOkGM_mono ρ.kv.au s E ρ S (fun m id => iprop(grantLiveG E m id ∗ G m id))
    _ R R (fun _ hr => hr)
  iframe HL
  iintro !> %m %id ⟨-, H⟩; iexact H

/-- **The server's `LeaseGrant` meets the grant contract at the mode-free fact** (`grantLiveG`; the
lease-expiry plan's X2, 2026-11-04) in a cluster that grants leases, given the
run's resource `S` lending the request path's readers (`EtcdServer.LeaseGrant.spec`'s), with the auth store's contract
(`srvAuthAt`, amendment (G): from both server views, `srvAuthAt_of_views`). The
header's answer (`leaseHdrAns`): the revision reached (`leaseGrantedResp`'s `srvRevLb`), the four id fields from its `txn.respHdrOwn`; the error one the
gRPC layer can take (`srvErrIs_of_applyErrIs`). (E3, 2026-11-04) For the requests of a filter `R`
that, in the revocable lease mode, has only `ID = 0` (`EtcdServer.LeaseGrant.spec`'s premise).
(Auth-lease S3c, decision D6/C5′, 2026-11-15: at the environment's auth mode, the server's view
`isServerReqM E.authOn` and the contract `lessorGrantOkGM E.authOn`, the client's update passed
through and the result at the request context's token. No-mode N3 m5a, 2026-12-06: keyed on the
deployment's auth setting `ρ.kv.au`, and the read view `isServerReadM ρ.kv.au` gives the server spec's
disabled-store premise at `au = false`, `isServerReadM_disabledGate`.) -/
theorem lessorGrantOkLive_of_server (hLG : EtcdServer.LeaseGrant.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (S : IProp GF) (h : srvGrantsLeases E ρ)
    (R : w64 × w64 → Prop) (hR : ∀ m, R m → ρ.rd.kv.lm = .revocable → m.2 = W64 0) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthAt s E ∗ □ (|==> idCred ρ.ids 1) ∗
      □ (S -∗ srvLeadTimeReader s ∗ E.RD ∗ (srvLeadTimeReader s ∗ E.RD -∗ S)) ⊢
      lessorGrantOkGM ρ.kv.au s E ρ S (grantLiveG E) R := by
  have h0 : EtcdServer.LeaseGrant.specAt (GF := GF) (hG := hG) (fun _ _ => iprop(True)) := by
    intro s E ρ ctx cd tok r ttl id0 Q n oτ0
    iintro %Φ ⟨#Hp, Ha, Hb, Hc, Hd, He, Hf, Hg, Hh, Hi, Hj, Hk, Hl, Hm, Hn, Ho, Hrt, -⟩ HΦ
    wp_apply (hLG s E ρ ctx cd tok r ttl id0 Q n oτ0)
      $$ [Ha Hb Hc Hd He Hf Hg Hh Hi Hj Hk Hl Hm Hn Ho Hrt] as %resp %err ⟨Hlt, HRD, Hres⟩
    · iframe #
      iframe
    iapply HΦ
    iframe Hlt HRD
    icases Hres with (⟨Ha, Hb, Hc, Hd, He, Hf⟩ | Herr)
    · ileft
      ihave ⟨%id, #Hid, Hb⟩ : iprop(∃ id : w64, structFieldRef etcdserverpb.LeaseGrantResponse go!"ID" resp ↦□ id ∗
          leaseGrantedResp E resp ttl) $$ [Hb]
      · iunfold leaseGrantedResp at Hb
        icases Hb with ⟨%id, %t, %e, %i, %hh, %rv, #Hh, #Hrv, %hrv, #Hlb, Hown, #Hid, Hrest⟩
        iexists id
        isplitr
        · iexact Hid
        iunfold leaseGrantedResp
        iexists id, t, e, i, hh, rv
        iframe Hh Hrv Hlb Hown Hid Hrest
        ipureintro; exact hrv
      iframe Ha Hb Hc Hd He Hf
      iexists id; iframe Hid
    · iright; iexact Herr
  iintro ⟨#Hpkg, #Hq, #Hrd, #Hau, #Hcred, #HS⟩
  ihave #HL := lessorGrantOkBoth_of_server (fun _ _ => iprop(True)) h0 s E ρ γr S h R hR $$ []
  · iframe #
    iintro !> %m -
    iunfold grantObserve
    iexists []
    isplitr
    · ileft; ipureintro; rfl
    iintro !> %id - - Hnc
    imodintro; iframe Hnc
  iapply lessorGrantOkGM_mono ρ.kv.au s E ρ S (fun m id => iprop(grantLiveG E m id ∗ True))
    _ R R (fun _ hr => hr)
  iframe HL
  iintro !> %m %id ⟨H, -⟩; iexact H

/-- **The server's `LeaseGrant` meets `lessorGrantOkLM`** (the grant at the lessor's history) in a
cluster that grants leases, (the lease-expiry plan's X2, 2026-11-04) in the monotone lease mode
(`lease.srvInv … .mono`), which turns the reply's mode-free fact (`lessorGrantOkLive_of_server`)
into the grant at the history (`lease.srvInv_grantedAt`); (E3) the names' lease mode not
revocable, so every request is covered. (Auth-lease S4, the C5′ merge, 2026-11-16: at the
environment's auth mode, the server's view `isServerReqM E.authOn`; until then `lessorGrantOkL_of_server`,
with auth off. No-mode N3 m5a: at `ρ.kv.au`, with the read view, as `lessorGrantOkLive_of_server`.) -/
theorem lessorGrantOkLM_of_server (hLG : EtcdServer.LeaseGrant.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (S : IProp GF) (h : srvGrantsLeases E ρ)
    (hlm : ρ.rd.kv.lm ≠ .revocable) (on : Bool) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      lease.srvInv s E .mono ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthAt s E ∗ □ (|==> idCred ρ.ids 1) ∗
      □ (S -∗ srvLeadTimeReader s ∗ E.RD ∗ (srvLeadTimeReader s ∗ E.RD -∗ S)) ⊢
      lessorGrantOkLM ρ.kv.au s E ρ S := by
  iintro ⟨#Hpkg, #Hli, #Hq, #Hrd, #Hau, #Hcred, #HS⟩
  ihave #HL := lessorGrantOkLive_of_server hLG s E ρ γr S h (fun _ => True)
      (fun _ _ hr => absurd hr hlm) $$ []
  · iframe #
  unfold lessorGrantOkLM
  iapply lessorGrantOkGM_mono ρ.kv.au s E ρ S (grantLiveG E) _ (fun _ => True) (fun _ => True) (fun _ h => h)
  iframe HL
  iintro !> %m %id Hg
  iunfold grantLiveG at Hg
  icases Hg with ⟨%i, %l, #Hgr, -⟩
  ihave ⟨%j, -, #Hgj⟩ := lease.srvInv_grantedAt s E i id l $$ [$Hli $Hgr]
  iexists j; iexact Hgj

end proof

end v3rpc
end EtcdGrove
end Perennial
