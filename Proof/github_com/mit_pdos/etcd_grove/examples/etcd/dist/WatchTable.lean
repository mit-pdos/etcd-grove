/- Lean-first (no Rocq counterpart).

# A client of the service table is a watcher (#92 watchdist S3, 2026-12-10)

`watchClientAt cl w eps (tableWEnv Γ eps t V0) Γ` (`WatchClientDist.lean`), with the stand-in tag `auth.modeTag t .off`
and `eps ≠ []`, makes `New`'s `Watcher` a client watcher without the firing capability
(`client.isClientWatcherR`), at the table environment with `New`'s connection: what `watcher.Watch.spec` at `tbl = true` and
`watcher.RequestProgress.spec` take, so that `Watch_dist` and `RequestProgress_dist` are theorems
(`WatchDist.lean`).

* `tbl_watch_stream`: an endpoint serving a member of `Γ` (`etcdAddrAt`) registers the `Watch` stream with the
  client's one-way specification (`watchSpecW`): its table's entry (`etcdWatchSvc Γ.kv mid` with auth off,
  `authon.etcdWatchSvcOn Γ mid` with auth on) through `isGrpcStreamMd_of_addr`, weakened by `isGrpcStreamMd_mono`
  (a create's bound is `0` through a table, `watchUpW`; each response's facts meet `wLawsAt` at `Γ.kv`,
  `watchSrvAtV_lawsAt`/`watchSrvAtVOn_lawsAt`, at the TLS fact `True`, `watchDnT_true`).
* `tableWEnv_conn`: `watchConnFacts` at every connection to the endpoints, from the packages' facts, `membersAt`
  and the stand-in tag (`rowSrc`).
* `watchClientAt_watcherR`: `isNewClient_watcherR_of` at it.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.WatchClientDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.WatchLawsAtV
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeOffWatch
public import Proof.go_etcd_io.etcd.client.v3.ErrorsNewOk
public import Proof.go_etcd_io.etcd.server.v3.auth.WhyDefs
public import Spec.context.ErrAny

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net client

section table
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- An auth-off table's `Watch` entry is `etcdWatchSvc`'s. -/
theorem etcdSvc_watch_off (Γ : DistView) (mid : w64) (hauth : Γ.auth = false) :
    etcdSvc (GF := GF) Γ mid go!"/etcdserverpb.Watch/Watch" =
      some (.stream ⟨watchReqWire, watchRespWire, watchUpV, etcdWatchDnV Γ.kv mid, etcdWatchSpecV Γ.kv mid⟩) := by
  unfold etcdSvc etcdKvSvc etcdKvSvcW etcdLeaseSvc etcdWatchSvc
  simp (config := { decide := true }) [hauth]

/-- An auth-on table's `Watch` entry is `etcdWatchSvcOn`'s. -/
theorem etcdSvc_watch_on (Γ : DistView) (mid : w64) (hauth : Γ.auth = true) :
    etcdSvc (GF := GF) Γ mid go!"/etcdserverpb.Watch/Watch" =
      some (.stream ⟨watchReqWire, watchRespWire, authon.watchUpVOn Γ mid, authon.etcdWatchDnVOn Γ mid,
        authon.etcdWatchSpecVOn Γ mid⟩) := by
  unfold etcdSvc etcdSvcOn authon.etcdWatchSvcOn
  simp (config := { decide := true }) [hauth]

/-- A table client's request content (a create's bound `0`) is the auth-off entry's. -/
theorem watchUpW_V (V : WEnv GF) (htbl : V.tbl = true) :
    ⊢ (□ ∀ (i : Nat) (m : v3rpc.WatchReqM), watchUpW V i m ==∗ watchUpV i m : IProp GF) := by
  iintro !> %i %m H
  unfold watchUpW watchUpV
  cases m with
  | create c =>
    try dsimp only
    icases H with ⟨%Hok, -, %Hb⟩
    imodintro
    ipureintro
    exact ⟨Hok, Hb htbl⟩
  | _ =>
    try dsimp only
    icases H with ⟨%Hok, -⟩
    imodintro
    ipureintro
    exact ⟨Hok, trivial⟩

/-- A table client's request content is the auth-on entry's (the bound `0`, published at any auth store). -/
theorem watchUpW_VOn (V : WEnv GF) (htbl : V.tbl = true) (Γ : DistView) (mid : w64) :
    ⊢ (□ ∀ (i : Nat) (m : v3rpc.WatchReqM), watchUpW V i m ==∗ authon.watchUpVOn Γ mid i m : IProp GF) := by
  iintro !> %i %m H
  unfold watchUpW authon.watchUpVOn
  cases m with
  | create c =>
    try dsimp only
    icases H with ⟨%Hok, -, %Hb⟩
    rw [Hb htbl]
    imod (authPubLbM_zero (GF := GF) (auth.AuthMode.on (Γ.au mid))) with #H0
    imodintro
    isplitr
    · ipureintro; exact Hok
    imodintro
    iexact H0
  | _ =>
    try dsimp only
    icases H with ⟨%Hok, -⟩
    imodintro
    isplitr
    · ipureintro; exact Hok
    itrivial

/-- **A response of the table's entry is one the client reads** (auth off). -/
theorem watchSpecW_of_V (V : WEnv GF) (htbl : V.tbl = true) (Γ : DistView) (hk : V.kv = Γ.kv) (a : GoString)
    (mid : w64) :
    ⊢ (□ ∀ (md : GrpcMd) (γs : StreamNames) (Dn : Nat → v3rpc.WatchRespM → IProp GF),
      etcdWatchSpecV Γ.kv mid md γs Dn -∗ watchSpecW V a md γs Dn : IProp GF) := by
  iintro !> %md %γs %Dn #HS
  iunfold etcdWatchSpecV at HS
  iintro !> %j %m HD
  ihave H := HS $$ HD
  iunfold etcdWatchDnV at H
  icases H with ⟨%R, %W, #Hw, Hd⟩
  unfold watchDnW
  iexists R, W
  isplitr
  · rw [hk]; iapply watchSrvAtV_lawsAt $$ Hw
  isplitr
  · ipureintro; intro h; rw [htbl] at h; cases h
  unfold WEnv.tlsOf
  rw [if_pos htbl]
  iexact Hd

/-- **A response at a principal binding `B` is one at the trivial TLS fact** (#98 client axioms, 2026-12-19:
the auth-on entry's content is `v3rpc.watchDnB` since lean's `infoBindV` change): with `T := True` the binding
`infoBoundT` holds of any principal, so the create's check carries over with its binding dropped. -/
theorem watchDnB_true (B : go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF) (γs : StreamNames)
    (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF) (tok : Option GoString) (j : Nat) (m : v3rpc.WatchRespM) :
    v3rpc.watchDnB B γs R W j m ⊢ v3rpc.watchDnT (fun _ => iprop(True)) γs R W tok j m := by
  unfold v3rpc.watchDnB v3rpc.watchDnT
  iintro ⟨%r, %hr, Haux, %hh, Hout⟩
  iexists r
  isplitr
  · ipureintro; exact hr
  iframe Haux
  isplitr
  · ipureintro; exact hh
  icases Hout with (⟨%hsrc, Hc, Haf⟩ | Hmv)
  · ileft
    isplitr
    · ipureintro; exact hsrc
    iframe Haf
    unfold v3rpc.ctrlOkB v3rpc.ctrlOkT
    icases Hc with ⟨%i, %req, Hup, %hans, Hw, Hat⟩
    iexists i, req
    iframe Hup Hat
    isplitr
    · ipureintro; exact hans
    unfold v3rpc.ctrlWatcherB v3rpc.ctrlWatcherT
    cases req with
    | create c =>
      by_cases hc : m.canceled = true
      · simp only [hc, ↓reduceIte]; itrivial
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        icases Hw with ⟨%ri, %hrg', Hreg, Hid, Hpk, Hsent, Hlo, Ha⟩
        iexists ri
        iframe Hreg Hid Hpk Hsent Hlo
        isplitr
        · ipureintro; exact hrg'
        unfold v3rpc.watchAuthedB v3rpc.watchAuthedT
        icases Ha with ⟨%M, %info, #Htag, Hcl, -⟩
        iexists M, info
        iframe Htag Hcl
        iintro !> -
        unfold v3rpc.infoBoundT
        iright; iright; itrivial
    | cancel _ => itrivial
    | progress => itrivial
    | other => itrivial
  · iright; iexact Hmv

/-- **A response of the table's entry is one the client reads** (auth on: the member's TLS fact dropped). -/
theorem watchSpecW_of_VOn (V : WEnv GF) (htbl : V.tbl = true) (Γ : DistView) (hk : V.kv = Γ.kv) (a : GoString)
    (mid : w64) :
    ⊢ (□ ∀ (md : GrpcMd) (γs : StreamNames) (Dn : Nat → v3rpc.WatchRespM → IProp GF),
      authon.etcdWatchSpecVOn Γ mid md γs Dn -∗ watchSpecW V a md γs Dn : IProp GF) := by
  iintro !> %md %γs %Dn #HS
  iunfold authon.etcdWatchSpecVOn at HS
  iintro !> %j %m HD
  ihave H := HS $$ HD
  iunfold authon.etcdWatchDnVOn at H
  icases H with ⟨%R, %W, %tls, #Hw, -, Hd⟩
  unfold watchDnW
  iexists R, W
  isplitr
  · rw [hk]; iapply watchSrvAtVOn_lawsAt $$ Hw
  isplitr
  · ipureintro; intro h; rw [htbl] at h; cases h
  unfold WEnv.tlsOf
  rw [if_pos htbl]
  iapply (watchDnB_true _ γs R W (auth.mdTokenOf md) j m) $$ Hd

/-- **An endpoint serving a member of the view registers the `Watch` stream the client reads** (either auth mode). -/
theorem tbl_watch_stream [π : NetProtoGS] (V : WEnv GF) (htbl : V.tbl = true) (Γ : DistView) (hk : V.kv = Γ.kv)
    (a : GoString) :
    (∃ mid : w64, etcdAddrAt (Gg := hG.goose_globalGS) a Γ mid) ⊢
      isGrpcStreamMd (Req := v3rpc.pbWatchRequest) (Rep := v3rpc.pbWatchResponse) a
        go!"/etcdserverpb.Watch/Watch" (watchUpW V) (watchSpecW V a) := by
  iintro ⟨%mid, #Ha⟩
  iunfold etcdAddrAt at Ha
  icases Ha with ⟨%σ, #Ha⟩
  cases hauth : Γ.auth
  · ihave #Hs := isGrpcStreamMd_of_addr (Req := v3rpc.pbWatchRequest) (Rep := v3rpc.pbWatchResponse) (σ := σ)
      a go!"/etcdserverpb.Watch/Watch" (etcdSvc Γ mid) watchUpV (etcdWatchDnV Γ.kv mid) (etcdWatchSpecV Γ.kv mid)
      (etcdSvc_watch_off Γ mid hauth) $$ [Ha]
    · iframe Ha
      iapply etcdWatchSpecV_own
    iapply (isGrpcStreamMd_mono (Req := v3rpc.pbWatchRequest) (Rep := v3rpc.pbWatchResponse) a _
      watchUpV (watchUpW V) (etcdWatchSpecV Γ.kv mid) (watchSpecW V a))
    isplitr
    · iapply watchUpW_V V htbl
    isplitr
    · iapply watchSpecW_of_V V htbl Γ hk a mid
    iexact Hs
  · ihave #Hs := isGrpcStreamMd_of_addr (Req := v3rpc.pbWatchRequest) (Rep := v3rpc.pbWatchResponse) (σ := σ)
      a go!"/etcdserverpb.Watch/Watch" (etcdSvc Γ mid) (authon.watchUpVOn Γ mid) (authon.etcdWatchDnVOn Γ mid)
      (authon.etcdWatchSpecVOn Γ mid) (etcdSvc_watch_on Γ mid hauth) $$ [Ha]
    · iframe Ha
      iapply authon.etcdWatchSpecVOn_own
    iapply (isGrpcStreamMd_mono (Req := v3rpc.pbWatchRequest) (Rep := v3rpc.pbWatchResponse) a _
      (authon.watchUpVOn Γ mid) (watchUpW V) (authon.etcdWatchSpecVOn Γ mid) (watchSpecW V a))
    isplitr
    · iapply watchUpW_VOn V htbl Γ mid
    isplitr
    · iapply watchSpecW_of_VOn V htbl Γ hk a mid
    iexact Hs

/-- **Every endpoint registers the `Watch` stream the client reads.** -/
theorem tbl_watch_streams [π : NetProtoGS] (V : WEnv GF) (htbl : V.tbl = true) (Γ : DistView) (hk : V.kv = Γ.kv) :
    ∀ eps : List GoString, membersAt (Gg := hG.goose_globalGS) eps Γ ⊢
      isGrpcStreamsMd (Req := v3rpc.pbWatchRequest) (Rep := v3rpc.pbWatchResponse) eps
        go!"/etcdserverpb.Watch/Watch" (fun _ => watchUpW V) (fun a md => watchSpecW V a md)
  | [] => by
    iintro -
    simp only [isGrpcStreamsMd]
    itrivial
  | [a] => by
    unfold membersAt
    simp only [isGrpcStreamsMd]
    refine (BigSepL.bigSepL_cons).1.trans ?_
    iintro ⟨#Ha, -⟩
    iapply tbl_watch_stream V htbl Γ hk a $$ Ha
  | a :: b :: rest => by
    have ih := tbl_watch_streams V htbl Γ hk (b :: rest)
    unfold membersAt at ih ⊢
    simp only [isGrpcStreamsMd]
    refine (BigSepL.bigSepL_cons).1.trans ?_
    iintro ⟨#Ha, #Hr⟩
    isplitl []
    · iapply tbl_watch_stream V htbl Γ hk a $$ Ha
    iapply ih $$ Hr

/-- **The table client's facts at every connection to the endpoints** (`watchConnFacts`, one-way, no `fireCap`): the
packages', the `Watch` stream at each endpoint (`tbl_watch_streams`), the stand-in tag (`rowSrc`), the prefix and a
member (`eps ≠ []`). -/
theorem tableWEnv_conn [π : NetProtoGS]
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (Γ : DistView) (eps : List GoString) (t : GName) (V0 : WEnv GF) (hne : eps ≠ []) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.context ∗ membersAt (Gg := hG.goose_globalGS) eps Γ ∗
      auth.modeTag t auth.AuthMode.off ⊢
    □ ∀ (conn : Loc) (ics : List GoFunc), etcdWatchConn (GF := GF) conn eps ics -∗
      watchConnFacts { tableWEnv Γ eps t V0 with conn := conn, ics := ics } := by
  iintro ⟨#P1, #P2, #P3, #Hms, #Ht⟩
  have hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty := Or.inr (by go_type_set)
  ihave #H8 := client.errorsNewOk_of (GF := GF) hAs
  ihave #H9 := client.ctxErrClientAllW_of wp_ErrAny hAs $$ P3
  ihave #H2 := watchDescOk_of_init $$ P2
  ihave #H10 := clientWatchVars_of_init $$ P1
  ihave #Heof : client.eofOk (GF := GF) $$ []
  · iapply (client.eofOk_of_init hAs)
    iPkgInit
  iintro !> %conn %ics #Hc
  ihave #Hst := tbl_watch_streams { tableWEnv Γ eps t V0 with conn := conn, ics := ics } rfl Γ rfl eps $$ Hms
  have ha : WEnv.addrs (GF := GF) { tableWEnv Γ eps t V0 with conn := conn, ics := ics } = eps :=
    tableWEnv_addrs Γ eps t V0
  unfold watchConnFacts
  rw [ha]
  iframe Hc Hst H2 Heof H8 H9 H10
  isplitl []
  · unfold watchEpLaws rowSrc
    have htag : (({ tableWEnv Γ eps t V0 with conn := conn, ics := ics } : WEnv GF).mem 0).2.tag = t := rfl
    rw [htag]
    iintro !> -
    iexact Ht
  ipureintro
  refine ⟨by simp [tableWEnv], ?_⟩
  show 0 < eps.length
  cases eps with
  | nil => exact absurd rfl hne
  | cons _ _ => exact Nat.succ_pos _

/-- **`New`'s `Watcher`, a client of the table, is a client watcher without the firing capability**
(`isNewClient_watcherR_of` at `tableWEnv_conn`), at the table environment with `New`'s connection. -/
theorem watchClientAt_watcherR [π : NetProtoGS]
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (cl w : Loc) (eps : List GoString) (t : GName) (V0 : WEnv GF) (Γ : DistView) (hne : eps ≠ []) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.context ∗ watchClientAt cl w eps (tableWEnv Γ eps t V0) Γ ∗
      auth.modeTag t auth.AuthMode.off ⊢
    ∃ (conn wc lg : Loc) (ics : List GoFunc),
      isClientWatcherR { tableWEnv Γ eps t V0 with conn := conn, ics := ics, wc := wc, lg := lg } w := by
  iintro ⟨#P1, #P2, #P3, #Hwc, #Ht⟩
  iunfold watchClientAt at Hwc
  icases Hwc with ⟨#Hnc, -, #Hwf, #Hms⟩
  ihave #Hf := tableWEnv_conn wp_ErrAny Γ eps t V0 hne $$ [P1 P2 P3 Hms Ht]
  · iframe #
  ihave ⟨%w', %conn, %wc, %lg, %ics, #Hwf', #HwR⟩ :=
    isNewClient_watcherR_of cl eps (tableWEnv Γ eps t V0) (tableWEnv_addrs Γ eps t V0) $$ [Hnc Hf]
  · iframe #
  icombine Hwf Hwf' gives %Hw
  have hw : w = w' := by
    simp only [GoInterface.ok.injEq, watcherIfaceOf] at Hw
    injection Hw with _ Hw
    exact go.intoVal_inj Hw
  subst hw
  iexists conn, wc, lg, ics
  iexact HwR

end table

end etcd_dist
end EtcdGrove
end Perennial
