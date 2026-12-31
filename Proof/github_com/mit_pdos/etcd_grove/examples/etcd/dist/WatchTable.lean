/- Lean-first (no Rocq counterpart).

# A client of the service table is a watcher (#92 watchdist S3, 2026-12-10)

`watchClientAt cl w eps (tableWEnv Γ eps t V0) Γ` (`WatchClientDist.lean`), with the stand-in tag `auth.modeTag t .off`
and `eps ≠ []`, makes `New`'s `Watcher` a client watcher without the firing capability
(`client.isClientWatcherR`), at the table environment with `New`'s connection: what `watcher.Watch.spec` at `tbl = true` and
`watcher.RequestProgress.spec` take, so that `Watch_dist` and `RequestProgress_dist` are theorems
(`WatchDist.lean`).

* `tbl_watch_stream`: an endpoint serving a member of `Γ` (`callerAddrAt`) registers the `Watch` stream with the
  client's one-way specification (`watchSpecW`): its table's entry (`etcdWatchSvc Γ.kv mid` with auth off,
  `authon.etcdWatchSvcOn Γ mid` with auth on) through `isGrpcStreamMd_of_addr`, weakened by `isGrpcStreamMd_mono`
  (a create's bound is `0` or one the table facts hold of, `watchUpW`; each response's facts meet `wLawsAt` at `Γ.kv`,
  `watchSrvAtV_lawsAt`/`watchSrvAtVOn_lawsAt`, and its principal binding is the table facts', `V.T.bnd`; #98 WatchOn
  W3, 2026-12-19: the facts of any table environment, `tblWLaws`).
* `tblWEnv_conn` (`tableWEnv_conn` at `tableWEnv`): `watchConnFacts` at every connection to the endpoints, from the
  packages' facts, `membersAt`, the stand-in tag (`rowSrc`) and the table facts' laws (`tblWLaws`).
* `watchClientAt_watcherRT` (`watchClientAt_watcherR` at `tableWEnv`): `isNewClient_watcherR_of` at it.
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

/-- **What a table client's facts (`V.T`) must be of the view at an address `a` serving member `mid`** (persistent;
#98 WatchOn W3, 2026-12-19): the entry's server facts give `V.T.srv a`, `V.T.up`'s bounds are
the entry's create content (`0` with auth off, `watchUpV`; published at `mid`'s auth store with auth on,
`watchUpVOn`), and the entry's principal binding (none with auth off; `infoBindV` with auth on) gives `V.T.bnd`. -/
def tblWLawsAt (V : WEnv GF) (Γ : DistView) (a : GoString) (mid : w64) : IProp GF :=
  iprop((□ ∀ (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF),
      (if Γ.auth then authon.watchSrvAtVOn Γ mid R W else watchSrvAtV Γ.kv mid R W) -∗ V.T.srv a R) ∗
    (□ ∀ b : Nat, V.T.up b ==∗
      (if Γ.auth then iprop(□ auth.authPubLbM (.on (Γ.au mid)) b) else iprop(⌜b = 0⌝))) ∗
    (□ ∀ (tok : Option GoString) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
      (if Γ.auth then authon.infoBindV Γ.cl tok info else iprop(True)) -∗ V.T.bnd tok info))

instance tblWLawsAt_persistent (V : WEnv GF) (Γ : DistView) (a : GoString) (mid : w64) :
    Persistent (tblWLawsAt V Γ a mid) := by
  unfold tblWLawsAt; infer_instance

/-- `tblWLawsAt` at every member of the view any address of the members serves. -/
def tblWLaws [π : NetProtoGS] (V : WEnv GF) (Γ : DistView) : IProp GF :=
  iprop(□ ∀ (a : GoString) (mid : w64), ⌜a ∈ V.addrs⌝ -∗ callerAddrAt (Gg := hG.goose_globalGS) a Γ mid -∗
    tblWLawsAt V Γ a mid)

instance tblWLaws_persistent [π : NetProtoGS] (V : WEnv GF) (Γ : DistView) :
    Persistent (tblWLaws V Γ) := by
  unfold tblWLaws; infer_instance

/-- **The endpoints with the table facts' laws at the member each serves** (persistent; #98 WatchOn W4 (b)): what
the `Watch` stream's registrations are built from. Each endpoint's member is the one its own address fact names (an
auth-on client's table facts carry its floor there, `authd.tblOn`), so no two facts of one address need agree. -/
def tblMembers [π : NetProtoGS] (V : WEnv GF) (Γ : DistView) (eps : List GoString) : IProp GF :=
  iprop([∗list] a ∈ eps, ∃ mid : w64, callerAddrAt (Gg := hG.goose_globalGS) a Γ mid ∗ tblWLawsAt V Γ a mid)

instance tblMembers_persistent [π : NetProtoGS] (V : WEnv GF) (Γ : DistView) (eps : List GoString) :
    Persistent (tblMembers V Γ eps) := by
  unfold tblMembers; infer_instance

/-- `tblWLaws` at every endpoint of `membersAt`. -/
theorem tblMembers_of [π : NetProtoGS] (V : WEnv GF) (Γ : DistView) (eps : List GoString)
    (hs : ∀ a ∈ eps, a ∈ V.addrs) :
    membersAt (Gg := hG.goose_globalGS) eps Γ ∗ tblWLaws V Γ ⊢ tblMembers V Γ eps := by
  iintro ⟨#Hm, #HT⟩
  unfold membersAt tblMembers
  iapply (BigSepL.bigSepL_impl (PROP := IProp GF)) $$ Hm
  iintro !> %k %x %hk ⟨%mid, #Ha⟩
  have hx : x ∈ eps := List.mem_of_getElem? hk
  iunfold tblWLaws at HT
  ihave #Hl := HT $$ %x %mid %(hs x hx) Ha
  iexists mid
  iframe Ha Hl

/-- `tblZero`'s facts hold of every view. -/
theorem tblWLaws_zero [π : NetProtoGS] (V : WEnv GF) (Γ : DistView) (hT : V.T = tblZero) :
    ⊢ tblWLaws V Γ := by
  unfold tblWLaws tblWLawsAt
  rw [hT]
  simp only [tblZero]
  iintro !> %a %mid %_ha -
  isplitr
  · iintro !> %R %W -
    itrivial
  isplitr
  · iintro !> %b %hb
    subst hb
    cases hauth : Γ.auth
    · simp only [Bool.false_eq_true, ↓reduceIte]
      imodintro
      ipureintro; simp
    · simp only [↓reduceIte]
      imod (authPubLbM_zero (GF := GF) (auth.AuthMode.on (Γ.au mid))) with #H0
      imodintro
      iexact H0
  iintro !> %tok %info -
  itrivial

/-- A table client's request content (a create's bound `0` or one of `V.T.up`) is the auth-off entry's. -/
theorem watchUpW_V (V : WEnv GF) (htbl : V.tbl = true) :
    (□ ∀ b : Nat, V.T.up b ==∗ ⌜b = 0⌝) ⊢
      (□ ∀ (i : Nat) (m : v3rpc.WatchReqM), watchUpW V i m ==∗ watchUpV i m : IProp GF) := by
  iintro #Hu
  iintro !> %i %m H
  unfold watchUpW watchUpV
  cases m with
  | create c =>
    try dsimp only
    icases H with ⟨%Hok, -, #Hb⟩
    ihave Hb' := Hb $$ %htbl
    icases Hb' with (%Hz | Hup)
    · imodintro
      ipureintro
      exact ⟨Hok, Hz⟩
    · imod Hu $$ Hup with %Hz
      imodintro
      ipureintro
      exact ⟨Hok, Hz⟩
  | _ =>
    try dsimp only
    icases H with ⟨%Hok, -⟩
    imodintro
    ipureintro
    exact ⟨Hok, trivial⟩

/-- A table client's request content is the auth-on entry's (the bound `0`, published at any auth store, or one of
`V.T.up`, published at the member's). -/
theorem watchUpW_VOn (V : WEnv GF) (htbl : V.tbl = true) (Γ : DistView) (mid : w64) :
    (□ ∀ b : Nat, V.T.up b ==∗ □ auth.authPubLbM (.on (Γ.au mid)) b) ⊢
      (□ ∀ (i : Nat) (m : v3rpc.WatchReqM), watchUpW V i m ==∗ authon.watchUpVOn Γ mid i m : IProp GF) := by
  iintro #Hu
  iintro !> %i %m H
  unfold watchUpW authon.watchUpVOn
  cases m with
  | create c =>
    try dsimp only
    icases H with ⟨%Hok, -, #Hb⟩
    ihave Hb' := Hb $$ %htbl
    icases Hb' with (%Hz | Hup)
    · rw [Hz]
      imod (authPubLbM_zero (GF := GF) (auth.AuthMode.on (Γ.au mid))) with #H0
      imodintro
      isplitr
      · ipureintro; exact Hok
      imodintro
      iexact H0
    · imod Hu $$ Hup with #H1
      imodintro
      isplitr
      · ipureintro; exact Hok
      iexact H1
  | _ =>
    try dsimp only
    icases H with ⟨%Hok, -⟩
    imodintro
    isplitr
    · ipureintro; exact Hok
    itrivial

/-- **A response of the table's entry is one the client reads** (auth off): the member's content at the TLS fact
`True` is one at `bindTls` (`watchDnT_bindTls`), which binds what `V.T.bnd` does. -/
theorem watchSpecW_of_V (V : WEnv GF) (htbl : V.tbl = true) (Γ : DistView) (hk : V.kv = Γ.kv) (a : GoString)
    (mid : w64) :
    (□ ∀ (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF), watchSrvAtV Γ.kv mid R W -∗ V.T.srv a R) ∗
      (□ ∀ (tok : Option GoString) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
        iprop(True) -∗ V.T.bnd tok info) ⊢
      (□ ∀ (md : GrpcMd) (γs : StreamNames) (Dn : Nat → v3rpc.WatchRespM → IProp GF),
        etcdWatchSpecV Γ.kv mid md γs Dn -∗ watchSpecW V a md γs Dn : IProp GF) := by
  iintro ⟨#Hsv, #Hbn⟩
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
  isplitr
  · iintro !> -
    iapply Hsv $$ Hw
  have hB : V.bindOf R (auth.mdTokenOf md) = V.T.bnd (auth.mdTokenOf md) := by
    unfold WEnv.bindOf; rw [if_pos htbl]
  rw [hB]
  iapply (watchDnT_bindTls (fun _ => iprop(True)) γs R W (auth.mdTokenOf md) (V.T.bnd (auth.mdTokenOf md)) j m)
  iframe Hd
  iintro !> %info -
  iapply Hbn
  all_goals itrivial

/-- **A response of the table's entry is one the client reads** (auth on: the entry's principal binding, which binds
what `V.T.bnd` does). -/
theorem watchSpecW_of_VOn (V : WEnv GF) (htbl : V.tbl = true) (Γ : DistView) (hk : V.kv = Γ.kv) (a : GoString)
    (mid : w64) :
    (□ ∀ (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF), authon.watchSrvAtVOn Γ mid R W -∗ V.T.srv a R) ∗
      (□ ∀ (tok : Option GoString) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
        authon.infoBindV Γ.cl tok info -∗ V.T.bnd tok info) ⊢
      (□ ∀ (md : GrpcMd) (γs : StreamNames) (Dn : Nat → v3rpc.WatchRespM → IProp GF),
        authon.etcdWatchSpecVOn Γ mid md γs Dn -∗ watchSpecW V a md γs Dn : IProp GF) := by
  iintro ⟨#Hsv, #Hbn⟩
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
  isplitr
  · iintro !> -
    iapply Hsv $$ Hw
  have hB : V.bindOf R (auth.mdTokenOf md) = V.T.bnd (auth.mdTokenOf md) := by
    unfold WEnv.bindOf; rw [if_pos htbl]
  rw [hB]
  iapply (watchDnB_mono (fun info => authon.infoBindV Γ.cl (auth.mdTokenOf md) info) (V.T.bnd (auth.mdTokenOf md))
    γs R W j m)
  iframe Hd
  iintro !> %info Hi
  iapply Hbn $$ Hi

/-- **An endpoint serving a member of the view registers the `Watch` stream the client reads** (either auth mode),
given the table client's facts (`tblWLaws`). -/
theorem tbl_watch_stream [π : NetProtoGS] (V : WEnv GF) (htbl : V.tbl = true) (Γ : DistView) (hk : V.kv = Γ.kv)
    (a : GoString) :
    (∃ mid : w64, callerAddrAt (Gg := hG.goose_globalGS) a Γ mid ∗ tblWLawsAt V Γ a mid) ⊢
      isGrpcStreamMd (Req := v3rpc.pbWatchRequestU) (Rep := v3rpc.pbWatchResponseU) a
        go!"/etcdserverpb.Watch/Watch" (watchUpW V) (watchSpecW V a) := by
  iintro ⟨%mid, #Ha, #HT⟩
  iunfold tblWLawsAt at HT
  icases HT with ⟨#Hsv, #Hup, #Hbn⟩
  iunfold callerAddrAt at Ha
  icases Ha with ⟨%σ, %Svc, #Ha, %hentry, -⟩
  cases hauth : Γ.auth
  · irevert Hsv Hup Hbn
    simp only [hauth, Bool.false_eq_true, ↓reduceIte]
    iintro #Hsv #Hup #Hbn
    ihave #Hs := isGrpcStreamMd_of_addr (Req := v3rpc.pbWatchRequestU) (Rep := v3rpc.pbWatchResponseU) (σ := σ)
      a go!"/etcdserverpb.Watch/Watch" Svc watchUpV (etcdWatchDnV Γ.kv mid) (etcdWatchSpecV Γ.kv mid)
      (hentry.ne (etcdSvc_watch_off Γ mid hauth) (by decide)) $$ [Ha]
    · iframe Ha
      iapply etcdWatchSpecV_own
    iapply (isGrpcStreamMd_mono (Req := v3rpc.pbWatchRequestU) (Rep := v3rpc.pbWatchResponseU) a _
      watchUpV (watchUpW V) (etcdWatchSpecV Γ.kv mid) (watchSpecW V a))
    isplitr
    · iapply watchUpW_V V htbl $$ Hup
    isplitr
    · iapply watchSpecW_of_V V htbl Γ hk a mid
      iframe Hsv Hbn
    iexact Hs
  · irevert Hsv Hup Hbn
    simp only [hauth, ↓reduceIte]
    iintro #Hsv #Hup #Hbn
    ihave #Hs := isGrpcStreamMd_of_addr (Req := v3rpc.pbWatchRequestU) (Rep := v3rpc.pbWatchResponseU) (σ := σ)
      a go!"/etcdserverpb.Watch/Watch" Svc (authon.watchUpVOn Γ mid) (authon.etcdWatchDnVOn Γ mid)
      (authon.etcdWatchSpecVOn Γ mid) (hentry.ne (etcdSvc_watch_on Γ mid hauth) (by decide)) $$ [Ha]
    · iframe Ha
      iapply authon.etcdWatchSpecVOn_own
    iapply (isGrpcStreamMd_mono (Req := v3rpc.pbWatchRequestU) (Rep := v3rpc.pbWatchResponseU) a _
      (authon.watchUpVOn Γ mid) (watchUpW V) (authon.etcdWatchSpecVOn Γ mid) (watchSpecW V a))
    isplitr
    · iapply watchUpW_VOn V htbl Γ mid $$ Hup
    isplitr
    · iapply watchSpecW_of_VOn V htbl Γ hk a mid
      iframe Hsv Hbn
    iexact Hs

/-- **Every endpoint registers the `Watch` stream the client reads.** -/
theorem tbl_watch_streams [π : NetProtoGS] (V : WEnv GF) (htbl : V.tbl = true) (Γ : DistView) (hk : V.kv = Γ.kv) :
    ∀ eps : List GoString, tblMembers V Γ eps ⊢
      isGrpcStreamsMd (Req := v3rpc.pbWatchRequestU) (Rep := v3rpc.pbWatchResponseU) eps
        go!"/etcdserverpb.Watch/Watch" (fun _ => watchUpW V) (fun a md => watchSpecW V a md)
  | [] => by
    iintro -
    simp only [isGrpcStreamsMd]
    itrivial
  | [a] => by
    unfold tblMembers
    simp only [isGrpcStreamsMd]
    iintro Hm
    icases (BigSepL.bigSepL_cons).1 $$ Hm with ⟨#Ha, -⟩
    iapply tbl_watch_stream V htbl Γ hk a $$ Ha
  | a :: b :: rest => by
    have ih := tbl_watch_streams V htbl Γ hk (b :: rest)
    unfold tblMembers at ih ⊢
    simp only [isGrpcStreamsMd]
    iintro Hm
    icases (BigSepL.bigSepL_cons).1 $$ Hm with ⟨#Ha, #Hr⟩
    isplitl []
    · iapply tbl_watch_stream V htbl Γ hk a $$ Ha
    iapply ih $$ Hr

/-- **A table client's facts at every connection to the endpoints** (`watchConnFacts`, one-way, no `fireCap`), for
any table environment `V` over the endpoints (#98 WatchOn W3: until then `tableWEnv`'s only): the packages', the
`Watch` stream at each endpoint (`tbl_watch_streams`, given the table facts' laws `tblWLaws`), the stand-in tag
(`rowSrc`), the prefix and a member (`eps ≠ []`). -/
theorem tblWEnv_conn [π : NetProtoGS]
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (Γ : DistView) (eps : List GoString) (V : WEnv GF) (htbl : V.tbl = true) (hk : V.kv = Γ.kv)
    (hA : V.addrs = eps) (hp : V.pfx ≠ []) (hne : eps ≠ []) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.context ∗ tblMembers V Γ eps ∗
      auth.modeTag (V.mem 0).2.tag auth.AuthMode.off ⊢
    □ ∀ (conn : Loc) (ics : List GoFunc), etcdWatchConn (GF := GF) conn eps ics -∗
      watchConnFacts { V with conn := conn, ics := ics } := by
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
  have ha : WEnv.addrs (GF := GF) { V with conn := conn, ics := ics } = eps := hA
  have hTe : tblMembers (GF := GF) { V with conn := conn, ics := ics } Γ eps = tblMembers V Γ eps := rfl
  ihave #HT' : iprop(tblMembers (GF := GF) { V with conn := conn, ics := ics } Γ eps) $$ []
  · rw [hTe]; iexact Hms
  ihave #Hst := tbl_watch_streams { V with conn := conn, ics := ics } htbl Γ hk eps $$ HT'
  unfold watchConnFacts
  rw [ha]
  iframe Hc Hst H2 Heof H8 H9 H10
  isplitl []
  · unfold watchEpLaws rowSrc
    have htag : (({ V with conn := conn, ics := ics } : WEnv GF).mem 0).2.tag = (V.mem 0).2.tag := rfl
    rw [htag]
    iintro !> -
    iexact Ht
  ipureintro
  refine ⟨hp, ?_⟩
  show 0 < V.nm
  have : V.addrs.length = V.nm := by unfold WEnv.addrs; simp
  rw [← this, hA]
  cases eps with
  | nil => exact absurd rfl hne
  | cons _ _ => exact Nat.succ_pos _

/-- **`tableWEnv`'s facts at every connection to the endpoints** (`tblWEnv_conn` at `tblZero`). -/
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
  ihave #HT := tblWLaws_zero (tableWEnv Γ eps t V0) Γ rfl
  ihave #HM := tblMembers_of (tableWEnv Γ eps t V0) Γ eps (fun a h => by rw [tableWEnv_addrs]; exact h)
    $$ [Hms HT]
  · iframe Hms HT
  iapply (tblWEnv_conn wp_ErrAny Γ eps (tableWEnv Γ eps t V0) rfl rfl (tableWEnv_addrs Γ eps t V0)
    (by simp [tableWEnv]) hne)
  rw [show ((tableWEnv (GF := GF) Γ eps t V0).mem 0).2.tag = t from rfl]
  iframe P1 P2 P3 HM Ht

/-- **`New`'s `Watcher`, a client of the table, is a client watcher without the firing capability**
(`isNewClient_watcherR_of` at `tblWEnv_conn`), at any table environment over the endpoints with `New`'s connection
(#98 WatchOn W3: until then `tableWEnv`'s only, `watchClientAt_watcherR`). -/
theorem watchClientAt_watcherRT [π : NetProtoGS]
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (cl w : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView) (htbl : V.tbl = true) (hk : V.kv = Γ.kv)
    (hA : V.addrs = eps) (hp : V.pfx ≠ []) (hne : eps ≠ []) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.context ∗ watchClientAt cl w eps V Γ ∗
      auth.modeTag (V.mem 0).2.tag auth.AuthMode.off ∗ tblMembers V Γ eps ⊢
    ∃ (conn wc lg : Loc) (ics : List GoFunc),
      isClientWatcherR { V with conn := conn, ics := ics, wc := wc, lg := lg } w := by
  iintro ⟨#P1, #P2, #P3, #Hwc, #Ht, #HT⟩
  iunfold watchClientAt at Hwc
  icases Hwc with ⟨#Hnc, -, #Hwf, -⟩
  ihave #Hf := tblWEnv_conn wp_ErrAny Γ eps V htbl hk hA hp hne $$ [P1 P2 P3 HT Ht]
  · iframe #
  ihave ⟨%w', %conn, %wc, %lg, %ics, #Hwf', #HwR⟩ :=
    isNewClient_watcherR_of cl eps V hA $$ [Hnc Hf]
  · iframe #
  icombine Hwf Hwf' gives %Hw
  have hw : w = w' := by
    simp only [GoInterface.ok.injEq, watcherIfaceOf] at Hw
    injection Hw with _ Hw
    exact go.intoVal_inj Hw
  subst hw
  iexists conn, wc, lg, ics
  iexact HwR

/-- **`New`'s `Watcher`, a client of the table, is a client watcher without the firing capability**
(`watchClientAt_watcherRT` at `tableWEnv`), at the table environment with `New`'s connection. -/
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
  ihave #HT := tblWLaws_zero (tableWEnv Γ eps t V0) Γ rfl
  ihave #Hwc' := Hwc
  iunfold watchClientAt at Hwc'
  icases Hwc' with ⟨-, -, -, #Hms⟩
  ihave #HM := tblMembers_of (tableWEnv Γ eps t V0) Γ eps (fun a h => by rw [tableWEnv_addrs]; exact h)
    $$ [Hms HT]
  · iframe Hms HT
  iapply (watchClientAt_watcherRT wp_ErrAny cl w eps (tableWEnv Γ eps t V0) Γ rfl rfl
    (tableWEnv_addrs Γ eps t V0) (by simp [tableWEnv]) hne)
  rw [show ((tableWEnv (GF := GF) Γ eps t V0).mem 0).2.tag = t from rfl]
  iframe P1 P2 P3 Hwc Ht HM

end table

end etcd_dist
end EtcdGrove
end Perennial
