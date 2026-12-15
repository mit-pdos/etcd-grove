/- Translate a Watch stream at its raw gRPC boundary. RecvMsg checks the
client's publication bound against the live server. SendMsg transfers the
create's authorization to the stable client-visible history. The stream's
ids, log, and event witnesses are unchanged. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnWatch
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthReadBridge

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.authon

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open authd

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem rawWatchStream_live {Req Rep : StreamMsg GF}
    (st : GoInterface) (γ : StreamNames) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (U U' : Nat → Req.M → IProp GF) (D D' : Nat → Rep.M → IProp GF) :
    srvRawStreamIs st γ Req Rep U D ci cd ∗
    (□ ∀ i m, U i m -∗ |NC={⊤}=> U' i m) ∗ (□ ∀ j m, D' j m ={⊤}=∗ D j m) ⊢
      srvRawStreamIs st γ Req Rep U' D' ci cd := by
  unfold srvRawStreamIs
  iintro ⟨⟨%si, %he, %hk, #Hr, #Hs, #Hctx⟩, #Hu, #Hd⟩
  iexists si
  isplitr
  · ipureintro; exact he
  isplitr
  · ipureintro; exact hk
  iframe Hctx
  isplitr
  · iintro !> %L %out !> %Φ Hpre HΦ
    iapply wp_ncfupd_post _ _ rfl
    iapply Hr $$ %L %out Hpre
    inext
    iintro %err Hout Hnc
    icases Hout with (⟨%herr, %m, Hrec, Hup, Htok⟩ | Hfail)
    · imod Hu $$ %L.length %m Hup Hnc with ⟨Hnc, Hup⟩
      imodintro; iframe Hnc
      iapply HΦ; ileft
      isplitr
      · ipureintro; exact herr
      iexists m; iframe Hrec Hup Htok
    · imodintro; iframe Hnc
      iapply HΦ; iright; iexact Hfail
  · iintro !> %L %l %m !> %Φ ⟨Htok, Hsend, Hdn⟩ HΦ
    imod Hd $$ %L.length %m Hdn with Hdn
    iapply Hs $$ %L %l %m [Htok Hsend Hdn] HΦ
    iframe Htok Hsend Hdn

theorem watchUp_live (Γ : DistView) (mid : w64) (γa : auth.AuthNames)
    (R : v3rpc.WSrv GF) (hM : R.E.authMode = .on γa) :
    floorLive (GF := GF) (Γ.au mid) Γ.kv γa ⊢
      □ ∀ i m, watchUpVOn Γ mid i m -∗ |NC={⊤}=> v3rpc.watchUp R i m := by
  unfold watchUpVOn v3rpc.watchUp
  iintro #Hl !> %i %m ⟨%hok, H⟩ Hnc
  cases m with
  | create c =>
    simp only [hM, auth.authPubLbM]
    imod memberFloor_watch (Γ.au mid) Γ.kv γa c.bound $$ [Hnc H] with ⟨Hnc, #Hpub⟩
    · iframe Hl Hnc; iexact H
    imodintro; iframe Hnc
    isplitr
    · ipureintro; exact hok
    iintro !>; iexact Hpub
  | cancel _ | progress | other =>
    imodintro; iframe Hnc
    isplitr
    · ipureintro; exact hok
    itrivial

/-- The additional token provenance needed by the current Watch entry.
The client receives a token witness at the member's persistent auth names. -/
def watchTokens (γa γ : auth.AuthNames) : IProp GF :=
  iprop(□ ∀ t u, auth.tokIssued γa t u ={⊤}=∗ auth.tokIssued γ t u)

instance watchTokens_persistent (γa γ : auth.AuthNames) :
    Persistent (watchTokens (GF := GF) γa γ) := by unfold watchTokens; infer_instance

theorem watchInfo_live (γa γ : auth.AuthNames) (T : IProp GF) [Persistent T]
    (tok : Option GoString) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) :
    watchTokens γa γ ∗ v3rpc.infoBoundT T (.on γa) tok info ⊢
      |={⊤}=> v3rpc.infoBoundT T (.on γ) tok info := by
  rw [infoBoundT_eq, infoBoundT_eq]
  unfold v3rpc.hdrBoundT watchTokens auth.tokOk
  iintro ⟨#Ht, (%he | (⟨%t, %he, #Hi⟩ | #HT))⟩
  · imodintro; ileft; ipureintro; exact he
  · imod Ht $$ %t %_ Hi with #Hi'
    imodintro; iright; ileft; iexists t; iframe Hi'; ipureintro; exact he
  · imodintro; iright; iright; iexact HT

theorem watchAuthed_live (γa γ : auth.AuthNames) (k : KVNames) (tag tag' : GName)
    (T : IProp GF) [Persistent T] (tok : Option GoString) (n : Nat) (key e : GoString) :
    readBridge γa γ k ∗ watchTokens γa γ ∗ auth.modeTag tag (.on γa) ∗ auth.modeTag tag' (.on γ) ∗
      v3rpc.watchAuthedT tag T tok n key e ⊢ |={⊤}=> v3rpc.watchAuthedT tag' T tok n key e := by
  unfold readBridge v3rpc.watchAuthedT
  iintro ⟨⟨-, #Hst, -⟩, #Ht, #Htag, #Hnew, %M, %info, #Htag', #Hcl, #Hb⟩
  ihave %hM := auth.modeTag_agree tag M (.on γa) $$ Htag' Htag
  subst M
  ihave ⟨%i, %st, #Hi, %hp⟩ := apply.watchClassFrom_on γa n info key e $$ Hcl
  imod Hst $$ %i %st Hi with #Hi'
  ihave #Hbi := Hb $$ %(rfl)
  imod watchInfo_live γa γ T tok info $$ [Ht Hbi] with #Hb'
  · iframe Ht Hbi
  imodintro; iexists (.on γ : auth.AuthMode), info; iframe Hnew
  isplitr
  · iunfold apply.watchClassFrom; iunfold apply.classResFrom
    simp only [apply.watchPerms]
    iapply BigSepL.bigSepL_singleton.2
    iexists i, st; iframe Hi'; ipureintro; exact hp
  · iintro !> %_; iexact Hb'

/-- Client-side description of this stream, using a fresh tag for the
stable auth mode. The actual server continues to use its own tag. -/
def watchViewSrv (R : v3rpc.WSrv GF) (γ : auth.AuthNames) (tag : GName) : v3rpc.WSrv GF :=
  { R with E := { R.E with authMode := .on γ, authOff := by intro h; cases h }, tag := tag }

theorem watchCtrl_live (γa γ : auth.AuthNames) (k : KVNames) (tag : GName)
    (r : v3rpc.WRun GF) (tok : Option GoString) (req : v3rpc.WatchReqM) (m : v3rpc.WatchRespM) :
    readBridge γa γ k ∗ watchTokens γa γ ∗ auth.modeTag r.srv.tag (.on γa) ∗ auth.modeTag tag (.on γ) ∗
      v3rpc.ctrlWatcherT srvTLSId r tok req m ⊢ |={⊤}=>
      v3rpc.ctrlWatcherT srvTLSId { r with srv := watchViewSrv r.srv γ tag } tok req m := by
  unfold v3rpc.ctrlWatcherT
  cases req with
  | create c =>
    by_cases hc : m.canceled = true
    · simp only [hc, ↓reduceIte]; iintro -; imodintro; itrivial
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    iintro ⟨#Hb, #Ht, #Htag, #Hnew, %i, %hrg, Hreg, Hid, Hpk, Hws, Hrev, #Hauth⟩
    imod watchAuthed_live γa γ k r.srv.tag tag (srvTLSId r.srv.s) tok c.bound c.key c.rangeEnd
        $$ [Hb Ht Htag Hnew Hauth] with #Hauth'
    · iframe Hb Ht Htag Hnew Hauth
    imodintro
    iexists i
    isplitr
    · ipureintro; exact hrg
    simp only [watchViewSrv]
    iframe Hreg Hid Hpk Hws Hrev Hauth'
  | cancel _ | progress | other => iintro -; imodintro; itrivial

theorem watchDn_live (Γ : DistView) (mid : w64) (γa : auth.AuthNames)
    (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF) (md : GrpcMd) (γs : StreamNames)
    (j : Nat) (m : v3rpc.WatchRespM) :
    readBridge γa (Γ.au mid) Γ.kv ∗ watchTokens γa (Γ.au mid) ∗
      memberWV (srvTLSId R.s) Γ mid ∗ watchSrvAtVOn (memberView Γ γa) mid R W ∗
      v3rpc.watchDn γs R W (auth.mdTokenOf md) j m ⊢ |={⊤}=> etcdWatchDnVOn Γ mid md γs j m := by
  rw [v3rpc.watchDn_eq]
  unfold v3rpc.watchDnT watchSrvAtVOn memberView
  iintro ⟨#Hb, #Ht, #Hm, ⟨%hR, #Htag, #Hw⟩, %r, %he, Haux, %hh, Hout⟩
  obtain ⟨rfl, rfl, rfl⟩ := he
  imod auth.modeTag_alloc (GF := GF) (.on (Γ.au mid)) with ⟨%tag, #Hnew⟩
  let R' := watchViewSrv r.srv (Γ.au mid) tag
  let r' := { r with srv := R' }
  ihave HD : iprop(|={⊤}=> v3rpc.watchDnT srvTLSId r.γs R' r.W (auth.mdTokenOf md) j m) $$ [Haux Hout]
  · iunfold v3rpc.watchDnT
    iexists r'
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl⟩
    isplitl [Haux]
    · imodintro; iExactEq Haux; rfl
    isplitr
    · ipureintro; exact hh
    icases Hout with (⟨%hsrc, Hctrl, Hafter⟩ | Hmv)
    · iunfold v3rpc.ctrlOkT at Hctrl
      icases Hctrl with ⟨%i, %req, Hup, %hans, Hc, Htok⟩
      imod watchCtrl_live γa (Γ.au mid) Γ.kv tag r (auth.mdTokenOf md) req m $$ [Hc] with Hc
      · iframe Hb Ht Hnew Hc; iExactEq Htag; rfl
      imodintro; ileft
      isplitr
      · ipureintro; exact hsrc
      isplitl [Hup Htok Hc]
      · iunfold v3rpc.ctrlOkT; iexists i, req
        dsimp only [r', R']
        iframe Hup Htok Hc; ipureintro; exact hans
      iExactEq Hafter; rfl
    · imodintro; iright; iExactEq Hmv; rfl
  imod HD with HD
  ihave #Hc := watchBindConv_memberWV Γ mid (srvTLSId R'.s) R'.tag (auth.mdTokenOf md) $$ [Hm Hnew]
  · isplitl []
    · iExactEq Hm; rfl
    · iExactEq Hnew; rfl
  imod (v3rpc.watchDnT_to_B srvTLSId r.γs R' r.W (auth.mdTokenOf md)
    (fun info => infoBindV Γ.cl (auth.mdTokenOf md) info) j m) $$ [Hc HD] with HD
  · iframe Hc HD
  icases Hm with ⟨#HT, -⟩
  imodintro
  iunfold etcdWatchDnVOn
  iexists R', r.W, srvTLSId
  isplitr
  · iunfold watchSrvAtVOn
    isplitr
    · ipureintro; exact ⟨hR.1, rfl⟩
    isplitr
    · iExactEq Hnew; rfl
    iExactEq Hw; rfl
  isplitr
  · imodintro; iExactEq HT; rfl
  iexact HD

/-- The server establishes the entry content for every response it sends. -/
def watchSendSpec (Γ : DistView) (mid : w64) (md : GrpcMd) :
    StreamSpec (GF := GF) v3rpc.pbWatchResponse :=
  fun γ Dn => iprop(□ ∀ j m, etcdWatchDnVOn Γ mid md γ j m -∗ Dn j m)

instance watchSendSpec_persistent (Γ : DistView) (mid : w64) (md : GrpcMd) (γ : StreamNames)
    (Dn : Nat → v3rpc.WatchRespM → IProp GF) :
    Persistent (watchSendSpec Γ mid md γ Dn) := by unfold watchSendSpec; infer_instance

theorem watchSendSpec_self (Γ : DistView) (mid : w64) :
    ⊢ □ ∀ md γ, watchSendSpec (GF := GF) Γ mid md γ (etcdWatchDnVOn Γ mid md γ) := by
  unfold watchSendSpec
  iintro !> %md %γ !> %j %m H; iexact H

theorem watchRun_live (Γ : DistView) (mid : w64) (γa : auth.AuthNames)
    (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF) (hM : R.E.authMode = .on γa)
    (mh : val) (srv : GoInterface) (sics : List GoFunc) :
    readBridge γa (Γ.au mid) Γ.kv ∗ floorLive (Γ.au mid) Γ.kv γa ∗ watchTokens γa (Γ.au mid) ∗
      memberWV (srvTLSId R.s) Γ mid ∗ watchSrvAtVOn (memberView Γ γa) mid R W ∗
      grpcStreamRunOk (Req := v3rpc.pbWatchRequest) (Rep := v3rpc.pbWatchResponse) mh srv sics
        (v3rpc.watchUp R) (fun md => v3rpc.watchSpec R W (auth.mdTokenOf md)) ⊢
      grpcStreamRunOk (Req := v3rpc.pbWatchRequest) (Rep := v3rpc.pbWatchResponse) mh srv sics
        (watchUpVOn Γ mid) (watchSendSpec Γ mid) := by
  unfold grpcStreamRunOk
  iintro ⟨#Hb, #Hl, #Ht, #Hm, #Hw, #Hrun⟩ !> %γ %Dn %ci %cd %st %info Hspec HT Hlc Hraw
    Hrecv Hsend Haux Hinfo
  iunfold grpcStreamSpecAt at Hspec
  icases Hspec with ⟨%md, #Hmd, #Hdn⟩
  iunfold watchSendSpec at Hdn
  let D := v3rpc.watchDn γ R W (auth.mdTokenOf md)
  ihave #Hraw' := rawWatchStream_live (Req := v3rpc.pbWatchRequest) (Rep := v3rpc.pbWatchResponse)
      st γ ci cd (watchUpVOn Γ mid) (v3rpc.watchUp R) Dn D $$ [Hraw]
  · iframe Hraw
    isplitr
    · iapply watchUp_live Γ mid γa R hM $$ Hl
    iintro !> %j %m Hd
    imod watchDn_live Γ mid γa R W md γ j m $$ [Hd] with Hd'
    · iframe Hb Ht Hm Hw; iexact Hd
    imodintro; iapply Hdn $$ %j %m Hd'
  iapply Hrun $$ %γ %D %ci %cd %st %info [] HT Hlc Hraw' Hrecv Hsend Haux Hinfo
  iunfold grpcStreamSpecAt
  iexists md; iframe Hmd
  simp only [v3rpc.watchSpec, v3rpc.watchStreamSpec]
  iintro !> %j %m; isplit <;> iintro H <;> iexact H

end Perennial.EtcdGrove.etcd_dist.authon
