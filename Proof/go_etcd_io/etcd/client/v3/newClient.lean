/-
Proof of `Spec/go_etcd_io/etcd/client/v3/newClient.lean` (item 5, client construction).
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.newClient
public import Spec.context.TODO
public import Spec.go_uber_org.zap.Logger__Named
public import Spec.go_etcd_io.etcd.client.pkg.v3.logutil.CreateDefaultZapLogger
public import Spec.context.WithCancelTodo
public import Spec.go_etcd_io.etcd.client.v3.internal.resolver.New
public import Spec.go_etcd_io.etcd.client.v3.Client__SetEndpoints
public import Spec.google_golang_org.grpc.resolver.manual.Resolver__Close
public import Spec.go_etcd_io.etcd.client.v3.Client__dialWithBalancer
public import Spec.go_etcd_io.etcd.client.v3.NewCluster
public import Spec.go_etcd_io.etcd.client.v3.NewKV
public import Spec.go_etcd_io.etcd.client.v3.NewLease
public import Spec.go_etcd_io.etcd.client.v3.NewWatcher
public import Spec.go_etcd_io.etcd.client.v3.NewAuth
public import Spec.go_etcd_io.etcd.client.v3.NewMaintenance
public import Spec.go_etcd_io.etcd.client.v3.Client__getToken
public import Spec.go_etcd_io.etcd.client.v3.Client__Close
public import Spec.go_etcd_io.etcd.client.v3.credentials.NewPerRPCCredentialBundle
public import Spec.go_etcd_io.etcd.client.v3.Client__autoSync
public import Perennial.Proof.sync
public import Perennial.Proof.context
public import Perennial.Proof.sync.RWMutexGuard

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **What `newClient` needs to make a logger of its own**, when the configuration has none: the specs of the three calls. -/
structure newClientLogger : Prop where
  level : {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 }}
      (App (Val (@! go_etcd_io.etcd.client.v3.ClientLogLevel)) (Val #()))
    {{ (lv : _root_.Perennial.go_uber_org.zap.zapcore.Level), RET #lv; True }}
  create : logutil.CreateDefaultZapLogger.specE (GF := GF) (hG := hG)
  named : zap.Logger.Named.specE (GF := GF) (hG := hG)

theorem newClientLogger.level_of
    (h : {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 }}
      (App (Val (@! go_etcd_io.etcd.client.v3.ClientLogLevel)) (Val #())) {{ RET #(W8 0); True }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 }}
      (App (Val (@! go_etcd_io.etcd.client.v3.ClientLogLevel)) (Val #()))
    {{ (lv : _root_.Perennial.go_uber_org.zap.zapcore.Level), RET #lv; True }} := by
  iintro %Φ Hp HΦ
  iapply h $$ Hp
  inext
  iintro -
  iapply HΦ
  itrivial

/-- `newClient` at any configuration `New` takes, with a logger or without one (#102 item 3, 2026-12-28): `specF` and `specN`
are its two cases. -/
theorem newClient.wp_proofG [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (wp_TODO : context.TODO.spec (GF := GF) (hG := hG))
    (wp_WithCancelTodo : context.WithCancelTodo.spec (GF := GF) (hG := hG))
    (wp_resolverNew : resolver.New.spec (GF := GF) (hG := hG))
    (wp_SetEndpoints : Client.SetEndpoints.spec (GF := GF) (hG := hG))
    (wp_rClose : manual.Resolver.Close.spec (GF := GF) (hG := hG))
    (wp_dialWithBalancer : Client.dialWithBalancer.spec (GF := GF) (hG := hG))
    (wp_NewCluster : NewCluster.spec (GF := GF) (hG := hG))
    (wp_NewKV : NewKV.spec (GF := GF) (hG := hG))
    (wp_NewLease : NewLease.spec (GF := GF) (hG := hG))
    (wp_NewWatcher : NewWatcher.spec (GF := GF) (hG := hG))
    (wp_NewAuth : NewAuth.spec (GF := GF) (hG := hG))
    (wp_NewMaintenance : NewMaintenance.spec (GF := GF) (hG := hG))
    (wp_getToken : Client.getToken.specF (GF := GF) (hG := hG))
    (wp_autoSync : Client.autoSync.spec (GF := GF) (hG := hG))
    (wp_Close : Client.Close.spec (GF := GF) (hG := hG))
    (wp_NewBundle : credentials.NewPerRPCCredentialBundle.spec (GF := GF) (hG := hG))
    [ThreadBoundLe GF (2 ^ 30)] (p : Loc) (cfg : go_etcd_io.etcd.client.v3.Config) (eps : List GoString) (V : WEnv GF)
    (P : GoString → IProp GF) (Fo : _root_.Option (IProp GF))
    (Hmk : cfg.Logger' = null → cfg.LogConfig' = null ∧ newClientLogger (GF := GF) (hG := hG)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ levelTok 0 ∗ (p ↦□ cfg ∗ (clientCfgOkRest cfg eps ∗ zapLoggerOrNil cfg.Logger') ∗
        clientAuthPre cfg eps P ∗ newAuthFact cfg eps P Fo) }}
      (App (Val (@! go_etcd_io.etcd.client.v3.newClient)) (Val #p))
    {{ (cl : Loc) (err : GoInterface), RET (PairV #cl #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗
          kvFieldO cl eps iprop(isNewClient cl eps V ∗ clientTokAt cl eps P ∗ clientMaintenance cl eps cfg) ∗
          clientF cl go!"cfg" ↦□ cfg ∗ tokFact Fo) ∨
        ⌜err ≠ GoInterface.nil ∧ cl = null ∧ ¬ clientNewTotal cfg eps⌝) }} := by
  wp_start as ⟨Hlt, #Hp, ⟨#Hcfg, #Hlgn⟩, #Hauth, #Hfact⟩
  ihave #Hvars : (clientNewVars : IProp GF) $$ []
  · iapply clientNewVars_of_init; iPkgInit
  iunfold clientCfgOkRest at Hcfg
  icases Hcfg with ⟨#Heps, ⟨%nd, #Hdo, #Hdir⟩, %Hc, #Htracing⟩
  obtain ⟨Hplain, Htls, Htok, Hctx, Hms, Hmr, Hrej, Has⟩ := Hc
  ihave %Hpnn := typedPointsto_not_null _ _ _ $$ Hp
  ihave #Hpf := Hp
  iStructNamed Hpf
  wp_auto
  rw [decide_eq_false Hpnn]
  wp_auto
  rw [Htls]
  wp_auto
  rw [Htok, Hctx]
  wp_auto
  wp_apply wp_TODO
  wp_apply wp_WithCancelTodo as %ctx' %γ' %cancel ⟨#Hcancel, #Hctx', #HctxV'⟩
  ihave #HctxC' := metadata.outgoingCtxOkC_todoFrom ctx' $$ HctxV'
  ihave #Hvars0 := Hvars
  iunfold clientNewVars at Hvars
  icases Hvars with ⟨⟨%dsl, #Hdsl, #Hdslok⟩, -, -, -⟩
  wp_auto
  -- the logger: the configuration's, or one of the client's own
  wp_join iprop(∃ l : Loc, cfg_ptr ↦ p ∗ lg_ptr ↦ l ∗ err_ptr ↦ GoInterface.nil ∗ zapLoggerOk l)
    with [cfg lg err] as ⟨%l, cfg, lg, err, #Hzlg⟩
  · by_cases Hlg : cfg.Logger' = null
    · obtain ⟨Hlc, Hmk⟩ := Hmk Hlg
      rw [Hlc]
      wp_if_destruct
      rotate_left
      · contradiction
      wp_apply Hmk.level as %lv -
      wp_apply Hmk.create lv as %l0 ⟨#Hl0, #Hn0⟩
      ihave %Hl0n := zapLoggerOk_ne_null _ $$ Hl0
      wp_if_destruct
      · contradiction
      wp_apply Hmk.named l0 go!"etcd-client" (by decide) $$ [$Hl0 $Hn0] as %l1 ⟨#Hl1, -⟩
      wp_join_done
      iexists l1
      iframe cfg lg err Hl1
    · contradiction
  · by_cases Hlg : cfg.Logger' = null
    · contradiction
    iexists cfg.Logger'
    iframe cfg lg err
    iapply zapLoggerOrNil_ok _ Hlg
    iexact Hlgn
  icases typedPointsto_not_null_dup _ _ _ $$ «$r0» with ⟨«$r0», %Hcnn⟩
  iStructNamed «$r0»
  -- the `ctx` field (read-only from here: `isNewClient`'s last conjunct), renamed apart from the
  -- local variable `ctx` it shadows
  ipersist ctx
  ihave #HcliCtx := ctx
  iclear ctx
  ihave Hlgown : sync.atomic.ownPointer (hG := hG) (T' := go_uber_org.zap.Logger)
      (clientLgAddr «$r0_ptr») (DFrac.own 1) null $$ [lg]
  · rw [sync.atomic.ownPointer_unseal]; unfold sync.atomic.ownPointerDef; iexact lg
  wp_bind (App (Val #(methods _ _ _)) (Val #l))
  iapply (sync.atomic.Pointer.wp_Store (T' := go_uber_org.zap.Logger) go_uber_org.zap.Logger.ty
    (clientLgAddr «$r0_ptr») l)
  · iPkgInit
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists null
  iframe Hlgown
  iintro Hlgown
  imod Hmask with -
  imod (inv_alloc clientLgN ⊤ iprop(∃ lg : Loc,
      sync.atomic.ownPointer (hG := hG) (T' := go_uber_org.zap.Logger) (clientLgAddr «$r0_ptr»)
        (DFrac.own 1) lg ∗ zapLoggerOk lg)) $$ [Hlgown] with #HcLg
  · inext; iexists _; iframe Hlgown; iexact Hzlg
  ihave #HcLg' : isClientLogger (GF := GF) «$r0_ptr» $$ []
  · iunfold isClientLogger; iexact HcLg
  imodintro
  -- (2026-10-25, the auth plan's E2d) a user name and password: the client's token bundle
  irename : (cfg_ptr ↦ p : IProp GF) => Hcfgp
  wp_auto
  wp_join iprop(∃ (un pw : GoString) (atb : GoInterface),
      cfg_ptr ↦ p ∗ client_ptr ↦ «$r0_ptr» ∗
      clientF «$r0_ptr» go!"Username" ↦ un ∗ clientF «$r0_ptr» go!"Password" ↦ pw ∗
      clientF «$r0_ptr» go!"authTokenBundle" ↦ atb ∗
      -- (the auth plan's C1, 2026-10-28) no user name or password and no bundle, or the
      -- configuration's with a bundle whose tokens meet `P`
      ((⌜(un = go!"" ∧ pw = go!"") ∧ (cfg.Username' = [] ∨ cfg.Password' = [])⌝ ∗ ⌜atb = GoInterface.nil⌝) ∨
        (⌜un = cfg.Username' ∧ pw = cfg.Password' ∧ cfg.Username' ≠ [] ∧ cfg.Password' ≠ []⌝ ∗ tokenBundleInv atb P)))
    at next with [Hcfgp client Username Password authTokenBundle]
    as ⟨%un, %pw, %atb, Hcfgp, client, Username, Password, authTokenBundle, #Hcred⟩
  · by_cases hu : cfg.Username' = []
    · rw [decide_eq_true hu]
      wp_auto
      wp_join_done
      iexists _, _, GoInterface.nil
      iframe
      ileft
      isplitr
      · ipureintro; exact ⟨⟨rfl, rfl⟩, Or.inl hu⟩
      · ipureintro; rfl
    rw [decide_eq_false hu]
    wp_auto
    by_cases hp : cfg.Password' = []
    · rw [decide_eq_true hp]
      wp_auto
      wp_join_done
      iexists _, _, GoInterface.nil
      iframe
      ileft
      isplitr
      · ipureintro; exact ⟨⟨rfl, rfl⟩, Or.inr hp⟩
      · ipureintro; rfl
    rw [decide_eq_false hp]
    wp_auto
    ihave %Hrb : iprop(⌜threadBound GF ≤ 2 ^ 30⌝) $$ []
    · iunfold clientAuthPre at Hauth
      icases Hauth with (%Hup | ⟨%Hrb, -⟩)
      · exfalso; rcases Hup with h | h
        · exact hu h
        · exact hp h
      · ipureintro; exact Hrb
    haveI : ThreadBoundLe GF (2 ^ 30) := ⟨Hrb⟩
    wp_apply wp_NewBundle P as %atb #Hb
    (try wp_auto)
    wp_join_done
    iexists _, _, atb
    iframe
    iright
    iframe Hb
    ipureintro; exact ⟨rfl, rfl, hu, hp⟩
  ihave #Htb : iprop(⌜atb = GoInterface.nil⌝ ∨ tokenBundleInv atb P) $$ []
  · icases Hcred with (⟨-, %Hn⟩ | ⟨-, #Hb⟩)
    · ileft; ipureintro; exact Hn
    · iright; iexact Hb
  rw [decide_eq_false (show ¬ (sint.Z (W64 0) < sint.Z cfg.MaxCallSendMsgSize') by
    have : sint.Z (W64 0) = 0 := by decide
    word)]
  wp_auto
  rw [decide_eq_false (show ¬ (sint.Z (W64 0) < sint.Z cfg.MaxCallRecvMsgSize') by
    have : sint.Z (W64 0) = 0 := by decide
    word)]
  wp_auto
  ihave %Hel := ownSlice_len _ _ _ $$ Heps
  wp_apply wp_resolverNew _ eps $$ [$Heps] as %r ⟨%Hrnn, Hro, Hcloser⟩
  rw [decide_eq_false (show ¬ (sint.Z cfg.Endpoints'.len < sint.Z (W64 1)) by
    have : sint.Z (W64 1) = 1 := by decide
    have hne : eps.length ≠ 0 := fun h => Hplain.1 (List.eq_nil_of_length_eq_zero h)
    obtain ⟨h1, h2⟩ := Hel
    rw [h1] at hne
    unfold sint.nat at hne
    word)]
  wp_auto
  ipersist resolver
  ipersist epMu
  ipersist cfg
  ipersist creds
  ipersist Username
  ihave #HcUn : (clientF «$r0_ptr» go!"Username" ↦□ un : IProp GF) $$ []
  · iexact Username
  ipersist Password
  ipersist Token
  ipersist authTokenBundle
  ipersist callOpts
  -- (sweep repairs 1, B5) the endpoints mutex is not nil (`clientCheckFields`)
  icases typedPointsto_not_null_dup _ _ _ $$ «$v5» with ⟨«$v5», %Hv5nn⟩
  imod (sync.init_RWMutex_threadPoolL (fun _ => iprop(True)) (E := ⊤) clientEpN 0 «$v5_ptr»
    (ThreadBoundLe.threadBound_le (GF := GF))) $$ [] «$v5» with ⟨%γe, #Hguard, #Hpool⟩
  · inext; itrivial
  wp_apply wp_SetEndpoints «$r0_ptr» «$v5_ptr» r slice.nil eps cfg.Endpoints' eps
    $$ [$epMu $Hguard $endpoints $resolver $Hro $Heps] as ⟨endpoints, Hro⟩
  ipersist endpoints
  ihave #Hrc : retryClientOk (GF := GF) «$r0_ptr» $$ []
  · iunfold retryClientOk
    isplitr
    · ipureintro; exact Hcnn
    iframe HcLg'
    iexists [], atb
    iframe Token authTokenBundle Htracing
    isplitr
    · ipureintro; intro h; exact absurd rfl h
    iunfold clientEpPool
    iexists «$v5_ptr», γe, cfg.Endpoints', eps
    iframe epMu endpoints Heps Hguard Hpool
  ihave #HDOpt : p.[go_etcd_io.etcd.client.v3.Config, go!"DialOptions"] ↦□ cfg.DialOptions' $$ []
  · iexact DialOptions
  wp_apply wp_dialWithBalancer «$r0_ptr» cfg GoInterface.nil r cfg.Endpoints' eps atb P nd
    $$ [$Hlt $Hrc $cfg $Hdo $Hdir $authTokenBundle $Htb $creds $endpoints $Heps $resolver $Hro]
    as %conn %derr ⟨Hlt, Hres⟩
  · isplitr
    · ipureintro; exact Hplain
    ipureintro; exact Or.inl rfl
  icases Hres with (⟨%Hderr, #HconnG, #Hctok⟩ | %Hderr)
  · subst Hderr
    wp_auto
    ipersist conn
    ipersist cancel
    ihave #HconnG' := HconnG
    iunfold isEtcdConnG at HconnG'
    icases HconnG' with ⟨%ic, #Hgc, -, -⟩
    ihave #Hcore : clientCoreAt (GF := GF) «$r0_ptr» $$ []
    · iunfold clientCoreAt
      iframe HcLg' Htracing
      isplitr
      · ipureintro; exact Hcnn
      isplitr
      · iexists _; iexact conn
      isplitr
      · iexists _; iexact callOpts
      iexists _; iexact cfg
    -- (C1) the objects built before `Auth` without the connection's fact
    ihave #HkvS : clientKVAtS (GF := GF) «$r0_ptr» conn $$ []
    · iunfold clientKVAtS
      isplitr
      · ipureintro; exact Hcnn
      iexists dsl
      iframe conn callOpts Hdslok
    wp_apply wp_NewCluster «$r0_ptr» $$ [$Hcore] as %vc -
    wp_apply wp_NewKV «$r0_ptr» conn $$ [$HkvS] as %vkv ⟨%api, %Hvkv, #HapiS⟩
    wp_apply wp_NewLease «$r0_ptr» conn $$ [$Hcore $HkvS] as %vl ⟨%lp, %Hvl, #HlpS, #HlpC⟩
    iunfold callOptsAt at Hdslok
    icases Hdslok with ⟨%cvs, #Hcvs, -, #Hcvok, -⟩
    wp_apply wp_NewWatcher { V.atEps eps with conn := conn, ics := [ic] } «$r0_ptr» dsl cvs
      $$ [$Hpkg2 $conn $callOpts $Hcvs $Hcvok $HcLg'] as %wi ⟨%w, %wc, %wlg, %Hwi, #Hcw⟩
    · ipureintro; exact Hcnn
    wp_apply wp_NewAuth «$r0_ptr» conn $$ [$HkvS] as %va ⟨%ap, %Hva, #HapS⟩
    wp_apply wp_NewMaintenance «$r0_ptr» conn $$ [$Hcore $HkvS] as %vm ⟨%mp, %Hvm, #HmpS⟩
    obtain ⟨Hmpn, Hvm⟩ := Hvm
    subst Hvkv Hvl Hva Hvm
    ipersist Maintenance
    ipersist Watcher
    ipersist Lease
    ipersist Auth
    -- (#102 item 12) the client can be closed: by `newClient` when the token's fetch fails, and by its owner
    ihave #Hclose : clientCloseAt (GF := GF) «$r0_ptr» $$ []
    · iunfold clientCloseAt
      isplitr
      · ipureintro; exact Hcnn
      isplitl []
      · iexists cancel
        iframe cancel
        unfold cancelAny
        iexists _
        iexact Hcancel
      isplitl []
      · iexists ctx', _
        iframe HcliCtx
        iexact Hctx'
      isplitl []
      · iexists w, _
        subst Hwi
        iframe Watcher
        iexact Hcw
      isplitl []
      · iexists lp
        iframe Lease HlpC
      iexists conn, _, _, _, _
      iframe conn
      iexact Hgc
    -- (C1) the client is ready: its `Auth` set, and what the token fetch needs
    ihave #Hca : clientAuthAt (GF := GF) «$r0_ptr» eps P $$ []
    · unfold clientAuthAt
      iexists un, pw, _, atb
      iframe Username Password Token authTokenBundle Htb
      isplitr
      · ileft; ipureintro; rfl
      icases Hcred with (⟨%Hup, -⟩ | ⟨%Hupc, #Hb⟩)
      · ileft; ipureintro; exact Or.inl Hup.1.1
      · obtain ⟨rfl, rfl, -⟩ := Hupc
        iunfold clientAuthPre at Hauth
        icases Hauth with (%Hup | ⟨-, #Hall, #Hreg, %Hsz⟩)
        · ileft; ipureintro; exact Hup
        · iright
          iframe Hall Hreg
          isplitl []; rotate_left
          · ipureintro; exact Hsz
          iapply tokenBundleInv_nn
          iexact Hb
    -- (#101 item 6) what the token fetch takes to give the fact asked for
    ihave #HreadyP : clientReadyP (GF := GF) «$r0_ptr» conn eps P $$ []
    · unfold clientReadyP
      iexists ap
      iframe Auth HapS Hca
    ihave #Hfp : tokFactPre (GF := GF) «$r0_ptr» eps P Fo $$ []
    · cases Fo with
      | none => unfold tokFactPre; itrivial
      | some F =>
        iunfold newAuthFact at Hfact
        icases Hfact with ⟨%hne, #Hreg⟩
        icases Hcred with (⟨%Hup, -⟩ | ⟨%Hupc, -⟩)
        · exfalso; rcases Hup.2 with h | h
          · exact hne.1 h
          · exact hne.2 h
        · obtain ⟨rfl, rfl, -⟩ := Hupc
          unfold tokFactPre
          iexists cfg.Username', cfg.Password'
          iframe Username Password Token Hreg
          ipureintro; exact hne
    -- (phase7-s3-interceptor) the client's readiness, by Löb induction (its stream interceptor's
    -- contract is gated on it)
    ihave #Hready : clientReady (GF := GF) «$r0_ptr» conn eps $$ []
    · iapply clientReady_loeb
      iframe Auth HapS Hca HconnG
    ihave #Hcs := Hready
    iunfold clientReady at Hcs
    icases Hcs with ⟨%_, %_, -, -, -, #Hcs⟩
    ihave #Hconn : isEtcdConn (GF := GF) conn eps $$ []
    · iapply isEtcdConnG_ready
      iframe HconnG Hready
    ihave #Hkv : clientKVAt (GF := GF) «$r0_ptr» eps $$ []
    · iapply clientKVAt_of; iframe HkvS Hconn
    ihave #Hapi : kvObjAt (GF := GF) api eps $$ []
    · iapply kvObjAt_of; iframe HapiS Hconn
    ihave #Hlp : lessorAt (GF := GF) lp eps $$ []
    · iapply lessorAt_of; iframe HlpS Hconn
    ihave #Hap : authObjAt (GF := GF) ap eps $$ []
    · iapply authObjAt_of; iframe HapS Hconn
    ihave #Hcfgf := cfg
    iStructNamed Hcfgf
    wp_auto
    wp_join iprop(∃ (cx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (cf : GoFunc),
        client_ptr ↦ «$r0_ptr» ∗ ctx_ptr ↦ GoInterface.ok cx ∗ cancel_ptr ↦ cf ∗
        context.isContext cx cd ∗ metadata.outgoingCtxOkC cx ∗
        □ (∀ Φ : val → IProp GF, ▷ Φ #() -∗ WP (App (Val #cf) (Val #())) {{ Φ }}))
      with [client ctx cancel] as ⟨%cx, %cd, %cf, client, ctx, cancel, #Hcx, #HcxO, #Hcf⟩
    · wp_apply context.wp_WithTimeout ctx' _ cfg.DialTimeout' $$ [$Hctx']
        as %cx2 %γ2 %cf2 %dl ⟨#Hcf2, #Hcx2, #Hfrom2⟩
      wp_join_done
      iexists cx2, _, cf2
      iframe client ctx cancel Hcx2
      isplitr
      · iapply metadata.outgoingCtxOkC_from ctx' cx2 $$ [$Hfrom2 $HctxC']
      iintro !> %Φ' HΦ'
      iapply Hcf2 $$ [] [HΦ']
      · itrivial
      inext; iintro -; iexact HΦ'
    · iexists ctx', _, _
      iframe client ctx cancel Hctx' HctxC'
      iintro !> %Φ' HΦ'
      wp_auto
      iexact HΦ'
    wp_apply wp_getToken «$r0_ptr» conn eps cx cd P Fo $$ [$Hlt $Hrc $HreadyP $Hfp]
      as %terr ⟨Hlt, -, Hnt, -, Hft⟩
    · isplitr
      · inext; iexact Hconn
      iapply ctxOk_of_isContext; iframe Hcx HcxO
    -- (E2d) the token's fetch failed (a client with a user name): the client closed, an error
    cases terr with
    | ok e =>
      ihave %Hnt' : ⌜¬ clientNewTotal cfg eps⌝ $$ [Hnt]
      · icases Hcred with (⟨%Hup, -⟩ | ⟨%Hupc, -⟩)
        · obtain ⟨⟨rfl, -⟩, -⟩ := Hup
          ihave %h := Hnt $$ HcUn
          exact absurd h (by simp)
        · ipureintro; exact fun h => h.1.elim Hupc.2.2.1 Hupc.2.2.2
      wp_auto
      wp_apply wp_Close «$r0_ptr» $$ [$Hclose] as %cerr -
      wp_bind (App (Val #cf) (Val #()))
      iapply Hcf
      inext
      wp_auto
      iapply HΦ
      iframe Hlt
      iright
      ipureintro; exact ⟨by simp, rfl, Hnt'⟩
    | nil =>
    ihave #Hft' := Hft $$ %rfl
    wp_auto
    wp_bind (App (Val #cf) (Val #()))
    iapply Hcf
    inext
    wp_auto
    rw [Hrej]
    wp_auto
    wp_apply wp_fork $$ []
    · wp_apply wp_autoSync «$r0_ptr» cfg $$ [$cfg]
      · ipureintro; exact Has
      itrivial
    iapply HΦ
    iframe Hlt
    ileft
    isplitr
    · ipureintro; rfl
    -- (2026-11-24) its configuration, read-only (`clientNoProxy`)
    iframe cfg Hft'
    -- (#100) the `KV` field owned, until the caller makes it read-only
    iunfold kvFieldO
    iexists api
    isplitl [KV]
    · iexact KV
    isplitr
    · iexact Hapi
    iintro #KV
    isplitl []
    · iunfold isNewClient
      iframe Hkv Hrc
      isplitl []
      · iexists api
        iframe KV Hapi
      isplitl []
      · iexists w, conn, wc, wlg, [ic]
        subst Hwi
        iframe Watcher Hcw
        unfold etcdWatchConn
        iframe Hgc Hcs
      isplitl []
      · iexists lp
        iframe Lease Hlp
      isplitl []
      · iexists ap
        iframe Auth Hap
      isplitl []
      · iunfold clientEndpointsAt
        iexists cfg.Endpoints'
        iframe endpoints Heps
      isplitl []
      · iexists _
        iframe HcliCtx
        -- (sweep repairs 1, B5) not nil: `WithCancel`'s context
        isplitl []
        · ipureintro; first | (intro h; cases h) | simp
        iexists ctx'
        isplitl []
        · ipureintro; rfl
        iframe HctxC'
        iexists _
        iexact Hctx'
      -- (sweep repairs 1, B5) `Maintenance` and `epMu`, read-only, not nil
      isplitl []
      · iunfold clientCheckFields
        isplitl []
        · iexists mp; iframe Maintenance; ipureintro; exact Hmpn
        isplitl []
        · iexists _; iframe epMu; ipureintro; exact Hv5nn
        ihave %Hdirp := clientDirect_pure (GF := GF) nd eps $$ Hdir
        iunfold clientDialsDirect
        iexists cfg, cfg.Endpoints', eps, nd
        iframe cfg Hdo endpoints Heps creds
        ipureintro; exact ⟨Hplain, Hdirp⟩
      -- (#101 item 6 D) its `Auth` over its `conn` field
      isplitl []
      · iexists conn, ap
        iunfold clientKVAtS at HkvS
        icases HkvS with ⟨-, %slS, #HcS, -⟩
        iframe HcS Auth
        iapply authObjAtC_of
        iframe HapS Hconn
      iexact Hclose
    isplitl []; rotate_left
    · iunfold clientMaintenance
      isplitl []
      · iunfold clientRemoteAt
        iexists mp, conn
        iframe Maintenance Hconn
        iapply maintenanceObjS_remote _ mp conn
        iexact HmpS
      iintro !> %ep %Hep
      obtain ⟨rfl, Hun, Hsafe⟩ := Hep
      iunfold isMaintenanceClient
      iexists mp, conn
      iframe Maintenance HmpS Hcore Hready HconnG
      iunfold maintenanceEndpoint
      iexists cfg, cfg.Endpoints', nd
      iframe Hrc cfg Hdo Hdir creds endpoints Heps
      icases Hcred with (⟨-, %Hnil⟩ | ⟨%Hupc, -⟩)
      · subst Hnil
        iframe authTokenBundle
        ipureintro; exact ⟨Hplain.2 ep List.mem_cons_self, Hsafe⟩
      exact False.elim (Hupc.2.2.1 Hun)
    -- (C1) its KV calls carry the credentials' tokens meeting `P`
    unfold clientTokAt
    iexists api, conn
    iframe KV
    isplitl []
    · iapply kvObjAtC_of
      iframe HapiS Hconn
    isplitl []
    · iapply attemptTokOk_of
      iexact Hctok
    isplitl []
    · iexists ap
      iframe Auth
      iapply authObjAtC_of
      iframe HapS Hconn
    -- (G2's F-W3) its `Watcher`, over the same connection
    subst Hwi
    isplitl []
    · iexists w
      iframe Watcher
      ihave #Hwc := watcherConnAt_of_core (GF := GF) _ w $$ Hcw
      iexact Hwc
    -- (auth-lease S4, D-i) its `Lease`, over the same connection
    iexists lp
    iframe Lease
    iapply lessorRemoteAtC_of
    iframe HlpS Hconn
  · cases derr with
    | nil => exact absurd rfl Hderr.1
    | ok e =>
      ihave %Hnt : ⌜¬ clientNewTotal cfg eps⌝ $$ []
      · icases Hcred with (⟨-, %Hn⟩ | ⟨%Hupc, -⟩)
        · ipureintro; exact fun h => Hderr.2 ⟨Hn, h.2⟩
        · ipureintro; exact fun h => h.1.elim Hupc.2.2.1 Hupc.2.2.2
      wp_auto
      ihave #Hcs := Hcancel
      iunfold context.cancelSpec at Hcs
      wp_bind (App (Val #cancel) (Val #()))
      iapply Hcs
      · itrivial
      inext
      iintro -
      iunfold etcdResolverCloser at Hcloser
      icases Hcloser with ⟨%mr, %f, HR, #Hcb, #Hf⟩
      wp_auto
      wp_apply wp_rClose mr f $$ []
      · iframe #
      iapply HΦ
      iframe Hlt
      iright
      ipureintro; exact ⟨Hderr.1, rfl, Hnt⟩

/-- With the caller's logger. -/
theorem newClient.wp_proofF [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (wp_TODO : context.TODO.spec (GF := GF) (hG := hG))
    (wp_WithCancelTodo : context.WithCancelTodo.spec (GF := GF) (hG := hG))
    (wp_resolverNew : resolver.New.spec (GF := GF) (hG := hG))
    (wp_SetEndpoints : Client.SetEndpoints.spec (GF := GF) (hG := hG))
    (wp_rClose : manual.Resolver.Close.spec (GF := GF) (hG := hG))
    (wp_dialWithBalancer : Client.dialWithBalancer.spec (GF := GF) (hG := hG))
    (wp_NewCluster : NewCluster.spec (GF := GF) (hG := hG))
    (wp_NewKV : NewKV.spec (GF := GF) (hG := hG))
    (wp_NewLease : NewLease.spec (GF := GF) (hG := hG))
    (wp_NewWatcher : NewWatcher.spec (GF := GF) (hG := hG))
    (wp_NewAuth : NewAuth.spec (GF := GF) (hG := hG))
    (wp_NewMaintenance : NewMaintenance.spec (GF := GF) (hG := hG))
    (wp_getToken : Client.getToken.specF (GF := GF) (hG := hG))
    (wp_autoSync : Client.autoSync.spec (GF := GF) (hG := hG))
    (wp_Close : Client.Close.spec (GF := GF) (hG := hG))
    (wp_NewBundle : credentials.NewPerRPCCredentialBundle.spec (GF := GF) (hG := hG)) :
    newClient.specF (GF := GF) (hG := hG) := by
  intro _ p cfg eps V P Fo
  iintro %Φ ⟨#Hg, #Hg2, Hlt, #Hp, #Hcfg, #Hauth, #Hfact⟩ HΦ
  ihave #Hc := clientCfgOk_rest cfg eps $$ Hcfg
  icases Hc with ⟨#Hr, #Hl, %Hn⟩
  iapply (newClient.wp_proofG wp_TODO wp_WithCancelTodo wp_resolverNew wp_SetEndpoints wp_rClose wp_dialWithBalancer wp_NewCluster wp_NewKV wp_NewLease wp_NewWatcher wp_NewAuth wp_NewMaintenance wp_getToken wp_autoSync wp_Close wp_NewBundle p cfg eps V P Fo
    (fun h => absurd h Hn)) $$ [Hlt]
  · iframe #
    iframe Hlt
  inext
  iintro %cl %err ⟨Hlt, H⟩
  iapply HΦ
  iframe Hlt
  icases H with (H | %He)
  · ileft; iexact H
  · iright; ipureintro; exact ⟨He.1, He.2.1⟩

/-- `newClient.specN`: with a logger of the client's own. -/
theorem newClient.wp_proofN [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (wp_TODO : context.TODO.spec (GF := GF) (hG := hG))
    (wp_WithCancelTodo : context.WithCancelTodo.spec (GF := GF) (hG := hG))
    (wp_resolverNew : resolver.New.spec (GF := GF) (hG := hG))
    (wp_SetEndpoints : Client.SetEndpoints.spec (GF := GF) (hG := hG))
    (wp_rClose : manual.Resolver.Close.spec (GF := GF) (hG := hG))
    (wp_dialWithBalancer : Client.dialWithBalancer.spec (GF := GF) (hG := hG))
    (wp_NewCluster : NewCluster.spec (GF := GF) (hG := hG))
    (wp_NewKV : NewKV.spec (GF := GF) (hG := hG))
    (wp_NewLease : NewLease.spec (GF := GF) (hG := hG))
    (wp_NewWatcher : NewWatcher.spec (GF := GF) (hG := hG))
    (wp_NewAuth : NewAuth.spec (GF := GF) (hG := hG))
    (wp_NewMaintenance : NewMaintenance.spec (GF := GF) (hG := hG))
    (wp_getToken : Client.getToken.specF (GF := GF) (hG := hG))
    (wp_autoSync : Client.autoSync.spec (GF := GF) (hG := hG))
    (wp_Close : Client.Close.spec (GF := GF) (hG := hG))
    (wp_NewBundle : credentials.NewPerRPCCredentialBundle.spec (GF := GF) (hG := hG))
    (wp_ClientLogLevel : ClientLogLevel.spec (GF := GF) (hG := hG))
    (wp_CreateDefaultZapLogger : logutil.CreateDefaultZapLogger.specE (GF := GF) (hG := hG))
    (wp_Named : zap.Logger.Named.specE (GF := GF) (hG := hG)) :
    newClient.specN (GF := GF) (hG := hG) := by
  intro _S _ok _hX _ p cfg eps V P Hoff
  iintro %Φ ⟨#Hg, #Hg2, Hlt, #Hp, #Hcfg, #Hauth⟩ HΦ
  iunfold clientCfgOkN at Hcfg
  icases Hcfg with ⟨#Hr, %Hn⟩
  iapply (newClient.wp_proofG wp_TODO wp_WithCancelTodo wp_resolverNew wp_SetEndpoints wp_rClose wp_dialWithBalancer wp_NewCluster wp_NewKV wp_NewLease wp_NewWatcher wp_NewAuth wp_NewMaintenance wp_getToken wp_autoSync wp_Close wp_NewBundle p cfg eps V P none
    (fun _ => ⟨Hn.2, newClientLogger.level_of (wp_ClientLogLevel Hoff), wp_CreateDefaultZapLogger, wp_Named⟩)) $$ [Hlt]
  · iframe #
    iframe Hlt
    isplitl []
    · rw [Hn.1]; iapply zapLoggerOrNil_null
    · unfold newAuthFact; itrivial
  inext
  iintro %cl %err ⟨Hlt, H⟩
  iapply HΦ
  iframe Hlt
  icases H with (⟨%He, H, #Hcfg', -⟩ | %He)
  · ileft; iframe H Hcfg'; ipureintro; exact He
  · iright; ipureintro; exact He

/-- `newClient.specO` from `newClient.specF`: no fact asked for. -/
theorem newClient.wp_proofO [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (wp_TODO : context.TODO.spec (GF := GF) (hG := hG))
    (wp_WithCancelTodo : context.WithCancelTodo.spec (GF := GF) (hG := hG))
    (wp_resolverNew : resolver.New.spec (GF := GF) (hG := hG))
    (wp_SetEndpoints : Client.SetEndpoints.spec (GF := GF) (hG := hG))
    (wp_rClose : manual.Resolver.Close.spec (GF := GF) (hG := hG))
    (wp_dialWithBalancer : Client.dialWithBalancer.spec (GF := GF) (hG := hG))
    (wp_NewCluster : NewCluster.spec (GF := GF) (hG := hG))
    (wp_NewKV : NewKV.spec (GF := GF) (hG := hG))
    (wp_NewLease : NewLease.spec (GF := GF) (hG := hG))
    (wp_NewWatcher : NewWatcher.spec (GF := GF) (hG := hG))
    (wp_NewAuth : NewAuth.spec (GF := GF) (hG := hG))
    (wp_NewMaintenance : NewMaintenance.spec (GF := GF) (hG := hG))
    (wp_getToken : Client.getToken.specF (GF := GF) (hG := hG))
    (wp_autoSync : Client.autoSync.spec (GF := GF) (hG := hG))
    (wp_Close : Client.Close.spec (GF := GF) (hG := hG))
    (wp_NewBundle : credentials.NewPerRPCCredentialBundle.spec (GF := GF) (hG := hG)) :
    newClient.specO (GF := GF) (hG := hG) := by
  intro _ p cfg eps V P
  iintro %Φ ⟨#Hg, #Hg2, Hlt, #Hp, #Hcfg, #Hauth⟩ HΦ
  iapply (newClient.wp_proofF wp_TODO wp_WithCancelTodo wp_resolverNew wp_SetEndpoints wp_rClose wp_dialWithBalancer wp_NewCluster wp_NewKV wp_NewLease wp_NewWatcher wp_NewAuth wp_NewMaintenance wp_getToken wp_autoSync wp_Close wp_NewBundle p cfg eps V P none) $$ [Hlt]
  · iframe #
    iframe Hlt
    unfold newAuthFact; itrivial
  inext
  iintro %cl %err ⟨Hlt, H⟩
  iapply HΦ
  iframe Hlt
  icases H with (⟨%He, H, #Hcfg', -⟩ | %He)
  · ileft; iframe H Hcfg'; ipureintro; exact He
  · iright; ipureintro; exact He

/-- `newClient.spec` from `newClient.specO` (`kvFieldO_persist`). -/
theorem newClient.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (wp_TODO : context.TODO.spec (GF := GF) (hG := hG))
    (wp_WithCancelTodo : context.WithCancelTodo.spec (GF := GF) (hG := hG))
    (wp_resolverNew : resolver.New.spec (GF := GF) (hG := hG))
    (wp_SetEndpoints : Client.SetEndpoints.spec (GF := GF) (hG := hG))
    (wp_rClose : manual.Resolver.Close.spec (GF := GF) (hG := hG))
    (wp_dialWithBalancer : Client.dialWithBalancer.spec (GF := GF) (hG := hG))
    (wp_NewCluster : NewCluster.spec (GF := GF) (hG := hG))
    (wp_NewKV : NewKV.spec (GF := GF) (hG := hG))
    (wp_NewLease : NewLease.spec (GF := GF) (hG := hG))
    (wp_NewWatcher : NewWatcher.spec (GF := GF) (hG := hG))
    (wp_NewAuth : NewAuth.spec (GF := GF) (hG := hG))
    (wp_NewMaintenance : NewMaintenance.spec (GF := GF) (hG := hG))
    (wp_getToken : Client.getToken.specF (GF := GF) (hG := hG))
    (wp_autoSync : Client.autoSync.spec (GF := GF) (hG := hG))
    (wp_Close : Client.Close.spec (GF := GF) (hG := hG))
    (wp_NewBundle : credentials.NewPerRPCCredentialBundle.spec (GF := GF) (hG := hG)) :
    newClient.spec (GF := GF) (hG := hG) := by
  intro _ p cfg eps V P
  iintro %Φ Hpre HΦ
  iapply wp_fupd
  iapply (newClient.wp_proofO wp_TODO wp_WithCancelTodo wp_resolverNew wp_SetEndpoints wp_rClose wp_dialWithBalancer wp_NewCluster wp_NewKV wp_NewLease wp_NewWatcher wp_NewAuth wp_NewMaintenance wp_getToken wp_autoSync wp_Close wp_NewBundle p cfg eps V P) $$ Hpre
  inext
  iintro %cl %err ⟨Hlt, H⟩
  icases H with (⟨%He, H⟩ | %He)
  · icases H with ⟨H, #Hcfg⟩
    imod (kvFieldO_persist cl eps _) $$ H with ⟨#Hnc, #Htok, HM⟩
    imodintro
    iapply HΦ
    iframe Hlt
    ileft
    iframe Hnc Htok Hcfg HM
    ipureintro; exact He
  · imodintro
    iapply HΦ
    iframe Hlt
    iright
    ipureintro; exact He

end proof

end EtcdGrove
end Perennial
