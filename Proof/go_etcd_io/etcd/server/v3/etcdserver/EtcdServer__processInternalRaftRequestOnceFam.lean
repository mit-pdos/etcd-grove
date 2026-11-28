/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__processInternalRaftRequestOnceFam.lean`
(etcd#21401, pr-nocrash follow-up 4: a round of `Authenticate`'s family; the proof of the main spec's
`EtcdServer__processInternalRaftRequestOnce.lean`, for a family's round).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ModeSpecs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__processInternalRaftRequestOnceFam
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthnOn
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__getAppliedIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__getCommittedIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__FeatureEnabled
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.exceedsRequestLimit
public import Spec.go_etcd_io.etcd.pkg.v3.idutil.Generator__Next
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__AuthInfoFromCtx
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.getRequestType
public import Spec.google_golang_org.protobuf.proto.MarshalIRR
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ReqTimeout
public import Spec.go_opentelemetry_io.otel.trace.SpanFromContext
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__parseProposeCtxErr
public import Spec.context.ErrDone
public import Spec.strconv.FormatBool
public import Spec.time.Duration__Seconds
public import Spec.github_com.prometheus.client_golang.prometheus.HistogramVec__WithLabelValues
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ProposerLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.UberLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.DispatchLemmas
public import GeneratedProof.go_etcd_io.raft.v3

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.requestid.FromContext
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Logger__Debug
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Uint64
@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `getRequestType`'s names are valid UTF-8 (`requestDurationSec`'s label; D19l (iii)). -/
theorem reqTypeName_utf8F (rq : apply.IRRModel) : utf8Valid (reqTypeName rq) := by
  have hite : ∀ {c : Prop} [Decidable c] {a b : GoString}, utf8Valid a → utf8Valid b →
      utf8Valid (if c then a else b) := by
    intro c _ a b ha hb; by_cases h : c
    · rw [if_pos h]; exact ha
    · rw [if_neg h]; exact hb
  unfold reqTypeName; repeat' (first | decide | apply hite)

set_option hygiene false in
/-- The deferred metrics closure (`requestDurationSec.WithLabelValues(reqType,
strconv.FormatBool(success)).Observe(time.Since(start).Seconds())`). -/
local macro "run_metrics" : tactic => `(tactic| (
  (try wp_auto)
  wp_apply time.wp_Since as %_ -
  (try wp_auto)
  wp_apply hSec as %_ -
  (try wp_auto)
  wp_apply hFB as %fb %Hfb
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %lsl ⟨Hlsl, -⟩
  (try wp_auto)
  wp_apply hWL hist _ [go!"type", go!"success"] _ _ $$ [Hlsl] as %_ ⟨%oi, %Hoi, #Hobs, -⟩
  · iframe #; iframe Hlsl; ipureintro
    refine ⟨Hhl, prometheus.labelValuesOk_two _ _ _ _ (by first | decide | exact reqTypeName_utf8F _) ?_⟩
    rw [Hfb]; split <;> decide
  subst Hoi
  iunfold prometheus.observerSpec at Hobs
  (try wp_auto)
  wp_apply Hobs
  (try wp_auto)))

set_option hygiene false in
/-- (etcd#21401) `lg.Debug(msg, zap.String("request_type", reqType), zap.Uint64("request_id",
requestID))`: the server's logger, a zap logger. -/
local macro "piro_dbg" : tactic => `(tactic| (
  (try wp_auto)
  wp_apply hZS as %f1 -
  (try wp_auto)
  wp_apply hZU as %f2 -
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl ⟨-, -⟩
  (try wp_auto)
  wp_apply hDbg lg0 _ _ $$ []
  · iframe #
  (try wp_auto)))

set_option hygiene false in
/-- An error return (the post's failure). -/
local macro "exit_err" : tactic => `(tactic| (
  iapply HΦ
  iframe Hrd HLg Hard
  iright
  isplitr
  · ipureintro; exact ⟨rfl, by first | assumption | simp⟩
  first | iexact HaE | iexact HaTMR | iexact HaRTL | iexact HaStop))

set_option hygiene false in
/-- An error return at the joined `select`. -/
local macro "exit_err_q" : tactic => `(tactic| (
  iexists _, _
  isplitr
  · ipureintro; rfl
  iframe «$res0» «$res1» start Hrd HLg Hard
  iright
  isplitr
  · ipureintro; exact ⟨rfl, by first | assumption | simp⟩
  first | iexact HaE | iexact HaStop))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem EtcdServer.processInternalRaftRequestOnce.wp_proofFam
    (hAI : EtcdServer.getAppliedIndex.spec (GF := GF) (hG := hG))
    (hCI : EtcdServer.getCommittedIndex.spec (GF := GF) (hG := hG))
    (hFE : EtcdServer.FeatureEnabled.spec (GF := GF) (hG := hG))
    (hEx : exceedsRequestLimit.spec (GF := GF) (hG := hG))
    (hRT : getRequestType.spec (GF := GF) (hG := hG))
    (hM : proto.MarshalIRR.spec (GF := GF) (hG := hG))
    (hTO : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (hSp : trace.SpanFromContext.spec (GF := GF) (hG := hG))
    (hPE : EtcdServer.parseProposeCtxErr.spec (GF := GF) (hG := hG))
    (hED : context.ErrDone.spec (GF := GF) (hG := hG))
    (hFB : strconv.FormatBool.spec (GF := GF) (hG := hG))
    (hSec : time.Duration.Seconds.spec (GF := GF) (hG := hG))
    (hWL : prometheus.HistogramVec.WithLabelValues.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hFromCtx : requestid.FromContext.spec (GF := GF) (hG := hG))
    (hDbg : zap.Logger.Debug.spec (GF := GF) (hG := hG))
    (hZS : zap.String.spec (GF := GF) (hG := hG))
    (hZU : zap.Uint64.spec (GF := GF) (hG := hG)) :
    EtcdServer.processInternalRaftRequestOnce.specFam (GF := GF) (hG := hG) := by
  intro s E ρ ctx cd tok p name pre x o F hon hx0 hpre hfo
  have hPE := hPE s E ρ
  rw [hon] at hPE
  wp_start as ⟨#Hsrv, Hrd, #HlgOk, HLg, Hard, #Hrid, Hft, #Hctx, #Hlib, #Htok, #Hspc, #Hirr, ⟨%h0, Hhdr⟩, #HF⟩
  ihave #Hok := reqPropOkM_true_authn (GF := GF) ρ.raft ρ.kv (hdrBoundM true s E tok) name pre hpre
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave ⟨⟨%v, #Hv⟩, #HsrvB⟩ := (isServerReqM_split _ _ _ _).1 $$ Hsrv
  ihave #Hv' := Hv
  iunfold srvReqFieldsAtM at Hv'
  icases Hv' with ⟨#Hgen, #HidGen, #Hw, #Hwi, #Hrn, #Hmrb, #Hfgf, #Hfg, #Hcca, #Het, #Htm,
    #Has, #Hras, #Hdone, #Hdonec, #Hmid, #Hlead, #Hcl, #Htr, #Hpeers, #Hidx, #Hmint, #Hclog, %Hktie, #Hkci,
    %HcfgnnP⟩
  obtain ⟨Hcfgnn, Hmrbv⟩ := HcfgnnP
  ihave #Pidutil : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.idutil $$ []
  · iPkgInit
  ihave #Pproto : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave #Pcfg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Ptrace : isPkgInit (PROP := IProp GF) pkg_id.go_opentelemetry_io.otel.trace $$ []
  · iPkgInit
  ihave #Ptime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave #Pstrconv : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  ihave #Pprom : isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus $$ []
  · iPkgInit
  iunfold srvIndexInvsM at Hidx
  icases Hidx with ⟨%γr, #Hai, #Hci⟩
  wp_apply hAI true s E γr $$ [] as %ai -
  · iframe #
  (try wp_auto)
  wp_apply hCI s γr none $$ [] as %ci -
  · iframe #; iunfold srvCommittedOwnOpt; itrivial
  (try wp_auto)
  wp_apply hFE s v.fg _ none $$ [] as %en -
  · iframe #; ipureintro; simp [serverFeatures]
  ihave Hinit : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, ⟨⟨%hist, #Hhist, %Hhl⟩, ⟨%pfc, #Hpfc, #Hpfcs⟩, ⟨%ppc, #Hppc, #Hppcs⟩, -,
    ⟨#HTMR, #HRTL, #HStop, -⟩⟩, -⟩
  ihave ⟨%eTMR, #HeTMR, #HaTMR⟩ := errVarLeaf_get _ $$ HTMR
  ihave ⟨%eRTL, #HeRTL, #HaRTL⟩ := errVarLeaf_get _ $$ HRTL
  ihave ⟨%eStop, #HeStop, #HaStop⟩ := errVarLeaf_get _ $$ HStop
  wp_apply hEx ai ci p (irrAuthenticate ⟨name, [], pre⟩) en $$ []
  · iframe #
  simp only [Option.isSome_none]
  cases hx : exceedsLimit ai ci false en
  · (try wp_auto)
    iunfold srvLoggerOk at HlgOk
    icases HlgOk with ⟨%lg0, #Hlgf, #Hlgz⟩
    wp_apply hLg s lg0 $$ [HLg] as ⟨-, HLg⟩
    · iframe #; iframe HLg
    (try wp_auto)
    ihave #Preq : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.requestid $$ []
    · iPkgInit
    ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
    · iPkgInit
    iunfold context.reqIdIs at Hrid
    wp_apply hFromCtx ctx (fun v => reqIdOf v x) (fun v h => reqIdOf_res v x h) $$ [] as %x' %Hx'
    · iframe #
    obtain ⟨vx, hvx, hvx'⟩ := Hx'
    have hxx : x' = x := by
      rcases hvx with ⟨h1, h2⟩ | h1 <;> rcases hvx' with ⟨h3, h4⟩ | h3
      · rw [h2, h4]
      · subst h1; simp [interface.mkOk] at h3
      · subst h3; simp [interface.mkOk] at h1
      · rw [h1] at h3
        simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq, true_and] at h3
        exact (go.intoVal_inj h3).symm
    subst hxx
    (try wp_auto)
    ipersist lg
    ipersist s
    -- the context's id is not `0`: no id drawn
    wp_join (Q := fun v => iprop(⌜v = executeVal⌝ ∗ requestID_ptr ↦ x'))
      at (if: _ then _ else _) with [requestID]
    · wp_if_destruct
      · exfalso; apply hx0; simp_all
      · (try wp_auto)
        isplitr
        · ipureintro; first | rfl | trivial
        iframe
    iintro ⟨%Hv, requestID⟩
    subst Hv
    ipersist requestID
    (try wp_auto)
    ihave #Hirr' := Hirr
    iunfold irrNoHdrIs at Hirr'
    icases Hirr' with ⟨%Hpn, #HID, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%la, #Hla, Hla'⟩, -⟩
    ihave %Hlan := apply.optReqIs_nil la (irrAuthenticate ⟨name, [], pre⟩).authenticate _
      apply.authenticateIs_nn $$ Hla'
    have hla : la ≠ null := fun h => by
      have := Hlan.1 h; simp [irrAuthenticate, apply.irrEmpty] at this
    ipersist ctx
    (try wp_auto)
    rw [decide_eq_false hla]
    (try wp_auto)
    irename «$r0» => Hhv
    (try wp_auto)
    wp_apply hRT p (irrAuthenticate ⟨name, [], pre⟩) $$ []
    · iframe #
    (try wp_auto)
    wp_apply time.wp_Now as %start -
    (try wp_auto)
    ihave ⟨Hhv, %Hhvn⟩ := typedPointsto_not_null_dup _ _ _ $$ Hhv
    iStructNamed Hhv
    ipersist ID
    ipersist Username
    ipersist AuthRevision
    ipersist Hhdr
    ihave #Hirrh : iprop(apply.internalRaftRequestIs p
        (apply.withHeader (irrAuthenticate ⟨name, [], pre⟩) (famHdr x'))) $$ []
    · iapply irrIs_of_noHdr
      iframe #
      iunfold apply.headerIs
      simp only [famHdr]
      iframe #
      ipureintro; exact Hhvn
    wp_apply hM p (apply.withHeader (irrAuthenticate ⟨name, [], pre⟩) (famHdr x'))
      ((apply.irrDepthOk_withHeader _ _).2 (apply.irrDepthOk_of_txnW_none rfl)) $$ []
      as %dsl %merr Hmres
    · iframe #
    (try wp_auto)
    icases Hmres with (⟨%Hmerr, %bs, %rq', Hbs, Hbscap, %Hbsdec⟩ | ⟨%Hmerr, #HaE⟩)
    rotate_left
    · rcases merr with mei | _
      · run_metrics
        exit_err
      · exact absurd rfl Hmerr
    subst Hmerr
    (try wp_auto)
    ihave %Hbslen := ownSlice_len _ _ _ $$ Hbs
    wp_if_destruct
    · run_metrics
      exit_err
    have Hid0 : (irrAuthenticate ⟨name, [], pre⟩).id = W64 0 := rfl
    (try rw [Hid0])
    (try wp_auto)
    obtain ⟨Hdec, Hwire, Hbsne, Hkeys⟩ := Hbsdec
    have Hk : apply.irrPutsLe etcdKeyMax rq' := by
      refine Hkeys.mono ?_
      unfold v3rpc.etcdMaxRequestBytesOk v3rpc.etcdMaxRecvMsgSize v3rpc.grpcOverheadBytes at Hmrbv
      unfold etcdKeyMax
      word
    have Hidrq : apply.irrId rq' = some x' := by
      obtain ⟨h1, h2, -, -⟩ := Hwire
      unfold apply.irrId
      rw [h1, h2]
      simp [apply.withHeader, famHdr, irrAuthenticate, apply.irrEmpty]
    have hrq := irrWireOf_eq _ rq' (famHdr x') Hwire (irrNoZeroEnd_admin _ rfl rfl rfl)
    have Hdec' : apply.irrDecode bs =
        some (apply.withHeader (irrAuthenticate ⟨name, [], pre⟩) (famHdr x')) := by
      rw [Hdec, hrq]
    have Hidrq' : apply.irrId (apply.withHeader (irrAuthenticate ⟨name, [], pre⟩) (famHdr x')) =
        some x' := by rw [← hrq]; exact Hidrq
    -- (etcd#21401 follow-up 4) the family's claim (made at the first round) and the round's
    -- data's discarded token
    ihave Hfam : iprop(|={⊤}=> ∃ (d0 : List w8) (γf : GName) (pre0 : GoString),
        ⌜famOk name x' (some (d0, γf, pre0))⌝ ∗
        x' ↪[ρ.ids.issued]□ (some (d0, γf, ρ.ids.key, true) : Option IdClaimV) ∗
        srvPropDup ρ.raft bs ∗ idSlot ρ.ids x' ∗ ⌜idPfx x' = ρ.ids.pfx⌝) $$ [Hft]
    · cases o with
      | none =>
        rw [famTok_none]
        iunfold idFresh at Hft
        icases Hft with ⟨Hunc, Hslot, %Hpfx⟩
        imod srv_claim_mint_fam ρ E v.gen x' bs _ F Hdec' Hidrq' Hpfx
          (famSib_rounds name pre pre x' bs bs Hdec' Hdec') $$ HidGen Hmint Hunc HF
          with ⟨%γf, #Hclaim, -, #Hpf⟩
        imodintro
        iexists bs, γf, pre
        iframe Hclaim Hpf Hslot
        ipureintro; exact ⟨Hdec', Hpfx⟩
      | some t =>
        obtain ⟨d0, γf, pre0⟩ := t
        rw [famTok_some]
        icases Hft with ⟨Hslot, %Hpfx, #Hclaim⟩
        imod srv_mint_fam ρ x' d0 bs γf _ Hdec' Hidrq'
          (famSib_rounds name pre0 pre x' d0 bs hfo Hdec') $$ Hmint Hclaim with #Hpf
        imodintro
        iexists d0, γf, pre0
        iframe Hclaim Hpf Hslot
        ipureintro; exact ⟨hfo, Hpfx⟩
    imod Hfam with ⟨%d0, %γf, %pre0, %Hfo', #Hclaim, #Hpf, Hslot, %Hpfx⟩
    iunfold waitInvM at Hwi
    icases Hwi with ⟨⟨%RD, #Hwait⟩, #Hwn⟩
    iunfold isWait at Hwait
    icases Hwait with ⟨%wi, %Hwi', #HReg, #HTrig, -, #HRecl⟩
    rw [Hwi']
    (try wp_auto)
    wp_apply HReg $$ %x' %false %(resultΨFam E ρ d0) [Hslot] as %ch Hres
    · iframe Hslot
      imodintro
      rw [reqWaitRM_true]
      iright
      iunfold reqWaitFam
      iexists d0, γf
      iframe Hclaim
      ipureintro; exact ⟨rfl, Hpfx⟩
    iunfold waitRegRes at Hres
    icases Hres with ⟨%γh, Hres⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hres with ⟨%g, Hrecv, Hesc⟩
    (try wp_auto)
    wp_apply hTO (structFieldRef EtcdServer go!"Cfg" s) v.electionTicks v.tickMs $$ [] as %tmo -
    · iframe #
    (try wp_auto)
    wp_apply context.wp_WithTimeout ctx cd tmo $$ [] as %cctx %γc %cancel %dl ⟨#Hcancel, #Hcctx, -⟩
    · iframe #
    (try wp_auto)
    wp_apply hSp ctx cd $$ [] as %sp #Hsp
    · iframe #
    (try wp_auto)
    iunfold trace.isSpan at Hsp
    icases Hsp with ⟨%si, %Hsi, #HEnd, #HAddEv, #HRecErr⟩
    subst Hsi
    (try wp_auto)
    piro_dbg
    wp_apply HAddEv
    (try wp_auto)
    imod ownSlice_persist dsl _ _ $$ Hbs with #Hbs
    iunfold srvRaftNode at Hrn
    icases Hrn with ⟨%nd, #Hnd, #Hprop⟩
    iunfold raftPropose at Hprop
    icases Hprop with ⟨%ni, %Hni, -, -, #HPropose⟩
    ihave #Hgb : □ hdrBoundM true s E tok (famHdr x') $$ []
    · iintro !>; iapply hdrBoundM_empty _ _ _ _ _ rfl
    ihave #Hcf : iprop(entryClaimFor ρ.ids x' bs) $$ []
    · iunfold entryClaimFor
      iexists γf, ρ.ids.key, d0, true
      iframe Hclaim
      isplitr
      · ipureintro; exact famSib_rounds name pre0 pre x' d0 bs Hfo' Hdec'
      iintro %h; cases h
    imod kv_prop_au_fam ρ.raft ρ.kv bs (hdrBoundM true s E tok) (irrAuthenticate ⟨name, [], pre⟩) rq'
      (famHdr x') (fun hm => adminPropRes ρ.kv srvAuthSt0
        (apply.withHeader (irrAuthenticate ⟨name, [], pre⟩) hm))
      (Hbsne (by simp [apply.withHeader])) Hdec Hwire Hk x' Hidrq ⊤ CoPset.subseteq_top
      $$ Hclog Hcf Hgb Hok with ⟨Hau, #Hqi⟩
    rw [method_unfold (t := go.GoType.PointerType raftNode.ty) (m := go!"Propose")]
    wp_auto_lc 1
    irename Hlc1 => HlcP
    rw [method_unfold (t := go.GoType.PointerType raftNodeConfig.ty) (m := go!"Propose")]
    wp_pures
    (try wp_auto)
    rw [Hni]
    (try wp_auto)
    wp_apply HPropose $$ %cctx %_ %dsl %bs %(adminPropRes ρ.kv srvAuthSt0
        (apply.withHeader (irrAuthenticate ⟨name, [], pre⟩) (famHdr x'))) %false [Hau HlcP]
      as %perr Hpres
    · iframe Hbs
      isplitr
      · iunfold mvcc.txnCtx; iright; iexact Hcctx
      isplitr
      · ipureintro; exact Hbsne (by simp [apply.withHeader])
      isplitr
      · ipureintro
        unfold v3rpc.etcdMaxRequestBytesOk v3rpc.etcdMaxRecvMsgSize v3rpc.grpcOverheadBytes at Hmrbv
        word
      iframe HlcP
      iunfold srvPropArg
      iframe Hau Hqi
      simp only [srvPropTok, Bool.false_eq_true, ↓reduceIte]
      iexact Hpf
    (try wp_auto)
    iunfold srvPropRes at Hpres
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hpres with ⟨⟨#Hdep, -⟩, #HaE⟩
    iunfold waitRecv at Hrecv
    icases Hrecv with ⟨#Hho, Hcons⟩
    iunfold go_etcd_io.etcd.server.v3.storage.mvcc.counterSpec at Hpfcs
    icases Hpfcs with ⟨#HInc, -⟩
    cases perr with
    | ok pei =>
      (try wp_auto)
      wp_apply HInc
      (try wp_auto)
      wp_apply HTrig $$ %_ %_ [Hcons Hesc]
      · iright; ileft; iexists γh; iframe Hcons; isplitr; (· ipureintro; rfl); iright; iexists g
        iexact Hesc
      (try wp_auto)
      wp_apply Hcancel
      run_metrics
      exit_err
    | nil =>
      wp_auto_lc 1
      iunfold go_etcd_io.etcd.server.v3.storage.mvcc.gaugeSpec at Hppcs
      icases Hppcs with ⟨#HGInc, #HGDec, -⟩
      wp_apply HGInc
      (try wp_auto)
      ipersist reqType
      wp_join (Q := fun v => iprop(∃ (res : Loc) (e : GoInterface),
          ⌜v = returnVal #()⌝ ∗ «$res0_ptr» ↦ res ∗ «$res1_ptr» ↦ e ∗
          start_ptr ↦ start ∗ srvLeadTimeReader s ∗ srvLgReader s ∗ E.RD ∗
          ((⌜e = GoInterface.nil⌝ ∗ ∃ (d0 : List w8) (γf : GName) (pre0 : GoString),
              famTok ρ x' (some (d0, γf, pre0)) ∗ ⌜famOk name x' (some (d0, γf, pre0))⌝ ∗
              apply.resTrace res ∗
              ∃ (d : List w8) (rq : apply.IRRModel) (F' : mvcc.Log) (lb : mvcc.Log)
                (st : auth.AuthState) (lt : LeaseTable),
                ⌜famSib d0 d ∧ apply.irrDecode d = some rq⌝ ∗ resultIsWOn E ρ.rd rq F' res lb st lt) ∨
            ⌜res = null ∧ e ≠ GoInterface.nil⌝ ∗ applyErrIs e)))
        at (let: "$ch1" := _ in _) with [-HΦ defer err]
      · ihave #Hcctx' := Hcctx
        iNamed Hcctx'
        wp_apply HDone as %chD %γD #HcD
        iunfold srvDoneChan at Hdonec
        icases Hdonec with ⟨%γdn, %Qdn, #Hdn⟩
        (try wp_auto)
        ihave #Hho' := Hho
        iunfold isHandoff at Hho'
        icases Hho' with ⟨#Hchan, -⟩
        wp_apply_core chan.wp_select_blocking
        iapply BigAndL.bigAndL_cons.2
        isplit
        · -- the result
          simp only [chan.blockingClausePre]
          iexists GoInterface, inferInstance, inferInstance, inferInstance, inferInstance, ch,
            γh.chanName
          isplitr
          · ipureintro; rfl
          isplitr
          · iexact Hchan
          iapply handoff_rcv_au γh ch (waitVal γh (fun x => iprop(resultΨFam E ρ d0 x ∗
              dghostVar g DFrac.discard ()))) iprop(True) iprop(False) false _ $$ Hho Hlc1 Hcons
          inext
          iintro %x %ok ⟨Hcons', Hgot⟩
          unfold handoffGot
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases ok
          · simp only [Bool.false_eq_true, ↓reduceIte]
            icases Hgot with ⟨-, Hf⟩
            iexfalso; iexact Hf
          simp only [↓reduceIte]
          icases Hgot with ⟨Hw, -⟩
          iunfold waitVal at Hw
          icases Hw with (⟨Hres, #Hgd⟩ | ⟨-, Hc2⟩)
          rotate_left
          · iunfold handoffConsumer at Hcons' Hc2
            ihave %Hbad := dghostVar_agree _ _ _ _ _ $$ Hcons' Hc2
            cases Hbad
          iunfold resultΨFam at Hres
          icases Hres with ⟨%d, %rq'', %F'', %ar, %lb, %st, %ltw, %Hsd, %Hx, HTr, Hri⟩
          subst Hx
          wp_auto_lc 3
          imod HRecl $$ %x' %γh.takenName %g Hesc Hgd Hlc2 with Hslot'
          wp_apply HAddEv
          piro_dbg
          iexists _, _
          isplitr
          · ipureintro; rfl
          iframe «$res0» «$res1» start Hrd HLg Hard
          ileft
          isplitr
          · ipureintro; rfl
          iexists d0, γf, pre0
          isplitl [Hslot']
          · rw [famTok_some]
            iframe Hslot' Hclaim
            ipureintro; exact Hpfx
          isplitr
          · ipureintro; exact Hfo'
          iframe HTr
          iexists d, rq'', F'', lb, st, ltw
          iframe Hri
          ipureintro; exact Hsd
        iapply BigAndL.bigAndL_cons.2
        isplit
        · -- the context done: give up
          simp only [chan.blockingClausePre]
          iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, chD, γD
          isplitr
          · ipureintro; rfl
          isplitr
          · iapply context.isContextDone_is_chan $$ HcD
          iapply context.isContextDone_receive _ _ _ _ $$ HcD
          iintro ⟨#HPD, #HCC⟩
          (try wp_auto)
          wp_apply HInc
          (try wp_auto)
          wp_apply HTrig $$ %_ %_ [Hcons Hesc]
          · iright; ileft; iexists γh; iframe Hcons; isplitr; (· ipureintro; rfl); iright; iexists g
            iexact Hesc
          (try wp_auto)
          wp_apply hED cctx _ $$ [HCC] as %cerr ⟨%Hcerr, #Hcerrv⟩
          · iframe #
          (try wp_auto)
          wp_apply hPE cerr start Hcerr $$ [Hrd] as %perr ⟨Hrd, %Hperr, #HaE⟩
          · iframe Hrd
            isplitl
            · iapply (isServerReqM_split _ _ _ _).2; iframe HsrvB; iexists v; iexact Hv
            iexact Hcerrv
          (try wp_auto)
          exit_err_q
        iapply BigAndL.bigAndL_cons.2
        isplit
        · -- the server stopped
          simp only [chan.blockingClausePre]
          iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, v.done, γdn
          isplitr
          · ipureintro; rfl
          isplitr
          · iapply ownBroadcastChan_is_chan $$ Hdn
          iapply broadcast_chan_receive _ _ _ _ _ $$ Hdn
          iintro ⟨-, -⟩
          (try wp_auto)
          exit_err_q
        iapply BigAndL.bigAndL_nil.2
        itrivial
      iintro ⟨%res, %e, %Hv, «$res0», «$res1», start, Hrd, HLg, Hard, Hpost⟩
      subst Hv
      (try wp_auto)
      wp_apply HGDec
      (try wp_auto)
      wp_apply Hcancel
      run_metrics
      iapply HΦ
      iframe Hrd HLg Hard Hpost
  · (try wp_auto)
    iapply HΦ
    iframe Hrd HLg Hard
    iright
    isplitr
    · ipureintro; exact ⟨rfl, by simp⟩
    iexact HaTMR

end proof

end EtcdGrove
end Perennial
