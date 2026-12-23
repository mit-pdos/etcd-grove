/- The real raftRequest call for AlarmList, factored at the two alarm-specific
facts about the proposal protocol and the successful apply. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.maintenanceServer__Alarm
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__raftRequest
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Alarm
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.serverVersionAdapter__UpdateClusterVersion
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__monitorStorageVersion
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AlarmGetProp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.version.MonitorDefs
public import Proof.context.ReqKeys
public import Proof.google_golang_org.protobuf.proto.PbMsgAllocFrac

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1800000

noncomputable section

namespace Perennial.EtcdGrove.VerRefute

open Iris Iris.BI Iris.ProofMode Net EtcdPb
open go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver
open go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

abbrev alarmListRQ := irrAlarm ⟨W32 0, W32 99, W64 0⟩

/-- In the no-alarm workload a GET of all alarms can be proposed at any time. -/
def alarmListProposable (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) : Prop :=
  ∀ on tok, ⊢ reqPropOkMC ρ.kv.au ρ.raft ρ.kv (hdrBoundM on s E tok)
      alarmListRQ (fun _ _ => iprop(True))

/-- The caller owns the fresh response while filling its header. -/
def alarmListApplied (E : apply.AEnv GF) (ρ : ReqNames) : Prop :=
  ∀ hm resp L,
    appliedOkM ρ.kv.au E ρ (apply.withHeader alarmListRQ hm) [] resp L ⊢ |={⊤}=>
      ∃ l : Loc, ⌜resp = interface.mkOk (go.GoType.PointerType etcdserverpb.AlarmResponse.ty) #l⌝ ∗
        v3rpc.alarmGetReply l

/-- A GET owns a sized protobuf. Freeze its empty Alarms slice and allocate
its hidden-field invariant. Only the RPC will write the header. -/
theorem alarmGetReply_of_owned (l : Loc) :
    alarmRespOwnC (GF := GF) l ⟨none, [], []⟩ ⊢ |={⊤}=> v3rpc.alarmGetReply l := by
  unfold alarmRespOwnC alarmRespOwnP v3rpc.alarmGetReply
  simp only [optHdr]
  iintro ⟨%sc, %ph, %ss, %ps, %v, Hl, %Hv, %Hph, ⟨%ds, Hsl⟩, Hps, ⟨%du, Hu⟩⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  ihave %Hlen := BigSepL2.bigSepL2_length $$ Hps
  have hnil : ps = [] := List.eq_nil_of_length_eq_zero Hlen
  subst ps
  rcases v with ⟨st, hd, als, us, sz⟩
  simp only at Hv ⊢
  obtain ⟨hhd, hals, hsz, -⟩ := Hv
  subst hd als sz ph
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Alarms with #Hals
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  imod pbMsg_alloc_frac etcdserverpb.AlarmResponse l st sc us [] du ⊤ (ufWire_nil _)
    $$ [state sizeCache unknownFields Hu] with #Hpb
  · iframe
  imodintro
  iframe Header Hpb
  isplitr
  · ipureintro; exact Hn
  iexists ss
  iframe Hals Hsl

/-- Auth-off stamping is independent of the caller's metadata. An Alarm
read neither stamps a primary nor updates member attributes. -/
theorem alarmListProposable_of_req (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (hau : ρ.kv.au = false)
    (hp : ⊢ reqPropOk (GF := GF) ρ.kv alarmListRQ (fun _ => iprop(True))) :
    alarmListProposable s E ρ := by
  intro on tok
  rw [hau]
  iapply reqPropOkMC_intro
  unfold reqPropOkM
  isplitl []
  · unfold primaryStamp
    rw [ite_eq_right (by show apply.dispatchKind alarmListRQ ≠ .leasePrimary; decide)]
    itrivial
  isplitl []
  · iexists fun _ : List EntryModel => (iprop(True) : IProp GF)
    isplitl []
    · iapply hp
    ipureintro; rfl
  ipureintro; exact attrIdOk_of_kind _ _ (by decide)

/-- The only fact used about dispatch is the reply of an Alarm GET. -/
theorem alarmListApplied_of_dispatch (E : apply.AEnv GF) (ρ : ReqNames)
    (hd : ∀ hm log skip resp err o,
      apply.dispatchAnswer (GF := GF) (apply.withHeader alarmListRQ hm) log skip resp err null o ⊢
      ∃ l : Loc, ⌜resp = interface.mkOk (go.GoType.PointerType etcdserverpb.AlarmResponse.ty) #l ∧
        err = GoInterface.nil⌝ ∗ alarmRespOwnC l ⟨none, [], []⟩) :
    alarmListApplied E ρ := by
  intro hm resp L
  unfold appliedOkM
  iintro ⟨%x, %x', %o, %skip, -, Hd, -⟩
  icases hd hm x.log skip resp GoInterface.nil o $$ Hd with ⟨%l, %hr, Hown⟩
  imod alarmGetReply_of_owned l $$ Hown with Hrep
  imodintro
  iexists l; iframe Hrep
  ipureintro; exact hr.1

theorem alarmListGet (hprop : ∀ γk : KVNames,
    ⊢ reqPropOk (GF := GF) γk (irrAlarm ⟨W32 0, W32 99, W64 0⟩) (fun _ => iprop(True)))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (hau : ρ.kv.au = false) :
    alarmListProposable s E ρ ∧ alarmListApplied E ρ := by
  refine ⟨alarmListProposable_of_req s E ρ hau (hprop ρ.kv), alarmListApplied_of_dispatch E ρ ?_⟩
  intro hm log skip resp err o
  iintro H; iExactEq H; rfl

abbrev alarmReaders (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(srvLeadTimeReader s ∗ E.RD)

/-- The guard has authenticated before this call. The proposal's own
auth token comes from the decoded metadata on the same gRPC context. -/
theorem alarmListRaft (hRR : EtcdServer.raftRequest.spec (GF := GF))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (A : v3rpc.KVAns GF)
    (hprop : alarmListProposable s E ρ) (happly : alarmListApplied E ρ)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (tok : Option GoString) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isServerReqM ρ.kv.au s E ρ ∗ □ (|==> idCred ρ.ids 1) ∗
      context.isContext ci cd ∗ grpcRunCtx ci ∗ auth.ctxToken (GoInterface.ok ci) tok ⊢
    authRaftOk s ci alarmListRQ etcdserverpb.AlarmResponse.ty
      iprop(alarmReaders s E ∗ A.revR) (v3rpc.alarmGetResult iprop(alarmReaders s E ∗ A.revR)) := by
  iintro ⟨#Hp, #Hsrv, #Hid, #Hctx, #Hrc, #Htok⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #Hlib := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrc
  ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrc
  ihave #HtokR : □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ci) tok) $$ []
  · iintro !> -; iexact Htok
  iunfold authRaftOk
  iintro %p !> %Φ ⟨⟨⟨Hrd, Hard⟩, HR⟩, Hirr, Hh⟩ HΦ
  imod Hid with Hcred
  imod (v3rpc.kvLogLb_nil (GF := GF) E.γs) with #HF
  ihave Hperm := hprop true tok
  iapply wp_fupd
  wp_apply hRR s E ρ ci cd tok p alarmListRQ (fun _ _ => iprop(True)) [] rfl
    (apply.irrDepthOk_of_txn_none rfl) $$ [Hrd Hard Hcred Hirr Hh Hperm]
      as %resp %err ⟨Hrd, Hard, Hres⟩
  · iframe # Hrd Hard Hcred Hirr Hh
  icases Hres with (⟨%Herr, %hm, %rq', %L, %Hwire, -, Hok, -⟩ | ⟨⟨%Hre, %Hne⟩, #HaE, -⟩)
  · subst err; subst rq'
    imod happly hm resp L $$ Hok with ⟨%l, %Hl, Hreply⟩
    imodintro
    iapply HΦ
    isplitl []
    · iapply applyErrIs_nil
    ileft
    isplitr
    · ipureintro; rfl
    iexists l
    isplitr
    · ipureintro; exact Hl
    unfold v3rpc.alarmGetResult alarmReaders
    iframe Hrd Hard HR
    iintro -; iexact Hreply
  · imodintro
    iapply HΦ
    iframe HaE
    iright
    isplitr
    · ipureintro; exact ⟨Hre, Hne⟩
    unfold v3rpc.alarmGetResult alarmReaders
    iframe Hrd Hard HR
    iintro %h; exact (Hne h).elim

/-- Step 1: the version `3.7.0` meets `UpdateClusterVersion.spec`'s pure premise. -/
theorem ver37 : apply.semverValid go!"3.7.0" ∧ apply.semverAtMostServer go!"3.7.0" := by
  refine ⟨by decide, ⟨W64 3, W64 7, W64 0, go!"", go!"", go!"3.7.0"⟩,
    ⟨W64 3, W64 8, W64 0, go!"alpha.0", go!"", apply.serverVersionStr⟩, ?_, ?_, ?_, ?_⟩
  · unfold semver.parse
    rw [show semver.parseFields go!"3.7.0" = some (W64 3, W64 7, W64 0, go!"", go!"") by decide]; rfl
  · unfold semver.parse
    rw [show semver.parseFields apply.serverVersionStr = some (W64 3, W64 8, W64 0, go!"alpha.0", go!"") by decide]; rfl
  · intro o
    simp only [semver.lessThan, semver.compare]
    decide
  · have hd : ∀ n : w64, (_root_.Perennial.fmt.decimal (uint.Z n)).length ≤ 20 := by
      intro n
      rw [_root_.Perennial.fmt.decimal_of_nonneg (by word)]
      exact _root_.Perennial.fmt.length_decimalNat_le _ 20 (by omega) (by word)
    have h1 := hd (W64 3)
    have h2 := hd (W64 7)
    have h3 := hd (W64 0)
    simp only [semver.render, List.length_append, ↓reduceIte, List.length_nil]
    have h4 : (go!"." : GoString).length = 1 := rfl
    omega

/-- **The program `go s.monitorStorageVersion()`, `va.UpdateClusterVersion("3.7.0")`, `s.Alarm(ctx, r)` is safe by the specs**: `r` is an `AlarmRequest{Action: GET, Alarm: 99}`. The premises are
those of the server's own goroutines and of its RPC handler's `Alarm`, none about the version or the alarm type. -/
theorem prog_safe [_root_.Perennial.context.Assumptions] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.os.Assumptions]
    (hRR : EtcdServer.raftRequest.spec (GF := GF))
    (hAl : EtcdServer.Alarm.spec (GF := GF) (hG := hG))
    (hUCV : serverVersionAdapter.UpdateClusterVersion.spec (GF := GF) (hG := hG))
    (s va r : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (γg : GoNames) (γp : WTNames) (rr : GName)
    (A : v3rpc.KVAns GF) (hau : ρ.kv.au = false)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (tok : Option GoString) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      -- `monitorStorageVersion`'s
      (isServerReqM ρ.kv.au s E ρ ∗ srvLoggerOk s ∗ srvSVRes s E ∗ srvWTPool E γp ∗
        dghostVar γp.reg DFrac.discard (some rr) ∗ ownToks rr 1 ∗ raftPool (srvLgReader s) ∗ levelTok 1) ∗
      -- `UpdateClusterVersion`'s, as the cluster version's monitor has them
      (structFieldRef serverVersionAdapter go!"EtcdServer" va ↦□ s ∗
        srvMonitorPermitM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvRevokeBuilt s E ∗
        □ (|==> idCred ρ.ids 1) ∗ srvWgReaderAt s γg ∗ levelTok 1) ∗
      -- `Alarm`'s, as the RPC handler has them
      (apply.alarmRequestIs r ⟨W32 0, W32 99, W64 0⟩ ∗ apply.ufRoIs etcdserverpb.AlarmRequest r ∗
        context.isContext ci cd ∗ grpcRunCtx ci ∗ auth.ctxToken (GoInterface.ok ci) tok ∗ alarmReaders s E ∗ A.revR) ⊢
    WP (Fork (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"monitorStorageVersion")) (Val #())) ;;
      App (Val (va @!! go.GoType.PointerType serverVersionAdapter.ty @!! go!"UpdateClusterVersion")) (Val #(go!"3.7.0" : GoString)) ;;
      App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Alarm")) (Val #(GoInterface.ok ci))) (Val #r)) {{ fun _ => iprop(True) }} := by
  iintro ⟨#Hp, ⟨#Hq, #Hlg, Hsv, Hwt, #Hreg, Hrr, #HrP, G1⟩, ⟨#Hva, #Hperm, #Hrd, #Hrvk, #Hid, Hwg, G2⟩,
    ⟨#Hr, #Huf, #Hctx, #Hrc, #Htok, Hrds, HrevR⟩⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  obtain ⟨hprop, happly⟩ := alarmListGet (GF := GF) (sem := sem) (hG := hG)
    (fun γk => reqPropOk_alarmGet (GF := GF) (sem := sem) (hG := hG) γk ⟨W32 0, W32 99, W64 0⟩ rfl) s E ρ hau
  ihave Hraft := alarmListRaft hRR s E ρ A hprop happly ci cd tok $$ []
  · iframe #
  wp_apply wp_fork $$ [Hsv Hwt Hrr G1]
  · wp_apply EtcdServer.monitorStorageVersion.wp_proof ρ.kv.au s E ρ γp rr $$ [Hsv Hwt Hrr G1] as -
    · iframe # Hsv Hwt Hrr G1
    ipureintro; exact isPanic_intoVal ()
  wp_apply hUCV ρ.kv.au va s go!"3.7.0" E ρ γr γg $$ [Hwg G2] as -
  · iframe #; iframe Hwg G2
    ipureintro; exact ⟨rfl, ver37⟩
  wp_apply hAl s ci r ⟨W32 0, W32 99, W64 0⟩ iprop(alarmReaders s E ∗ A.revR)
    (v3rpc.alarmGetResult iprop(alarmReaders s E ∗ A.revR)) $$ [Hrds HrevR Hraft] as %resp %err -
  · iframe # Hrds HrevR Hraft
  itrivial

#print axioms prog_safe
#print axioms ver37

end Perennial.EtcdGrove.VerRefute

end
