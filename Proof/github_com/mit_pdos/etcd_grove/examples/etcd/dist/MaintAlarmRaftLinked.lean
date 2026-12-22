/- The real raftRequest call for AlarmList, factored at the two alarm-specific
facts about the proposal protocol and the successful apply. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.maintenanceServer__Alarm
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__raftRequest
public import Proof.context.ReqKeys
public import Proof.google_golang_org.protobuf.proto.PbMsgAllocFrac

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1800000

noncomputable section

namespace Perennial.EtcdGrove.CorruptionCheck

open Iris Iris.BI Iris.ProofMode Net EtcdPb
open go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver
open go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

abbrev alarmListRQ := irrAlarm v3rpc.alarmListModel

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
    ⊢ reqPropOk (GF := GF) γk (irrAlarm ⟨W32 0, W32 0, W64 0⟩) (fun _ => iprop(True)))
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
  ihave Hperm := and_intro (PROP := IProp GF) true_intro .rfl $$ Hperm
  iapply wp_fupd
  wp_apply hRR s E ρ ci cd tok p alarmListRQ (fun _ _ => iprop(True)) iprop(True) [] rfl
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

end Perennial.EtcdGrove.CorruptionCheck

end
