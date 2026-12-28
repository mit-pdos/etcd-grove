/- The real raftRequest call of an alarm request the server admits (a GET, an ACTIVATE of NOSPACE, a DEACTIVATE). -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.maintenanceServer__Alarm
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__raftRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AlarmGetProp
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

/-- **Where the alarm set of a reply stands**: it is the set of the committed log `L` before the request. -/
def alarmAt (ρ : ReqNames) (S : AlarmSet) : IProp GF :=
  iprop(∃ L : List EntryModel, ⌜S = kvAlarms ρ.kv.c0 L⌝ ∗ srvRLogLb ρ.raft L)

instance alarmAt_persistent (ρ : ReqNames) (S : AlarmSet) : Persistent (alarmAt (GF := GF) ρ S) := by
  unfold alarmAt; infer_instance

/-- The answer owns a sized protobuf. Freeze its Alarms slice and allocate
its hidden-field invariant. Only the RPC will write the header. -/
theorem alarmReplyAt_of_owned (am : apply.AlarmModel) (W : AlarmSet → IProp GF) (S : AlarmSet) (l : Loc)
    (ms : List AlarmMemC) (hms : alarmMemsOk am S ms) :
    alarmRespOwnC (GF := GF) l ⟨none, ms, []⟩ ∗ W S ⊢ |={⊤}=> v3rpc.alarmReplyAt am W l := by
  unfold alarmRespOwnC alarmRespOwnP v3rpc.alarmReplyAt
  simp only [optHdr]
  iintro ⟨⟨%sc, %ph, %ss, %ps, %v, Hl, %Hv, %Hph, ⟨%ds, Hsl⟩, #Hps, ⟨%du, Hu⟩⟩, HW⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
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
  iexists ss, ps, ms, S
  iframe Hals Hsl Hps HW
  ipureintro; exact hms

abbrev alarmReaders (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(srvLeadTimeReader s ∗ E.RD)

/-- The guard has authenticated before this call. The proposal's own
auth token comes from the decoded metadata on the same gRPC context. A DEACTIVATE is proposed with the right
to disarm spent (`disarmPropOk`). -/
theorem alarmRaft (hRR : EtcdServer.raftRequest.spec (GF := GF))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (A : v3rpc.KVAns GF)
    (am : apply.AlarmModel) (ha : apply.alarmActOk am)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (tok : Option GoString) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isServerReqM ρ.kv.au s E ρ ∗ □ (|==> idCred ρ.ids 1) ∗
      context.isContext ci cd ∗ grpcRunCtx ci ∗ auth.ctxToken (GoInterface.ok ci) tok ∗ disarmPropOk ρ.kv (irrAlarm am) ⊢
    authRaftOk s ci (irrAlarm am) etcdserverpb.AlarmResponse.ty
      iprop(alarmReaders s E ∗ A.revR) (v3rpc.alarmResult am (alarmAt ρ) iprop(alarmReaders s E ∗ A.revR)) := by
  iintro ⟨#Hp, #Hsrv, #Hid, #Hctx, #Hrc, #Htok, #Hdz⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #Hlib := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrc
  ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrc
  ihave #HtokR : □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ci) tok) $$ []
  · iintro !> -; iexact Htok
  iunfold authRaftOk
  iintro %p !> %Φ ⟨⟨⟨Hrd, Hard⟩, HR⟩, Hirr⟩ HΦ
  imod Hid with Hcred
  imod (v3rpc.kvLogLb_nil (GF := GF) E.γs) with #HF
  iapply wp_fupd
  wp_apply hRR s E ρ ci cd tok p (irrAlarm am) (fun _ _ => iprop(True)) iprop(True) [] rfl
    (apply.irrDepthOk_of_txn_none rfl) $$ [Hrd Hard Hcred Hirr]
      as %resp %err ⟨Hrd, Hard, Hres⟩
  · iframe # Hrd Hard Hcred Hirr
    isplit
    · itrivial
    iapply reqPropOkMC_alarm _ _ _ _ _ ha $$ Hdz
  icases Hres with (⟨%Herr, %hm, %rq', %L, %Hwire, #HL, Hok, -⟩ | ⟨⟨%Hre, %Hne⟩, #HaE, -⟩)
  · subst err; subst rq'
    ihave ⟨%l, %ms, %h, Hown⟩ := appliedOkM_alarm ρ.kv.au E ρ (apply.withHeader (irrAlarm am) hm) [] resp L am
      (dispatchKind_irrAlarm am) rfl $$ Hok
    imod alarmReplyAt_of_owned am (alarmAt ρ) (kvAlarms ρ.kv.c0 L) l ms h.2 $$ [Hown] with Hreply
    · iframe Hown
      iunfold alarmAt
      iexists L
      iframe HL; ipureintro; rfl
    imodintro
    iapply HΦ
    isplitl []
    · iapply applyErrIs_nil
    ileft
    isplitr
    · ipureintro; rfl
    iexists l
    isplitr
    · ipureintro; exact h.1
    unfold v3rpc.alarmResult alarmReaders
    iframe Hrd Hard HR
    iintro -; iexact Hreply
  · imodintro
    iapply HΦ
    iframe HaE
    iright
    isplitr
    · ipureintro; exact ⟨Hre, Hne⟩
    unfold v3rpc.alarmResult alarmReaders
    iframe Hrd Hard HR
    iintro %h; exact (Hne h).elim

end Perennial.EtcdGrove.CorruptionCheck

end
