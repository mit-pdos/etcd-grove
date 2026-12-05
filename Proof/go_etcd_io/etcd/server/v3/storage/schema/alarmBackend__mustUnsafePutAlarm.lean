/-
Proof of `Spec/.../schema/alarmBackend__mustUnsafePutAlarm.lean`: `proto.Marshal` of the frozen member
(`proto.MarshalPb` at `etcdserverpb.AlarmMember`'s proved `PbCodecOk`), no error, then the caller's put
triple. Lean-first (alarm-noax, 2026-12-05).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.alarmBackend__mustUnsafePutAlarm
public import Spec.google_golang_org.protobuf.proto.MarshalPb

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

set_option goose.wp.extras true

theorem schema.alarmBackend.mustUnsafePutAlarm.wp_proof
    (hM : proto.MarshalPb.spec (GF := GF) (hG := hG))
    (hok : PbCodecOk (EtcdPb.pbAlarmMemC (GF := GF))) :
    schema.alarmBackend.mustUnsafePutAlarm.spec (GF := GF) (hG := hG) := by
  intro abl tx m c bk R Q huf
  wp_start_folded as ⟨#Hbk, #Hro, HR, #HPut⟩
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType
    go_etcd_io.etcd.server.v3.storage.schema.alarmBackend.ty) (m := go!"mustUnsafePutAlarm")]
  (try wp_call)
  ihave #Hpi : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  have hsz : EtcdPb.alarmMemSize c < 2 ^ 48 := by
    have := EtcdPb.alarmMemEnc_le c huf
    rw [EtcdPb.alarmMemEnc_length] at this
    omega
  have hMc := hM EtcdPb.pbAlarmMemC hok m c trivial hsz
  have henc : pbEncC (EtcdPb.pbAlarmMemC (GF := GF)) c = EtcdPb.alarmMemEnc c := rfl
  simp only [EtcdPb.pbAlarmMemC_ty, EtcdPb.pbAlarmMemC_roC, henc] at hMc
  wp_auto
  wp_apply hMc $$ [] as %d ⟨Hd, -, -⟩
  · iframe #
  ipersist Hd
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ipersist Hnil
  try wp_auto
  wp_bind (App (App (App (Val #(methods tx.ty go!"UnsafePut" tx.v)) (Val #bk)) (Val #d))
    (Val #slice.nil))
  iapply HPut $$ [HR]
  · iframe HR
    isplit
    · iexact Hd
    · iexact Hnil
  inext
  iintro HQ
  try wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
