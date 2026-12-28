/-
Proof of the spec of the same name (unit P3b). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaAlarmer__check
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.newBackendQuota
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Alarm
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NoSpaceRaise

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem v3rpc.quotaAlarmer.check.wp_proof
    (wp_newBackendQuota : v3rpc.newBackendQuota.spec (GF := GF) (hG := hG))
    (wp_MemberID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (wp_Alarm : EtcdServer.Alarm.spec (GF := GF) (hG := hG)) :
    v3rpc.quotaAlarmer.check.spec (GF := GF) (hG := hG) := by
  intro qa s ci cd md r rt S
  wp_start as ⟨#Hqa, Hrd, Hreq, #Hraise, HS, #Hctx, #Hrc, #Hmd⟩
  ihave #Pst : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  ihave #Pv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc $$ []
  · iPkgInit
  ihave Hinit : (go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.v3rpcInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pv
  icases Hinit with ⟨-, -, -, -, HiV, -⟩
  iunfold go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.interceptorVars at HiV
  icases HiV with ⟨#HnsV, -⟩
  iunfold go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.errVarSet at HnsV
  icases HnsV with ⟨%ens, #Hens, -⟩
  iunfold v3rpc.quotaAlarmerAt at Hqa
  icases Hqa with ⟨%name, %lg, %qb, #Hs, #Hname, #Hlg, #Hlgn, #Hqb⟩
  iunfold v3rpc.quotaRd at Hrd
  icases Hrd with ⟨Hlr, Hbr⟩
  iunfold v3rpc.quotaRaiseOk at Hraise
  icases Hraise with ⟨%mid, #Hmid, #Hraft⟩
  ihave #Hraft := Hraft $$ %ci %cd %md Hctx Hrc Hmd
  wp_auto
  -- (D22g (A)) the quota of the backend current at the check
  wp_apply wp_newBackendQuota s lg qb name $$ [Hlr Hbr] as %qv ⟨#Hiq, Hlr, Hbr⟩
  · iframe; iframe #
  iunfold apply.isQuota at Hiq
  icases Hiq with ⟨%qi, %Hqi, #HAv, -⟩
  subst Hqi
  wp_auto
  ihave #⟨%rm, #Hrm⟩ := storage.quotaReqOk_M rt r $$ Hreq
  wp_apply HAv $$ %rt %r %rm Hrm as %b -
  cases b
  · -- no room: raise the alarm, whatever its proposal answers, and refuse
    wp_auto
    wp_apply wp_MemberID s mid $$ []
    · iframe #
    (try wp_auto)
    iapply fupd_wp
    imod alarmReq_freeze_lit _ _ ⊤ $$ [«$r0»] with #HrF
    · iframe «$r0»; ipureintro; rfl
    imodintro
    (try wp_auto)
    wp_apply wp_Alarm s ci _ ⟨W32 1, W32 1, mid⟩ S (fun _ _ => S) $$ [HS] as %resp %err ⟨-, Hout⟩
    · iframe HS Hraft
      iexists raiseReqC mid
      isplitl []
      · iExactEq HrF; rfl
      ipureintro; exact ⟨rfl, rfl, rfl, raiseReqC_size mid⟩
    ihave HS : S $$ [Hout]
    · iunfold authEntryOut at Hout
      icases Hout with (⟨-, HS⟩ | ⟨-, HS⟩)
      · iexact HS
      · iexact HS
    (try wp_auto)
    iapply HΦ
    iunfold v3rpc.quotaRd
    iframe HS Hlr Hbr
    iunfold v3rpc.quotaErr
    iright
    iunfold txn.errVarIs
    iexists ens
    iframe Hens
    ipureintro; rfl
  · wp_auto
    iapply HΦ
    iunfold v3rpc.quotaRd
    iframe
    iunfold v3rpc.quotaErr
    ileft; ipureintro; rfl

end proof

end EtcdGrove
end Perennial
