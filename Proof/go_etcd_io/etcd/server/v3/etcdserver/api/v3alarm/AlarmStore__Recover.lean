/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3alarm/AlarmStore__Recover.lean`. Lean-first
(no Rocq counterpart); D22 receiver epochs, S7c (2026-10-23).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore__Recover

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.Assumptions]

instance (priority := high) alarmStore_typeRepr_u' :
    TypeRepr v3alarm.AlarmStore.underlying v3alarm.AlarmStore :=
  go.type_repr_underlying (u := v3alarm.AlarmStore.underlying)

theorem v3alarm.AlarmStore.Recover.wp_proofS
    (hR : v3alarm.AlarmStore.restore.spec (GF := GF) (hG := hG)) :
    v3alarm.AlarmStore.Recover.specS (GF := GF) (hG := hG) := by
  intro a be0 abl lg be γB P W Pk qo S r Sb hS hRB hhas
  wp_start as ⟨#Ha, Hon, #Hbb, #Hbl, %Hlgnn, %Hablnn, #HB, Ho, Hwb, Hwb', Hpl, Htk, Hrb, %Hr, Hct⟩
  iunfold isAlarmStore at Ha
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply sync.Mutex.wp_Lock $$ [$Ha] as ⟨Hlocked, HR⟩
  iunfold alarmLockInv at HR
  icases HR with ⟨%tm, %S1, %ab, Htypes, -, Hbe⟩
  iunfold alarmBeOn at Hon
  icases Hon with ⟨%S0, Hon⟩
  iunfold alarmSt at Hon
  icases Hon with ⟨%abl0, %lg0, %tm0, %Hlg0, Hbe', #Hb0, #Hl0, Htypes', -⟩
  icombine Hbe Hbe' gives %Hab
  subst Hab
  icombine Htypes Htypes' gives %Htm
  subst Htm
  ihave Htypes : alarmTypesAddr a ↦ tm $$ [Htypes Htypes']
  · have h := ((typedPointsto_dfractional (GF := GF) (alarmTypesAddr a) tm).dfractional
      (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)).2
    rw [DFrac.op_own, Qp.half_add_half] at h
    iapply h
    iframe Htypes Htypes'
  ihave Hbe : alarmBeAddr a ↦ alarmBkIface abl0 $$ [Hbe Hbe']
  · have h := ((typedPointsto_dfractional (GF := GF) (alarmBeAddr a) (alarmBkIface abl0)).dfractional
      (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)).2
    rw [DFrac.op_own, Qp.half_add_half] at h
    iapply h
    iframe Hbe Hbe'
  (try wp_auto)
  wp_apply (wp_map_make1 (K := w32) (V := GoMap)
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmType.ty v3alarm.alarmSet.ty) as %tm' Hm'
  ihave Hm' := alarmMapAt_empty (DFrac.own 1) tm' $$ Hm'
  (try wp_auto)
  wp_apply hR a abl lg be (DFrac.own 1) γB P W Pk qo S r tm' Sb hS hRB hhas
    $$ [Hbe Htypes Hm' Ho Hwb Hwb' Hpl Htk Hrb Hct] as %err ⟨%Herr, Hbe, Htypes, Hm', Ho, Hpl, Htk, Hrb, Hct⟩
  · iframe #; iframe Hbe Htypes Hm' Ho Hwb Hwb' Hpl Htk Hrb Hct
    ipureintro; exact ⟨Hlgnn, Hablnn, Hr⟩
  icases ((typedPointsto_dfractional (GF := GF) (alarmBeAddr a) (alarmBkIface abl)).dfractional
      (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)).1 $$ [Hbe] with ⟨Hbe, Hbe'⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hbe
  icases ((typedPointsto_dfractional (GF := GF) (alarmTypesAddr a) tm').dfractional
      (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)).1 $$ [Htypes] with ⟨Htypes, Htypes'⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Htypes
  icases alarmMapAt_split tm' Sb $$ Hm' with ⟨Hm', Hm''⟩
  (try wp_auto)
  wp_apply sync.Mutex.wp_Unlock $$ [$Ha $Hlocked Htypes Hm' Hbe]
  · inext
    iunfold alarmLockInv
    iexists tm', Sb, alarmBkIface abl
    iframe Htypes Hm' Hbe
  (try wp_auto)
  iapply HΦ
  iframe Ho Hpl Htk Hrb Hct
  isplitr
  · ipureintro; exact Herr
  iunfold alarmSt
  iexists abl, lg, tm'
  iframe Hbe' Hbb Hbl Htypes' Hm''
  ipureintro; exact Hlgnn

/-- The empty instance (`Sb = []`), `AlarmStore.Recover.spec`. -/
theorem v3alarm.AlarmStore.Recover.wp_proof
    (hR : v3alarm.AlarmStore.restore.spec (GF := GF) (hG := hG)) :
    v3alarm.AlarmStore.Recover.spec (GF := GF) (hG := hG) := by
  intro a be0 abl lg be γB P W Pk qo S r hS hRB hhas
  iintro %Φ ⟨#H0, #H1, H2, #H3, #H4, %H5, %H6, #H7, H8, H9, H10, H11, H12, H13, %Hr, H14⟩ HΦ
  iapply (v3alarm.AlarmStore.Recover.wp_proofS hR a be0 abl lg be γB P W Pk qo S r [] hS hRB hhas)
    $$ [H2 H8 H9 H10 H11 H12 H13 H14] [HΦ]
  · iframe #; iframe H2 H8 H9 H10 H11 H12 H13 H14
    ipureintro; exact ⟨H5, H6, Hr, List.nodup_nil⟩
  inext
  iintro %err ⟨%Herr, Hst, Ho, Hpl, Htk, Hrb, Hct⟩
  iapply HΦ
  rw [show (∅ : backend.BktData) = alarmBk [] from rfl]
  iframe Ho Hpl Htk Hrb Hct
  isplitr
  · ipureintro; exact Herr
  iunfold alarmEmpty; iexact Hst

end proof

end EtcdGrove
end Perennial
