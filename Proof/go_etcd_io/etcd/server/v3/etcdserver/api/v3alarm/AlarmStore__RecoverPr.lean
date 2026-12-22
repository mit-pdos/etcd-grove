/- Snapshot recovery keeps the writer's predicate on the rest buckets
when the alarm store creates its bucket and commits the new backend. -/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore__Recover
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore__restoreObs

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.Assumptions]

local instance (priority := high) alarmStore_typeRepr_recoverPr :
    TypeRepr v3alarm.AlarmStore.underlying v3alarm.AlarmStore :=
  go.type_repr_underlying (u := v3alarm.AlarmStore.underlying)

/-- Recover at a backend whose raw-map predicate permits creation of the alarm bucket. -/
abbrev v3alarm.AlarmStore.Recover.specPr : Prop :=
  ∀ (a be0 abl lg be : Loc) (γB : backend.BNames) (P : backend.BParams) (W Pk : IProp GF)
    (qo : Qp) (S : GoString → Prop) (r : GMap GoString backend.BktData) (Sb : AlarmSet)
    (Pr : GMap GoString backend.BktData → IProp GF) (PA : AlarmSet → Prop),
  S go!"alarm" → P.RB go!"alarm" = true → P.has mvcc.alarmBI → PA Sb →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm ∗
      isAlarmStore a PA ∗ alarmBeOn a be0 ∗
      alarmBkBeAddr abl ↦□ (interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #be :
          GoInterface) ∗
      alarmBkLgAddr abl ↦□ lg ∗ ⌜lg ≠ null⌝ ∗ ⌜abl ≠ null⌝ ∗
      backend.isBackend γB P W Pk be Pr ∗ backend.bOpen γB qo ∗ backend.wbTok γB ∗ backend.wbTok γB ∗
      backend.bkRPool γB P be ∗ threadTok ∗
      backend.rbPart γB S r ∗ ⌜(r.lookup go!"alarm").getD ∅ = alarmBk Sb ∧ Sb.Nodup⌝ ∗
      backend.rbClaimToks γB P (· = go!"alarm") ∗
      backend.rbUpdS Pr S r (r.insert go!"alarm" ((r.lookup go!"alarm").getD ∅)) }}
    (App (Val (a @!! go.GoType.PointerType v3alarm.AlarmStore.ty @!! go!"Recover"))
      (Val #(alarmBkIface abl)))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ alarmSt a be Sb ∗
      backend.bOpen γB qo ∗ backend.bkRPool γB P be ∗ threadTok ∗
      backend.rbOwnIn γB S (r.insert go!"alarm" (alarmBk Sb)) ∗ backend.rbClaimToks γB P (· = go!"alarm") }}

theorem v3alarm.AlarmStore.Recover.wp_proofPr
    (hR : v3alarm.AlarmStore.restore.specObs (GF := GF) (hG := hG)) :
    v3alarm.AlarmStore.Recover.specPr (GF := GF) (hG := hG) := by
  intro a be0 abl lg be γB P W Pk qo S r Sb Pr PA hS hRB hhas hPA
  wp_start as ⟨#Ha, Hon, #Hbb, #Hbl, %Hlgnn, %Hablnn, #HB, Ho, Hwb, Hwb', Hpl, Htk, Hrb, %Hr, Hct, Hupd⟩
  iunfold isAlarmStore at Ha
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  icases Ha with ⟨%γHa, #Ha⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Ha] as ⟨Hlocked, HR⟩
  iunfold alarmLockInv at HR
  icases HR with ⟨%tm, %S1, %ab, Htypes, -, Hbe, -⟩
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
  ihave Hcb : backend.alarmSyncObs γB P W Pk Pr be qo S (r.insert go!"alarm" (alarmBk Sb)) iprop(True) $$ []
  · iapply backend.alarmSyncObs_true
  wp_apply (hR a abl lg be (DFrac.own 1) γB P W Pk qo S r tm' Sb Pr iprop(True) hS hRB hhas)
    $$ [Hbe Htypes Hm' Ho Hwb Hwb' Hpl Htk Hrb Hct Hupd Hcb]
    as %err ⟨%Herr, Hbe, Htypes, Hm', Ho, Hpl, Htk, Hrb, -, Hct⟩
  · iframe #; iframe Hbe Htypes Hm' Ho Hwb Hwb' Hpl Htk Hrb Hct Hupd Hcb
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
    ipureintro; exact hPA
  (try wp_auto)
  iapply HΦ
  iframe Ho Hpl Htk Hrb Hct
  isplitr
  · ipureintro; exact Herr
  iunfold alarmSt
  iexists abl, lg, tm'
  iframe Hbe' Hbb Hbl Htypes' Hm''
  ipureintro; exact Hlgnn

end proof

end EtcdGrove
end Perennial
