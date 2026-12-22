/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3alarm/NewAlarmStore.lean` (alarm-noax,
2026-12-05; a trust-boundary axiom from unit N4, 2026-10-17, until then): `NewAlarmStore`'s body (the
store allocated with an empty map, `restore` over the empty alarm bucket, the store's mutex made with
its lock invariant), and the store's apply contract `alarmApplyOk` from the proved `Get`, `Activate`
and `Deactivate`, the write right lending the alarm bucket's part (`srvRestRW_alarmLens`). Lean-first
(no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.NewAlarmStoreObs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore__restoreObs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore__Get
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore__Activate
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore__Deactivate
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MemberBkts

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The boot state of the rest buckets has the alarm bucket. -/
theorem restBootBk_alarm : (restBootBk.lookup go!"alarm").isSome = true := by
  unfold restBootBk
  rw [GMap.lookup_insert_ne _ _ (by decide), GMap.lookup_insert_ne _ _ (by decide),
    GMap.lookup_insert_ne _ _ (by decide), GMap.lookup_insert_ne _ _ (by decide),
    GMap.lookup_insert_ne _ _ (by decide), GMap.lookup_insert_ne _ _ (by decide),
    GMap.lookup_insert]
  rfl

/-- **The tracked buckets' write right lends the alarm bucket's part** (present: the write right's
buckets are, `restPresent`), given back at any buckets keeping it present (as `srvRestRWH_lessorLens`
lends the lease bucket's; #89 step 1c-A: through `srvRestRW_lend`, the auth buckets kept idle). -/
theorem srvRestRW_alarmLens (γB : backend.BNames) :
    srvRestRW (GF := GF) γB ⊢ ∃ r : GMap GoString backend.BktData,
      backend.rbPart γB (· = go!"alarm") r ∗ ⌜(r.lookup go!"alarm").isSome⌝ ∗
      (∀ r' : GMap GoString backend.BktData, ⌜(r'.lookup go!"alarm").isSome⌝ -∗
        backend.rbPart γB (· = go!"alarm") r' -∗ srvRestRW γB) := by
  iintro Hrw
  ihave ⟨%r, Hl, %Hpr, Hback⟩ := srvRestRW_lend (GF := GF) γB (· = go!"alarm") [go!"alarm"]
    (fun n => by simp) (fun n hn => by subst hn; unfold auth.authBkts; decide) $$ Hrw
  iexists r
  iframe Hl
  isplitr
  · ipureintro; exact Hpr go!"alarm" restBootBk_alarm
  iintro %r' %hr' Hl'
  iapply Hback $$ %r' [] Hl'
  ipureintro
  intro n hn; subst hn; exact hr'

/-- **The store's apply contract** (`alarmApplyOk`) from its lock and the proved `Get`, `Activate` and
`Deactivate`: at a backend `d` whose table has the alarm bucket, the write right lending the tracked
buckets' half and the user's half of `a.be`, each write takes the alarm bucket's part from it and gives
it back. -/
theorem alarmApplyOk_of
    (hGet : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG))
    (hAct : v3alarm.AlarmStore.Activate.spec (GF := GF) (hG := hG))
    (hDea : v3alarm.AlarmStore.Deactivate.spec (GF := GF) (hG := hG)) (a : Loc) (hann : a ≠ null)
    (PA : AlarmSet → Prop) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm ∗
      isAlarmStore a PA ⊢ alarmApplyOk a PA := by
  iintro ⟨#Hpkg, #Hst⟩
  iunfold alarmApplyOk
  isplitr
  · ipureintro; exact hann
  iintro !> %hPA %d %W %Pk %f %RW #HB #Hhook %Hf %Hhas #Hlens
  iunfold apply.isAlarmStore
  isplitr
  · ipureintro; exact hann
  isplitr
  · iintro !> %at' %Φ !> - HΦ
    iapply hGet a PA at' none $$ [] [HΦ]
    · iframe #
      (try itrivial)
    inext
    iintro %sl -
    iapply HΦ
    (try itrivial)
  isplitr
  · iintro !> %id %at' %B %Pre %Q %Post %Φ !> ⟨%Hat, Hcs, Hwt, Hrt, HBt, HRW⟩ HΦ
    iunfold srvBkTie at HBt
    icases HBt with %HBd
    subst HBd
    iunfold rwLens at Hlens
    ihave ⟨⟨Hrr, Hon⟩, Hback⟩ := Hlens $$ HRW
    ihave ⟨%r, Hpart, %Hrs, Hrback⟩ := srvRestRW_alarmLens _ $$ Hrr
    iunfold alarmBeOn at Hon
    icases Hon with ⟨%gm, Hon⟩
    iapply hAct a id at' _ W Pk f Pre Q Post gm r PA Hat Hrs Hhas (hPA gm (id, at')).1 $$ [Hon Hcs Hwt Hrt Hpart] [Hback Hrback HΦ]
    · iframe #; iframe Hon Hcs Hwt Hrt Hpart; ipureintro; exact Hf
    inext
    iintro %m ⟨HPP, Hrt, Hon, -, Hm, %bk', Hpart, %Hbk'⟩
    ihave Hon := alarmSt_beOn a _ _ $$ Hon
    iapply HΦ
    iframe HPP Hrt
    isplitr
    · iunfold srvBkTie; ipureintro; rfl
    isplitl [Hm]
    · iright; iexact Hm
    iapply Hback
    isplitl [Hrback Hpart]
    · iapply Hrback $$ %bk' [] Hpart
      ipureintro; exact Hbk'.1
    · iexact Hon
  isplitr
  · iintro !> %id %at' %B %Pre %Q %Post %Φ !> ⟨Hcs, Hwt, Hrt, HBt, HRW⟩ HΦ
    iunfold srvBkTie at HBt
    icases HBt with %HBd
    subst HBd
    iunfold rwLens at Hlens
    ihave ⟨⟨Hrr, Hon⟩, Hback⟩ := Hlens $$ HRW
    ihave ⟨%r, Hpart, %Hrs, Hrback⟩ := srvRestRW_alarmLens _ $$ Hrr
    iunfold alarmBeOn at Hon
    icases Hon with ⟨%gm, Hon⟩
    iapply hDea a id at' _ W Pk f Pre Q Post gm r PA Hrs Hhas (hPA gm (id, at')).2 $$ [Hon Hcs Hwt Hrt Hpart] [Hback Hrback HΦ]
    · iframe #; iframe Hon Hcs Hwt Hrt Hpart; ipureintro; exact Hf
    inext
    iintro %m ⟨HPP, Hrt, Hon, Hm, %bk', Hpart, %Hbk'⟩
    ihave Hon := alarmSt_beOn a _ _ $$ Hon
    ihave Hm : iprop(⌜m = null⌝ ∨ apply.alarmMemberIs (GF := GF) m) $$ [Hm]
    · icases Hm with (%Hm | ⟨-, -, Hm⟩)
      · ileft; ipureintro; exact Hm.1
      · iright; iexact Hm
    iapply HΦ
    iframe HPP Hrt
    isplitr
    · iunfold srvBkTie; ipureintro; rfl
    isplitl [Hm]
    · iexact Hm
    iapply Hback
    isplitl [Hrback Hpart]
    · iapply Hrback $$ %bk' [] Hpart
      ipureintro; exact Hbk'.1
    · iexact Hon
  · iintro !> %at' %rs %Φ !> Hro _
    iexfalso; iexact Hro

theorem v3alarm.NewAlarmStore.wp_proof
    (hR : v3alarm.AlarmStore.restore.spec (GF := GF) (hG := hG))
    (hGet : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG))
    (hAct : v3alarm.AlarmStore.Activate.spec (GF := GF) (hG := hG))
    (hDea : v3alarm.AlarmStore.Deactivate.spec (GF := GF) (hG := hG)) :
    v3alarm.NewAlarmStore.spec (GF := GF) (hG := hG) := by
  intro lg ab abl d W Pk qo S r Sb PA hS hhas hPA
  wp_start as ⟨%Hlgnn, %Hab, %Hablnn, #Habbe, #Hablg, #HB, Ho, Hwb1, Hwb2, Hpl, Htk, Hrb, %Hr,
    Hct⟩
  subst Hab
  ihave #Hpkg : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm $$ []
  · iPkgInit
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_auto
  -- `lg` is not nil: no `zap.NewNop()`
  rw [decide_eq_false Hlgnn]
  (try wp_auto)
  wp_apply (wp_map_make1 (K := w32) (V := GoMap)
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmType.ty v3alarm.alarmSet.ty) as %tm Hm
  ihave Hm := alarmMapAt_empty (DFrac.own 1) tm $$ Hm
  (try wp_auto)
  -- the store `&AlarmStore{lg, types, be}` (`wp_auto`'s `$r0`), its fields apart
  ihave %Hann := typedPointsto_not_null _ _ _ $$ «$r0»
  (try irename lg => Hlgloc)
  (try irename be => Hbeloc)
  iStructNamed «$r0»
  (try wp_auto)
  wp_apply +noauto (hR «$r0_ptr» abl lg d.be (DFrac.own 1) d.γB d.P W Pk qo S r tm Sb hS
      (schema.kb_RB d go!"alarm" (by decide)) hhas)
    $$ [be types Hm Ho Hwb1 Hwb2 Hpl Htk Hrb Hct]
    as %err ⟨%Herr, Hbe, Htypes, Hm, Ho, Hpl, Htk, Hrb, Hct⟩
  · iframe #; iframe be types Hm Ho Hwb1 Hwb2 Hpl Htk Hrb Hct
    ipureintro; exact ⟨Hlgnn, Hablnn, Hr⟩
  -- the halves: the lock's and the user's
  icases ((typedPointsto_dfractional (GF := GF) (alarmBeAddr «$r0_ptr») (alarmBkIface abl)).dfractional
      (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)).1 $$ [Hbe] with ⟨Hbe, Hbe'⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hbe
  icases ((typedPointsto_dfractional (GF := GF) (alarmTypesAddr «$r0_ptr») tm).dfractional
      (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)).1 $$ [Htypes] with ⟨Htypes, Htypes'⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Htypes
  icases alarmMapAt_split tm Sb $$ Hm with ⟨Hm, Hm'⟩
  -- the store's mutex, with its lock invariant at the empty map
  imod sync.init_Mutex (alarmLockInv (GF := GF) «$r0_ptr» PA) ⊤ (alarmMuAddr «$r0_ptr») $$ mu [Htypes Hm Hbe] with #Hmu
  · inext
    iunfold alarmLockInv
    iexists tm, Sb, alarmBkIface abl
    iframe Htypes Hm Hbe
    ipureintro; exact hPA
  ihave #Hst : isAlarmStore (GF := GF) «$r0_ptr» PA $$ []
  · iunfold isAlarmStore; iexact Hmu
  (try wp_auto)
  iapply HΦ
  iframe Ho Hpl Htk Hrb Hct
  isplitr
  · ipureintro; exact ⟨Herr, Hann⟩
  iframe Hst
  isplitl [Hbe' Htypes' Hm']
  · iunfold alarmSt
    iexists abl, lg, tm
    iframe Hbe' Habbe Hablg Htypes' Hm'
    ipureintro; exact Hlgnn
  iapply alarmApplyOk_of hGet hAct hDea «$r0_ptr» Hann PA
  iframe #

theorem v3alarm.NewAlarmStore.wp_proofObs
    (hR : v3alarm.AlarmStore.restore.specObs (GF := GF) (hG := hG))
    (hGet : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG))
    (hAct : v3alarm.AlarmStore.Activate.spec (GF := GF) (hG := hG))
    (hDea : v3alarm.AlarmStore.Deactivate.spec (GF := GF) (hG := hG)) :
    v3alarm.NewAlarmStore.specObs (GF := GF) (hG := hG) := by
  intro lg ab abl d W Pk qo S r Sb Pr Q PA hS hhas hPA
  wp_start as ⟨%Hlgnn, %Hab, %Hablnn, #Habbe, #Hablg, #HB, Ho, Hwb1, Hwb2, Hpl, Htk, Hrb, %Hr,
    Hct, Hupd, Hcb⟩
  subst Hab
  ihave #Hpkg : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm $$ []
  · iPkgInit
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_auto
  -- `lg` is not nil: no `zap.NewNop()`
  rw [decide_eq_false Hlgnn]
  (try wp_auto)
  wp_apply (wp_map_make1 (K := w32) (V := GoMap)
    go_etcd_io.etcd.api.v3.etcdserverpb.AlarmType.ty v3alarm.alarmSet.ty) as %tm Hm
  ihave Hm := alarmMapAt_empty (DFrac.own 1) tm $$ Hm
  (try wp_auto)
  -- the store `&AlarmStore{lg, types, be}` (`wp_auto`'s `$r0`), its fields apart
  ihave %Hann := typedPointsto_not_null _ _ _ $$ «$r0»
  (try irename lg => Hlgloc)
  (try irename be => Hbeloc)
  iStructNamed «$r0»
  (try wp_auto)
  wp_apply +noauto (hR «$r0_ptr» abl lg d.be (DFrac.own 1) d.γB d.P W Pk qo S r tm Sb Pr Q hS
      (schema.kb_RB d go!"alarm" (by decide)) hhas)
    $$ [be types Hm Ho Hwb1 Hwb2 Hpl Htk Hrb Hct Hupd Hcb]
    as %err ⟨%Herr, Hbe, Htypes, Hm, Ho, Hpl, Htk, Hrb, HQ, Hct⟩
  · iframe #; iframe be types Hm Ho Hwb1 Hwb2 Hpl Htk Hrb Hct Hupd Hcb
    ipureintro; exact ⟨Hlgnn, Hablnn, Hr⟩
  -- the halves: the lock's and the user's
  icases ((typedPointsto_dfractional (GF := GF) (alarmBeAddr «$r0_ptr») (alarmBkIface abl)).dfractional
      (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)).1 $$ [Hbe] with ⟨Hbe, Hbe'⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hbe
  icases ((typedPointsto_dfractional (GF := GF) (alarmTypesAddr «$r0_ptr») tm).dfractional
      (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)).1 $$ [Htypes] with ⟨Htypes, Htypes'⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Htypes
  icases alarmMapAt_split tm Sb $$ Hm with ⟨Hm, Hm'⟩
  -- the store's mutex, with its lock invariant at the empty map
  imod sync.init_Mutex (alarmLockInv (GF := GF) «$r0_ptr» PA) ⊤ (alarmMuAddr «$r0_ptr») $$ mu [Htypes Hm Hbe] with #Hmu
  · inext
    iunfold alarmLockInv
    iexists tm, Sb, alarmBkIface abl
    iframe Htypes Hm Hbe
    ipureintro; exact hPA
  ihave #Hst : isAlarmStore (GF := GF) «$r0_ptr» PA $$ []
  · iunfold isAlarmStore; iexact Hmu
  (try wp_auto)
  iapply HΦ
  iframe Ho Hpl Htk Hrb HQ Hct
  isplitr
  · ipureintro; exact ⟨Herr, Hann⟩
  iframe Hst
  isplitl [Hbe' Htypes' Hm']
  · iunfold alarmSt
    iexists abl, lg, tm
    iframe Hbe' Habbe Hablg Htypes' Hm'
    ipureintro; exact Hlgnn
  iapply alarmApplyOk_of hGet hAct hDea «$r0_ptr» Hann PA
  iframe #

end proof

end EtcdGrove
end Perennial
