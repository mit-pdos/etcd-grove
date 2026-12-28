/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3alarm/NewAlarmStore.lean` (alarm-noax,
2026-12-05; a trust-boundary axiom from unit N4, 2026-10-17, until then): `NewAlarmStore`'s body (the
store allocated with an empty map, `restore` over the empty alarm bucket, the store's mutex made with
its lock invariant), and the store's apply contract `alarmApplyOk` from the proved `Get`, `Activate`
and `Deactivate`, the rest resource lending the alarm bucket's part (`srvRestOwnAt_alarmLens`) and the store's
tie (`srvAlarmTie`; #89 step 3 P2, a8: until then the write right, `srvRestRW_alarmLens`). Lean-first
(no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.NewAlarmStoreObs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore__restoreObs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore__Get
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore__Activate
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore__Deactivate
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MemberBkts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AlarmTieLemmas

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

/-- **The store's apply contract** (`alarmApplyOk`) from its lock and the proved `Get`, `Activate` and
`Deactivate`: at a backend `d` whose table has the alarm bucket, the rest resource `RO` lending the tracked
buckets' part (`srvRestOwn`) and the store's tie (`srvAlarmTie`: the user's half at the store's set `S0`,
whose bucket is the rest state's), each call answers of the caller's set `S` from `S0` (the same bucket, so
the same members: `alarmBk_mem_iff`), and each write takes the alarm bucket's part from `srvRestOwn`
(`srvRestOwnAt_alarmLens`) and gives it back at the raised or cleared set. -/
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
  iintro !> %hPA %secured %M %c %d %W %Pk %f %RO %Pr #HB #Hhook %Hf %Hhas #Hlens
  iunfold roLens at Hlens
  iunfold apply.isAlarmStore
  isplitr
  · ipureintro; exact hann
  isplitr
  · iintro !> %at' %rs %S %Φ !> ⟨HRO, %HN, %Hrs⟩ HΦ
    ihave ⟨⟨Hown, Htie⟩, Hback⟩ := Hlens $$ %rs HRO
    ihave ⟨%S0, HS0, %HS0, %HN0, %Hns0⟩ := srvAlarmTie_at a d.be rs S Hrs $$ Htie
    iapply hGet a PA at' (some (d.be, S0)) $$ [HS0] [Hown Hback HΦ]
    · iframe #; iexact HS0
    inext
    iintro %sl ⟨HS0, %ps, %l, Hsl, Hps, %Hl⟩
    iapply HΦ
    isplitl [Hown Hback HS0]
    · iapply Hback
      isplitl [Hown]
      · iexact Hown
      iunfold srvAlarmTie
      iexists S0
      iframe HS0
      ipureintro; exact ⟨Hns0, by rw [Hrs, HS0]⟩
    iexists ps, l.map alarmMemOf
    iframe Hsl
    isplitl [Hps]
    · iapply (BigSepL2.bigSepL2_map_right alarmMemOf).2
      unfold alarmMemAt
      iexact Hps
    ipureintro
    exact (Hl.trans (alarmGetOf_perm_congr HS0 HN0 HN at')).map _
  isplitr
  · iintro !> %id %at' %B %Pre %Q %Post %rs %S %Φ !> ⟨%Hat, HPre, Hrun, Hcl, Hwt, Hrt, HBt, HRO, %Hrs⟩ HΦ
    iunfold srvBkTie at HBt
    icases HBt with %HBd
    subst HBd
    ihave ⟨⟨Hown, Htie⟩, Hback⟩ := Hlens $$ %rs HRO
    ihave ⟨%S0, HS0, %HS0, %HN0, %Hns0⟩ := srvAlarmTie_at a _ rs S Hrs $$ Htie
    ihave ⟨Hpart, %Hpr, Hoback⟩ := srvRestOwnAt_alarmLens secured M _ c rs $$ Hown
    iapply hAct a id at' _ W Pk f Pre Q Post S0 rs.bk (apply.restAlarmSet rs (alarmRaise S (id, at'))).bk PA Pr (by rw [Hat]; decide) (by rw [Hrs, HS0]) (by rw [apply.restAlarmSet_lookup, alarmBk_raise_congr HS0]) Hhas (hPA _ (by rw [Hat]; exact Hns0.raise id)) $$ [HS0 HPre Hrun Hcl Hwt Hrt Hpart]
      [Hback Hoback HΦ]
    · iframe #; iframe HS0 HPre Hrun Hcl Hwt Hrt Hpart; ipureintro; exact Hf
    inext
    iintro %m ⟨HPP, Hrt, HS0', #Hm, #Hmi, Hpart⟩
    iapply HΦ
    isplitl [HPP]
    · icases HPP with (HP | ⟨HP, %Hin⟩)
      · ileft; iexact HP
      · iright; iframe HP; ipureintro; exact (alarmBk_mem_iff HS0 _).1 Hin
    iframe Hrt
    isplitr
    · iunfold srvBkTie; ipureintro; rfl
    isplitr
    · iexact Hmi
    isplitr
    · unfold alarmMemAt; iexact Hm
    iapply Hback
    isplitl [Hoback Hpart]
    · iapply Hoback $$ %_ %(alarmRaise S (id, at')) [] Hpart
      ipureintro; exact apply.restAlarmSet_lookup rs _
    · iapply srvAlarmTie_restAlarmSet a _ rs _ _ (alarmBk_raise_congr HS0 (id, at')) (by rw [Hat]; exact Hns0.raise id) $$ HS0'
  · iintro !> %id %at' %B %Pre %Q %Post %rs %S %Φ !> ⟨HPre, Hrun, Hcl, Hwt, Hrt, HBt, HRO, %Hrs⟩ HΦ
    iunfold srvBkTie at HBt
    icases HBt with %HBd
    subst HBd
    ihave ⟨⟨Hown, Htie⟩, Hback⟩ := Hlens $$ %rs HRO
    ihave ⟨%S0, HS0, %HS0, %HN0, %Hns0⟩ := srvAlarmTie_at a _ rs S Hrs $$ Htie
    ihave ⟨Hpart, %Hpr, Hoback⟩ := srvRestOwnAt_alarmLens secured M _ c rs $$ Hown
    iapply hDea a id at' _ W Pk f Pre Q Post S0 rs.bk (apply.restAlarmSet rs (alarmClear S (id, at'))).bk PA Pr (by rw [Hrs, HS0]) (by rw [apply.restAlarmSet_lookup, alarmBk_clear_congr HS0]) Hhas (hPA _ (Hns0.clear _)) $$ [HS0 HPre Hrun Hcl Hwt Hrt Hpart]
      [Hback Hoback HΦ]
    · iframe #; iframe HS0 HPre Hrun Hcl Hwt Hrt Hpart; ipureintro; exact Hf
    inext
    iintro %m ⟨HPP, Hrt, HS0', Hm, Hpart⟩
    iapply HΦ
    isplitl [HPP]
    · icases HPP with (HP | ⟨HP, %Hin⟩)
      · ileft; iexact HP
      · iright; iframe HP; ipureintro; exact fun h => Hin ((alarmBk_mem_iff HS0 _).2 h)
    iframe Hrt
    isplitr
    · iunfold srvBkTie; ipureintro; rfl
    isplitl [Hm]
    · icases Hm with (%Hm | ⟨%Hin, #Hm, #Hmi⟩)
      · ileft; ipureintro; exact ⟨Hm.1, fun h => Hm.2 ((alarmBk_mem_iff HS0 _).2 h)⟩
      · iright; iframe Hmi
        isplitr
        · ipureintro; exact (alarmBk_mem_iff HS0 _).1 Hin
        unfold alarmMemAt; iexact Hm
    iapply Hback
    isplitl [Hoback Hpart]
    · iapply Hoback $$ %_ %(alarmClear S (id, at')) [] Hpart
      ipureintro; exact apply.restAlarmSet_lookup rs _
    · iapply srvAlarmTie_restAlarmSet a _ rs _ _ (alarmBk_clear_congr HS0 (id, at')) (Hns0.clear _) $$ HS0'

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
