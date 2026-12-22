/-
**The alarm store's `Get` with no alarm** (2026-11-01, J8a-5): `apply.alarmGetIs` at the user's
half at no alarm (`alarmEmpty a be`, which `NewAlarmStore` and `Recover` give), from
`v3alarm.AlarmStore.Get.spec`: `Get` returns an empty slice. The uber-applier's construction
takes it (`NewUberApplier`'s `alarmGetIs a T z ∗ T`, `z = true`), at boot and after a snapshot.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore__Get
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Contracts

@[expose] public section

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

theorem alarmGetIs_empty (hAG : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG)) (a be : Loc)
    (PA : AlarmSet → Prop) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm ∗
      isAlarmStore a PA ⊢ apply.alarmGetIs a (alarmEmpty a be) true := by
  iintro ⟨#Hpkg, #Ha⟩
  iunfold apply.alarmGetIs
  iintro !> %at' %Φ !> HT HΦ
  iapply hAG a PA at' (some (be, [])) $$ [HT] [HΦ]
  · iframe #; iunfold alarmEmpty at HT; iexact HT
  inext
  iintro %sl ⟨HT, %ps, %l, Hsl, Hps, %Hl⟩
  have hl : l = [] := by
    have := Hl.length_eq
    unfold alarmGetOf at this
    split at this <;> simp_all
  subst hl
  icases BigSepL2.bigSepL2_nil_inv_right $$ Hps with %Hps0
  subst Hps0
  icases ownSlice_len sl _ _ $$ Hsl with %Hlen
  iapply HΦ
  isplitl [HT]
  · iunfold alarmEmpty; iexact HT
  ipureintro; intro _
  obtain ⟨h1, h2⟩ := Hlen
  simp only [List.length_nil] at h1
  word

/-- **The alarm store's `Get` at the user's half at an alarm set `S`** (#89 step 4, 2026-12-10): the
contract under `alarmSt a be S`, returning no alarm when `S` is empty (`z = decide (S = [])`; `Get(NONE)`
returns all of `S`, so no `z = true` for a non-empty `S`). The general form of `alarmGetIs_empty`, for an
uber-applier built over a store restored from a non-empty bucket. -/
theorem alarmGetIs_st (hAG : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG)) (a be : Loc)
    (S : AlarmSet) (PA : AlarmSet → Prop) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm ∗
      isAlarmStore a PA ⊢ apply.alarmGetIs a (alarmSt a be S) (decide (S = [])) := by
  iintro ⟨#Hpkg, #Ha⟩
  iunfold apply.alarmGetIs
  iintro !> %at' %Φ !> HT HΦ
  iapply hAG a PA at' (some (be, S)) $$ [HT] [HΦ]
  · iframe #; iexact HT
  inext
  iintro %sl ⟨HT, %ps, %l, Hsl, Hps, %Hl⟩
  icases BigSepL2.bigSepL2_length $$ Hps with %Hlen
  icases ownSlice_len sl _ _ $$ Hsl with %Hslen
  iapply HΦ
  iframe HT
  ipureintro; intro hz
  have hS : S = [] := of_decide_eq_true hz
  subst hS
  have hl : l = [] := by
    have := Hl.length_eq
    unfold alarmGetOf at this
    split at this <;> simp_all
  subst hl
  obtain ⟨h1, h2⟩ := Hslen
  simp only [List.length_nil] at Hlen
  rw [Hlen] at h1
  word

end proof

end EtcdGrove
end Perennial
