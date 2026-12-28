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

/-- **The alarm store's `Get` at the user's half at an alarm set `S`** (#89 step 4, 2026-12-10; #89 step 3 P2,
a5/a6: exact): the contract under `alarmSt a be S`, answering of `S` exactly (`alarmGetIs`: an empty answer iff
`alarmGetOf S at = []`). -/
theorem alarmGetIs_st (hAG : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG)) (a be : Loc)
    (S : AlarmSet) (PA : AlarmSet → Prop) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm ∗
      isAlarmStore a PA ⊢ apply.alarmGetIs a (alarmSt a be S) S := by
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
  ipureintro
  obtain ⟨h1, h2⟩ := Hslen
  have hl := Hl.length_eq
  refine ⟨h2, ?_⟩
  rw [← List.length_eq_zero_iff, ← hl, ← Hlen, h1]
  constructor
  · intro h; rw [h]; rfl
  · intro h; word

/-- `alarmGetIs_st` at the empty set: a fresh store (`alarmEmpty`). -/
theorem alarmGetIs_empty (hAG : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG)) (a be : Loc) (PA : AlarmSet → Prop) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm ∗
      isAlarmStore a PA ⊢ apply.alarmGetIs a (alarmEmpty a be) [] :=
  alarmGetIs_st hAG a be [] PA

end proof

end EtcdGrove
end Perennial
