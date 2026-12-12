/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.NewUberApplier
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.newApplierV3
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.uberApplier__restoreAlarms

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

theorem apply.NewUberApplier.wp_proof
    (hN : apply.newApplierV3.spec (GF := GF) (hG := hG))
    (hR : apply.uberApplier.restoreAlarms.spec (GF := GF) (hG := hG)) :
    apply.NewUberApplier.spec (GF := GF) (hG := hG) := by
  intro opts T z Hbuq
  wp_start as ⟨#HGet, HT, #Hlg, #HB⟩
  wp_auto
  wp_apply (hN opts Hbuq) $$ [$Hlg $HB] as %base ⟨#Hshape, #Hbase, #HbAuth⟩
  ihave ⟨Hu, %Hun⟩ := typedPointsto_not_null_dup _ _ _ $$ «$r0»
  iStructNamed Hu
  ipersist lg
  ipersist alarmStore
  ipersist warningApplyDuration
  ipersist applyV3base
  ipersist leasePrimary
  wp_apply (hR «$r0_ptr» opts.AlarmStore' base _ T z) $$ [applyV3 HT]
    as ⟨HT, %ns, %cr, %a', %Hz, Ha', #Hchain, #Hsh⟩
  · iframe #
    iframe applyV3 HT
  iapply HΦ
  iframe HT
  iexists «$r0_ptr»
  isplitr
  · ipureintro; rfl
  iintro %E %Ch #Hopts #Hlp
  ihave #Hb : apply.applierSpecW E Ch (apply.baseChain E.authOn) base $$ []
  · iunfold apply.applierSpecW
    iintro !> %w %i
    ihave #Ho := apply.backendOptsOk_wix E w i opts $$ Hopts
    ihave #Hx := Hbase $$ %{ E with win := w, ix := i } %Ch Ho
    ihave #Hy := apply.applierSpec_congr (E := { E with win := w, ix := i })
      (c := apply.baseChain ({ E with win := w, ix := i } : apply.AEnv GF).authOn) (c' := apply.baseChain E.authOn) base rfl $$ Hx
    iexact Hy
  ihave #HbA := HbAuth $$ %E %Ch Hopts
  isplitr
  · iunfold apply.uberIs
    iframe #
    ipureintro; exact Hun
  iexists ns, cr
  isplitr
  · ipureintro; exact Hz
  iunfold apply.uberOwn
  iexists a'
  iframe Ha'
  isplitr
  · iunfold apply.applierSpecW
    iintro !> %w %i
    iunfold apply.applierSpecW at Hb
    ihave #Hbw0 := Hb $$ %w %i
    ihave #Hbw := apply.applierSpec_congr (E := { E with win := w, ix := i })
      (c := apply.baseChain E.authOn)
      (c' := apply.baseChain ({ E with win := w, ix := i } : apply.AEnv GF).authOn) base rfl $$ Hbw0
    ihave #Hx := Hchain $$ %{ E with win := w, ix := i } %Ch Hbw
    ihave #Hy := apply.applierSpec_congr (E := { E with win := w, ix := i })
      (c := apply.alarmChain ({ E with win := w, ix := i } : apply.AEnv GF).authOn ns cr)
      (c' := apply.alarmChain E.authOn ns cr) a' rfl $$ Hx
    iexact Hy
  isplitr
  · ipureintro
    cases ns <;> cases cr <;> simp [apply.alarmChain, apply.baseChain, apply.Chain.authOn]
  iunfold apply.uberShape
  iexists base, ns, cr
  iframe applyV3base Hsh
  ipureintro; rfl

end proof

end EtcdGrove
end Perennial
