/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.uberApplier__Alarm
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

theorem apply.uberApplier.Alarm.wp_proof
    (hR : apply.uberApplier.restoreAlarms.spec (GF := GF) (hG := hG)) :
    apply.uberApplier.Alarm.spec (GF := GF) (hG := hG) := by
  intro E Ch p opts c a r am g rs log Pre Q Post info
  cases g
  · simp only [Bool.false_eq_true, ↓reduceIte]
    wp_start as ⟨#Hu, Ha, #Hs, #Hr, Htt, Hpre, #Hsp, HRW⟩
    ihave #Hu' := Hu
    iunfold apply.uberIs at Hu'
    icases Hu' with ⟨-, #Hok, #Hlgf, #Hasf, #Hwadf, %base, #Hbsf, #HbaseW, -⟩
    ihave #Hbase := apply.applierSpecW_at _ _ _ $$ HbaseW
    ihave #Hok' := Hok
    iunfold apply.backendOptsOk at Hok'
    icases Hok' with ⟨-, -, -, -, -, -, #Hal, -⟩
    ihave #HGet := apply.alarmGetOk_of _ _ _ _ _ $$ Hal
    ihave #HGetT := apply.alarmGetIs_of_ok _ $$ HGet
    ihave #Hs' := Hs
    iunfold apply.applierSpec at Hs'
    icases Hs' with ⟨%ai, %Hai, #Ht⟩
    subst Hai
    iunfold apply.applierTriples at Ht
    icases Ht with ⟨-, -, -, -, -, -, #HResp, -⟩
    ihave #Hr' := Hr
    iunfold apply.alarmRequestIs at Hr'
    icases Hr' with ⟨%Hrnn, #Hact, -, -⟩
    wp_auto
    wp_apply HResp $$ %go!"Alarm" %r %log %Pre %Q %Post %info [] [Htt Hpre HRW] as %resp %err ⟨Htt, Hpost, #HeI⟩
    · ipureintro; simp [apply.respMethods]
    · simp (config := {decide := true}) only [apply.reqFacts, apply.respBL, ↓reduceIte]
      iframe Htt Hpre Hsp HRW
      iexists am
      iexact Hr
    wp_if_destruct
    · -- `ACTIVATE`: the chain the alarms ask for
      wp_apply (hR p opts.AlarmStore' base (.ok ai) iprop(True) false) $$ [Ha]
        as ⟨-, %ns, %cr, %a', -, Ha', #Hch, -⟩
      · iframe #
        iframe Ha
      iapply HΦ
      iframe Htt Hpost HeI
      iexists a', (apply.alarmChain E.authOn ns cr)
      iframe Ha'
      isplitr
      · iapply Hch $$ %E Hbase
      ipureintro; right; exact ⟨ns, cr, rfl⟩
    wp_if_destruct
    · -- `DEACTIVATE`: likewise
      wp_apply (hR p opts.AlarmStore' base (.ok ai) iprop(True) false) $$ [Ha]
        as ⟨-, %ns, %cr, %a', -, Ha', #Hch, -⟩
      · iframe #
        iframe Ha
      iapply HΦ
      iframe Htt Hpost HeI
      iexists a', (apply.alarmChain E.authOn ns cr)
      iframe Ha'
      isplitr
      · iapply Hch $$ %E Hbase
      ipureintro; right; exact ⟨ns, cr, rfl⟩
    · -- `GET` (or another action): the chain as it is
      iapply HΦ
      iframe Htt Hpost HeI
      iexists (.ok ai), c
      iframe Ha Hs
      ipureintro; left; exact ⟨rfl, rfl⟩
  · -- (#98 Alarm GET) a `GET`: the chain's `Alarm` under the rest resource, the chain kept
    simp only [↓reduceIte]
    wp_start as ⟨#Hu, Ha, #Hs, #Hr, %Hget, HRO⟩
    ihave #Hs' := Hs
    iunfold apply.applierSpec at Hs'
    icases Hs' with ⟨%ai, %Hai, #Ht⟩
    subst Hai
    iunfold apply.applierTriples at Ht
    icases Ht with ⟨-, -, -, -, -, -, -, -, -, -, -, -, #HAlarmG⟩
    iunfold apply.alarmGetTriple at HAlarmG
    ihave #Hr' := Hr
    iunfold apply.alarmRequestIs at Hr'
    icases Hr' with ⟨%Hrnn, #Hact, -, -⟩
    wp_auto
    wp_apply HAlarmG $$ %r %am %rs %Hget [$Hr $HRO] as %resp %err ⟨HRO, %Herr, Hresp⟩
    wp_if_destruct
    · exfalso; rw [Hget] at Hif; exact absurd Hif (by decide)
    wp_if_destruct
    · exfalso; rw [Hget] at Hif; exact absurd Hif (by decide)
    · iapply HΦ
      iframe HRO Hresp Ha
      ipureintro; exact Herr
end proof

end EtcdGrove
end Perennial
