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

/-- A chain given up to definitional equality (`{ E with win := w }.authOn` is `E.authOn`). -/
theorem apply_chain_congr {E : apply.AEnv GF} {Ch : apply.KChan GF} {c c' : apply.Chain} {a : GoInterface}
    (h : c = c') : apply.applierSpec E Ch c a ⊢ apply.applierSpec E Ch c' a := by
  subst h; exact .rfl

theorem apply.uberApplier.Alarm.wp_proof
    (hR : apply.uberApplier.restoreAlarms.spec (GF := GF) (hG := hG)) :
    apply.uberApplier.Alarm.spec (GF := GF) (hG := hG) := by
  intro E Ch p opts c a r am rs S log Pre Q Post info
  wp_start as ⟨#Hu, Ha, #Hs, #Hr, Htt, Hpre, #Hsp, HRO, %Hok, %HN, %Hbk⟩
  rw [apply.restAlarm_tie am rs S Hbk]
  ihave #Hu' := Hu
  iunfold apply.uberIs at Hu'
  icases Hu' with ⟨-, #Hok, #Hlgf, #Hasf, #Hwadf, %base, #Hbsf, #HbaseW, -⟩
  ihave #Hbase := apply.applierSpecW_at _ _ _ $$ HbaseW
  ihave #Hok' := Hok
  iunfold apply.backendOptsOk at Hok'
  icases Hok' with ⟨-, -, -, -, -, -, #Hal, -⟩
  ihave #HGetT := apply.alarmGetIs_of_store _ _ _ _ _ _ _ (alarmReqApply_nodup S am HN) (apply.restAlarmSet_lookup rs (alarmReqApply S am)) $$ Hal
  ihave #Hs' := Hs
  iunfold apply.applierSpec at Hs'
  icases Hs' with ⟨%ai, %Hai, #Ht⟩
  subst Hai
  iunfold apply.applierTriples at Ht
  icases Ht with ⟨-, -, -, -, -, -, -, -, -, -, -, -, #HAl⟩
  iunfold apply.alarmTriple at HAl
  ihave #Hr' := Hr
  iunfold apply.alarmRequestIs at Hr'
  icases Hr' with ⟨%Hrnn, #Hact, -, -⟩
  wp_auto
  wp_apply HAl $$ %r %am %rs %S %log %Pre %Q %Post %info [Htt Hpre HRO] as %resp %err ⟨Htt, Hpost, Hrt, %HeI, Hrsp, HRO⟩
  · iframe Htt Hpre Hsp HRO Hr
    ipureintro; exact ⟨Hok, HN, Hbk⟩
  rw [apply.restAlarm_tie am rs S Hbk]
  wp_if_destruct
  · -- `ACTIVATE`: the chain the alarms ask for
    wp_apply (hR p opts.AlarmStore' base (.ok ai) (E.RO (apply.restAlarmSet rs (alarmReqApply S am))) (alarmReqApply S am)) $$ [Ha HRO]
      as ⟨HRO, %a', Ha', #Hch, #Hsh⟩
    · iframe HGetT Ha HRO
      iframe #
    iapply HΦ
    iframe Htt Hpost Hrt Hrsp HRO
    isplitr
    · ipureintro; exact HeI
    iexists a', _
    iframe Ha'
    isplitr
    · iapply Hch $$ %E Hbase
    isplitr
    · -- (#89 7603171903, gap 3) the new applier at every window, and its shape
      iright
      isplitr
      · iunfold apply.applierSpecW
        imodintro
        iintro %w
        iunfold apply.applierSpecW at HbaseW
        ihave HB := HbaseW $$ %w
        ihave HB' := apply_chain_congr (E := { E with win := w }) (Ch := Ch) (a := base)
          (c := apply.baseChain E.authOn) (c' := apply.baseChain ({ E with win := w } : apply.AEnv GF).authOn) rfl $$ HB
        ihave HC := Hch $$ %{ E with win := w } %Ch HB'
        ihave HC' := apply_chain_congr (E := { E with win := w }) (Ch := Ch) (a := a')
          (c := apply.alarmChain ({ E with win := w } : apply.AEnv GF).authOn (alarmHas (alarmReqApply S am) alarmTyNoSpace)
            (alarmHas (alarmReqApply S am) alarmTyCorrupt))
          (c' := apply.alarmChain E.authOn (alarmHas (alarmReqApply S am) alarmTyNoSpace)
            (alarmHas (alarmReqApply S am) alarmTyCorrupt)) rfl $$ HC
        iexact HC'
      · iunfold apply.uberShape
        iexists base, _, _
        iframe Hbsf Hsh
        ipureintro; rfl
    ipureintro; right; exact ⟨by rw [show am.action = _ from Hif]; decide, rfl⟩
  wp_if_destruct
  · -- `DEACTIVATE`: likewise
    wp_apply (hR p opts.AlarmStore' base (.ok ai) (E.RO (apply.restAlarmSet rs (alarmReqApply S am))) (alarmReqApply S am)) $$ [Ha HRO]
      as ⟨HRO, %a', Ha', #Hch, #Hsh⟩
    · iframe HGetT Ha HRO
      iframe #
    iapply HΦ
    iframe Htt Hpost Hrt Hrsp HRO
    isplitr
    · ipureintro; exact HeI
    iexists a', _
    iframe Ha'
    isplitr
    · iapply Hch $$ %E Hbase
    isplitr
    · -- (#89 7603171903, gap 3) the new applier at every window, and its shape
      iright
      isplitr
      · iunfold apply.applierSpecW
        imodintro
        iintro %w
        iunfold apply.applierSpecW at HbaseW
        ihave HB := HbaseW $$ %w
        ihave HB' := apply_chain_congr (E := { E with win := w }) (Ch := Ch) (a := base)
          (c := apply.baseChain E.authOn) (c' := apply.baseChain ({ E with win := w } : apply.AEnv GF).authOn) rfl $$ HB
        ihave HC := Hch $$ %{ E with win := w } %Ch HB'
        ihave HC' := apply_chain_congr (E := { E with win := w }) (Ch := Ch) (a := a')
          (c := apply.alarmChain ({ E with win := w } : apply.AEnv GF).authOn (alarmHas (alarmReqApply S am) alarmTyNoSpace)
            (alarmHas (alarmReqApply S am) alarmTyCorrupt))
          (c' := apply.alarmChain E.authOn (alarmHas (alarmReqApply S am) alarmTyNoSpace)
            (alarmHas (alarmReqApply S am) alarmTyCorrupt)) rfl $$ HC
        iexact HC'
      · iunfold apply.uberShape
        iexists base, _, _
        iframe Hbsf Hsh
        ipureintro; rfl
    ipureintro; right; exact ⟨by rw [show am.action = _ from Hif]; decide, rfl⟩
  · -- `GET` (or another action): the chain as it is
    iapply HΦ
    iframe Htt Hpost Hrt Hrsp HRO
    isplitr
    · ipureintro; exact HeI
    iexists (.ok ai), c
    iframe Ha Hs
    isplitr
    · ileft; ipureintro; exact ⟨rfl, rfl⟩
    ipureintro; left
    refine ⟨?_, ?_, rfl, rfl⟩ <;> intro h <;> simp_all [alarmActActivate, alarmActDeactivate]

end proof

end EtcdGrove
end Perennial
