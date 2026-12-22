/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/activeAlarmCheck.lean`.
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.activeAlarmCheck
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmType__String
public import Spec.fmt.Errorf

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

attribute [-instance] pure_wp_slice_for_range in
theorem etcdhttp.activeAlarmCheck.wp_proof
    (hAT : etcdserverpb.AlarmType.String.spec (GF := GF) (hG := hG))
    (hErrorf : fmt.Errorf.spec (GF := GF) (hG := hG)) :
    etcdhttp.activeAlarmCheck.spec (GF := GF) (hG := hG) := by
  intro s at' P
  wp_start as #HA
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  iapply wp_fupd
  wp_auto
  imod (typedPointsto_dfractional _ _).dfractional_persist (DFrac.own 1) $$ srv with #srv
  imod (typedPointsto_dfractional _ _).dfractional_persist (DFrac.own 1) $$ «at» with #Hat
  imodintro
  iapply HΦ
  isplitr
  · ipureintro; intro h; cases h
  iintro !> %ctx %Ψ HΨ
  wp_auto
  iunfold etcdhttp.srvAlarmsP at HA
  wp_apply HA as %sl ⟨%ps, %l, Hsl, #Hps, %hP⟩
  icases BigSepL2.bigSepL2_length $$ Hps with %hlen
  wp_apply (etcdhttp.wp_slice_for_range (V := Loc) _ sl ps (DFrac.own 1) _
    (fun i => iprop(∃ (x : Loc) (r : GoInterface), "v" ∷ v_ptr ↦ x ∗ "res0" ∷ «$res0_ptr» ↦ r ∗
      "HΨ" ∷ (∀ (err : GoInterface) (l : AlarmSet), ⌜P l ∧ (err = interface.nil ↔ ∀ x ∈ l, x.2 ≠ at')⌝ -∗ Ψ #err) ∗
      "%Hno" ∷ ⌜∀ x ∈ l.take i, x.2 ≠ at'⌝))) $$ Hsl [v «$res0» HΨ]
  · iexists _, _
    iframe
    ipureintro; intro x hx; simp at hx
  · imodintro
    iintro %i %p %hp HP
    iNamed HP
    obtain ⟨x, hx⟩ : ∃ x, l[i]? = some x :=
      ⟨_, List.getElem?_eq_getElem (hlen ▸ (List.getElem?_eq_some_iff.1 hp).1)⟩
    ihave #Hm := BigSepL2.bigSepL2_lookup hp hx $$ Hps
    iunfold alarmMemAt at Hm
    iunfold EtcdPb.alarmMemRoC at Hm
    icases Hm with ⟨%Hpn, #Hc, -⟩
    iunfold EtcdPb.alarmMemCells at Hc
    iunfold EtcdPb.alarmMemFields at Hc
    icases Hc with ⟨-, #Hal⟩
    simp only [alarmMemOf]
    wp_auto
    wp_if_destruct
    · wp_apply hAT $$ [] as %str -
      · iframe #
      wp_apply wp_slice_literal (V := GoInterface)
      isplitr
      · ipureintro; rfl
      iintro %asl ⟨Hasl, -⟩
      wp_apply hErrorf _ _ _ _ $$ [Hasl] as %e -
      · iframe #; iframe Hasl
        fmt_args_ok
      iright
      iexists _
      isplitr
      · ipureintro; rfl
      wp_auto
      iapply HΨ $$ %_ %l
      ipureintro
      refine ⟨hP, ⟨fun h => (by cases h), fun h => ?_⟩⟩
      exact absurd rfl (h x (List.mem_of_getElem? hx))
    · ileft
      isplitr
      · ipureintro; simp
      iexists _, _
      iframe
      ipureintro
      intro y hy
      rw [List.take_add_one, hx] at hy
      rcases List.mem_append.1 hy with hy | hy
      · exact Hno y hy
      · simp only [Option.toList_some, List.mem_singleton] at hy
        subst hy; assumption
  iintro HP
  iNamed HP
  rw [hlen, List.take_length] at Hno
  wp_auto
  iapply HΨ $$ %_ %l
  ipureintro
  exact ⟨hP, ⟨fun _ => Hno, fun _ => rfl⟩⟩

end proof

end EtcdGrove
end Perennial
