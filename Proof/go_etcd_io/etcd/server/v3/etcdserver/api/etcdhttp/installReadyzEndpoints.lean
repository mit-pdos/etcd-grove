/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/installReadyzEndpoints.lean`. Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.installReadyzEndpoints
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.readCheck
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.activeAlarmCheck
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.learnerCheck
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.CheckRegistry__Register
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.CheckRegistry__InstallHTTPEndpoints

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

attribute [-instance] pure_wp_slice_for_range

set_option maxHeartbeats 4000000 in
theorem etcdhttp.installReadyzEndpoints.wp_proof
    (hAlarm : etcdhttp.activeAlarmCheck.spec (GF := GF) (hG := hG))
    (hRead : etcdhttp.readCheck.spec (GF := GF) (hG := hG))
    (hLearn : etcdhttp.learnerCheck.spec (GF := GF) (hG := hG))
    (hReg : etcdhttp.CheckRegistry.Register.spec (GF := GF) (hG := hG))
    (hInst : etcdhttp.CheckRegistry.InstallHTTPEndpoints.spec (GF := GF) (hG := hG)) :
    etcdhttp.installReadyzEndpoints.spec (GF := GF) (hG := hG) := by
  intro _ _ _ H a lg mux s E ρ γr fl c γg nv Fr regs hnot hproto
  wp_start as ⟨#Hlg, #Hs, #Hfr, Hmux⟩
  iunfold etcdhttp.healthSrv at Hs
  icases Hs with ⟨#Hrd, #Hal, -, ⟨%cl, #Hcl, #Hrc⟩⟩
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave #Pauth : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
  · iPkgInit
  wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := GoFunc)) as %mp Hm
  (try wp_auto)
  iStructNamed reg
  wp_apply hAlarm s (W32 2) CorruptionCheck.clean $$ [] as %f1 ⟨-, #Hf1⟩
  · iframe #
  (try wp_auto)
  wp_apply hReg reg_ptr mp _ go!"data_corruption" f1 (DFrac.own 1) $$ [$checks $Hm] as ⟨checks, Hm⟩
  (try wp_auto)
  wp_apply hRead s E ρ γr fl true $$ [] as %f2 ⟨-, #Hf2⟩
  · iframe #
  (try wp_auto)
  wp_apply hReg reg_ptr mp _ go!"serializable_read" f2 (DFrac.own 1) $$ [$checks $Hm] as ⟨checks, Hm⟩
  (try wp_auto)
  wp_apply hRead s E ρ γr fl false $$ [] as %f3 ⟨-, #Hf3⟩
  · iframe #
  (try wp_auto)
  wp_apply hReg reg_ptr mp _ go!"linearizable_read" f3 (DFrac.own 1) $$ [$checks $Hm] as ⟨checks, Hm⟩
  (try wp_auto)
  wp_apply hLearn s cl $$ [] as %f4 ⟨-, #Hf4⟩
  · iframe #
  (try wp_auto)
  wp_apply hReg reg_ptr mp _ go!"non_learner" f4 (DFrac.own 1) $$ [$checks $Hm] as ⟨checks, Hm⟩
  (try wp_auto)
  imod ownMap_persist _ _ _ $$ Hm with #Hm
  ipersist checkType
  ipersist checks
  have hk : ∀ k, ((<[go!"non_learner" := f4]> (<[go!"linearizable_read" := f3]> (<[go!"serializable_read" := f2]>
      (<[go!"data_corruption" := f1]> (∅ : GMap GoString GoFunc))))) !! k).isSome ↔
      k ∈ [go!"data_corruption", go!"serializable_read", go!"linearizable_read", go!"non_learner"] := by
    intro k
    rw [etcdhttp.isSome_insert, etcdhttp.isSome_insert, etcdhttp.isSome_insert, etcdhttp.isSome_insert]
    constructor
    · rintro (rfl | rfl | rfl | rfl | h)
      · decide
      · decide
      · decide
      · decide
      · simp at h
    · intro h
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at h
      rcases h with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
  have hsub : ∀ k, ((<[go!"non_learner" := f4]> (<[go!"linearizable_read" := f3]> (<[go!"serializable_read" := f2]>
      (<[go!"data_corruption" := f1]> (∅ : GMap GoString GoFunc))))) !! k).isSome →
      etcdhttp.healthSub go!"readyz" k ∈ etcdhttp.readyzPaths := by
    intro k h
    have h := (hk k).1 h
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  wp_apply hInst H a (etcdhttp.healthCall s E γr c fl γg nv) (etcdhttp.readyzFacts fl Fr) reg_ptr mux lg go!"readyz" _ regs
      (hnot go!"/readyz" (by decide))
      (fun k h => hnot _ (hsub k h))
      (etcdhttp.healthProtoOk_mono _ _ _ _
        (fun γk b => etcdhttp.healthAll_readyz fl Fr _ ((hk _).2 (by decide)) γk b) (hproto.lin go!"/readyz" (by decide)))
      (by
        intro k h
        have h := (hk k).1 h
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at h
        rcases h with rfl | rfl | rfl | rfl
        · exact hproto.sure go!"/readyz/data_corruption" (by decide)
        · exact hproto.ser go!"/readyz/serializable_read" (by decide)
        · exact hproto.lin go!"/readyz/linearizable_read" (by decide)
        · exact hproto.sure go!"/readyz/non_learner" (by decide))
      $$ [$Hmux] as ⟨%hs, Hmux, %Hhs, #Hok⟩
  · iframe Hlg
    unfold etcdhttp.healthRegOk
    iexists mp
    iframe checkType checks Hm
    isplitr
    · ipureintro
      refine ⟨by decide, fun k h => ?_⟩
      have h := (hk k).1 h
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> decide
    ihave #H0 := etcdhttp.healthChecksOk_empty (GF := GF) (etcdhttp.healthCall s E γr c fl γg nv) (etcdhttp.readyzFacts fl Fr)
    ihave #H1 := etcdhttp.healthChecksOk_insert _ _ _ go!"data_corruption" f1 $$ [$H0]
    · have e : (fun γk => etcdhttp.readyzFacts fl Fr γk go!"data_corruption") = etcdhttp.healthSure false := rfl
      rw [e]
      iapply etcdhttp.healthCheckOk_nil
      iintro !> %ctx %Φ' HΦ'
      iapply Hf1 $$ %ctx %Φ'
      iintro %err %l %h
      have he : err = interface.nil := h.2.2 (fun x hx => h.1 x hx)
      subst he
      iexact HΦ'
    ihave #H2 := etcdhttp.healthChecksOk_insert _ _ _ go!"serializable_read" f2 $$ [$H1]
    · have e : (fun γk => etcdhttp.readyzFacts fl Fr γk go!"serializable_read") = etcdhttp.healthSure fl := rfl
      rw [e]
      iapply etcdhttp.healthCheckOk_serializable fl s E γr c γg nv f2
      iframe Perr Pauth Hf2
    ihave #H3 := etcdhttp.healthChecksOk_insert _ _ _ go!"linearizable_read" f3 $$ [$H2]
    · have e : (fun γk => etcdhttp.readyzFacts fl Fr γk go!"linearizable_read") = etcdhttp.healthLin Fr := rfl
      rw [e]
      iapply etcdhttp.healthCheckOk_linearizable fl s E γr c γg nv Fr f3
      iframe Perr Pauth Hfr Hf3
    ihave #H4 := etcdhttp.healthChecksOk_insert _ _ _ go!"non_learner" f4 $$ [$H3]
    · have e : (fun γk => etcdhttp.readyzFacts fl Fr γk go!"non_learner") = etcdhttp.healthSure false := rfl
      rw [e]
      iapply etcdhttp.healthCheckOk_nil
      iexact Hf4
    iunfold etcdhttp.healthChecksOk at H4
    iexact H4
  (try wp_auto)
  iapply HΦ
  iexists hs
  iframe Hmux Hok
  ipureintro
  intro p
  rw [Hhs p]
  constructor
  · rintro (h | ⟨k, h, e⟩)
    · subst h; decide
    · subst e; exact hsub k h
  · intro h
    simp only [etcdhttp.readyzPaths, List.mem_cons, List.not_mem_nil, _root_.or_false] at h
    rcases h with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨go!"data_corruption", (hk _).2 (by decide), h⟩
    · exact Or.inr ⟨go!"serializable_read", (hk _).2 (by decide), h⟩
    · exact Or.inr ⟨go!"linearizable_read", (hk _).2 (by decide), h⟩
    · exact Or.inr ⟨go!"non_learner", (hk _).2 (by decide), h⟩

end proof

end EtcdGrove
end Perennial
