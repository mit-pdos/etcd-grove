/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/HandleHealth.lean`. Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleHealth
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.NewHealthHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.checkAlarms
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.checkLeader
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.checkAPI
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.installLivezEndpoints
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.installReadyzEndpoints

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
theorem etcdhttp.HandleHealth.wp_proof
    (hHdl : http.Handle_spec (GF := GF))
    (hNew : etcdhttp.NewHealthHandler.spec (GF := GF) (hG := hG))
    (hAlarms : etcdhttp.checkAlarms.spec (GF := GF) (hG := hG))
    (hLeader : etcdhttp.checkLeader.spec (GF := GF) (hG := hG))
    (hAPI : etcdhttp.checkAPI.spec (GF := GF) (hG := hG))
    (hLivez : etcdhttp.installLivezEndpoints.spec (GF := GF) (hG := hG))
    (hReadyz : etcdhttp.installReadyzEndpoints.spec (GF := GF) (hG := hG)) :
    etcdhttp.HandleHealth.spec (GF := GF) (hG := hG) := by
  intro _ _ _ H a lg mux s E ρ γr fl c γg nv Fr regs hnot hproto
  wp_start as ⟨#Hlg, #Hs, #Hfr, Hmux⟩
  unfold http.Handle_spec at hHdl
  ihave #Hs' := Hs
  iunfold etcdhttp.healthSrv at Hs'
  icases Hs' with ⟨#Hrd, #Hal, #Hld, -⟩
  wp_auto
  ipersist lg
  ipersist srv
  ipersist mux
  wp_apply hNew H a (etcdhttp.healthCall s E γr c fl γg nv) (etcdhttp.healthLin Fr) go!"/health" lg _ (by decide)
    (hproto.lin go!"/health" (by decide)) $$ [] as %f ⟨%Hf, #Hh⟩
  · iframe Hlg
    unfold etcdhttp.healthHfuncOk
    iintro !> %γk %ctx %ex %Φ' #Hctx Hex Hcall HΦ'
    wp_auto_lc 1
    wp_apply hAlarms lg s ex ∅ (DFrac.own 1) CorruptionCheck.clean $$ [$Hex] as %h1 %l ⟨-, %hl⟩
    · iframe #
    obtain ⟨-, hl⟩ := hl
    rcases hl with ⟨rfl, -⟩ | ⟨x, -, rfl⟩
    rotate_left
    · -- an alarm (`NOSPACE`): unhealthy, `503`
      (try wp_auto)
      iapply HΦ' $$ Hcall
      iright
      isplitr
      · ipureintro; exact (by decide : go!"false" ≠ go!"true")
      simp only [etcdhttp.healthLin, Bool.false_eq_true, ↓reduceIte]
      imodintro; itrivial
    (try wp_auto)
    wp_apply hLeader lg s false $$ [] as %h2 %hh2
    · iframe #
    rcases hh2 with rfl | ⟨-, rfl⟩
    rotate_left
    · (try wp_auto)
      iapply HΦ' $$ Hcall
      iright
      isplitr
      · ipureintro; exact (by decide : go!"false" ≠ go!"true")
      simp only [etcdhttp.healthLin, Bool.false_eq_true, ↓reduceIte]
      imodintro; itrivial
    (try wp_auto)
    ihave #Hc := etcdhttp.healthCtx_of_srvReq ctx $$ Hctx
    iunfold etcdhttp.healthFreshAt at Hfr
    ihave Hx := Hfr $$ %γk Hlc1
    iapply wp_ncfupd _ _ rfl
    iapply ncfupd_wand
    isplitl [Hx]; · iexact Hx
    iintro ⟨%Q, %F, #Hd, #HF, #Hd2⟩
    wp_apply +noauto hAPI ctx lg s E ρ γr fl false γg nv c Q F $$ [$Hcall] as %h3 ⟨Hcall, H⟩
    · iframe #
    icases H with (⟨%hh3, #Hok⟩ | %hh3)
    · subst hh3
      ihave Hx := Hd2 $$ Hok
      iapply wp_ncfupd _ _ rfl
      iapply ncfupd_wand
      isplitl [Hx]; · iexact Hx
      iintro #HFr
      (try wp_auto)
      iapply HΦ' $$ Hcall
      ileft
      isplitr
      · ipureintro; rfl
      simp only [etcdhttp.healthLin, ↓reduceIte]
      iexact HFr
    · obtain ⟨-, m, rfl⟩ := hh3
      (try wp_auto)
      iapply HΦ' $$ Hcall
      iright
      isplitr
      · ipureintro; exact (by decide : go!"false" ≠ go!"true")
      simp only [etcdhttp.healthLin, Bool.false_eq_true, ↓reduceIte]
      imodintro; itrivial
  (try wp_auto)
  wp_apply hHdl mux regs go!"/health" _ $$ [$Hmux] as Hmux
  · ipureintro
    exact ⟨etcdhttp.healthRoot_lit (ct := go!"health") (by decide), http.handlerRegOk_func f Hf, hnot _ (by simp)⟩
  (try wp_auto)
  wp_apply hLivez H a lg mux s E ρ γr fl c γg nv _
      (by
        intro p hp
        rw [List.map_append]
        intro hm
        rcases List.mem_append.1 hm with hm | hm
        · exact hnot p (List.mem_cons_of_mem _ (List.mem_append_left _ hp)) hm
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm
          subst hm; exact absurd hp (by decide))
      (fun p hp => hproto.ser p (by
        simp only [etcdhttp.livezPaths, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
        rcases hp with rfl | rfl <;> decide)) $$ [$Hmux] as ⟨%hs1, Hmux, %Hhs1, #Hok1⟩
  · iframe #
  (try wp_auto)
  wp_apply hReadyz H a lg mux s E ρ γr fl c γg nv Fr _
      (by
        intro p hp
        rw [List.map_append, List.map_append]
        intro hm
        rcases List.mem_append.1 hm with hm | hm
        · rcases List.mem_append.1 hm with hm | hm
          · exact hnot p (List.mem_cons_of_mem _ (List.mem_append_right _ hp)) hm
          · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm
            subst hm; exact absurd hp (by decide)
        · have h := (Hhs1 p).1 hm
          simp only [etcdhttp.livezPaths, List.mem_cons, List.not_mem_nil, _root_.or_false] at h
          rcases h with rfl | rfl <;> exact absurd hp (by decide))
      hproto $$ [$Hmux] as ⟨%hs2, Hmux, %Hhs2, #Hok2⟩
  · iframe #
  (try wp_auto)
  iapply HΦ
  iexists ((go!"/health", interface.mkOk _root_.Perennial.net.http.HandlerFunc.ty #f) :: (hs1 ++ hs2))
  isplitl [Hmux]
  · iExactEq Hmux; simp
  isplitr
  · ipureintro
    intro p
    simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append, Hhs1 p, Hhs2 p, List.cons_append]
  rw [show ((go!"/health", interface.mkOk _root_.Perennial.net.http.HandlerFunc.ty #f) :: (hs1 ++ hs2)) =
    [(go!"/health", interface.mkOk _root_.Perennial.net.http.HandlerFunc.ty #f)] ++ (hs1 ++ hs2) from rfl]
  iapply etcdhttp.healthRegsOk_append
  isplitr
  · iapply etcdhttp.healthRegsOk_one $$ Hh
  iapply etcdhttp.healthRegsOk_append
  iframe Hok1 Hok2

end proof

end EtcdGrove
end Perennial
