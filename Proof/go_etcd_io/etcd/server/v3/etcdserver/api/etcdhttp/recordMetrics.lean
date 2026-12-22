/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/recordMetrics.lean`. Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.recordMetrics
public import Spec.github_com.prometheus.client_golang.prometheus.CounterVec__With

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- A two-entry label map for a two-label vector. -/
private theorem labelMapOk_two (a b va vb : GoString) (hab : a ≠ b) (ha : utf8Valid va)
    (hb : utf8Valid vb) :
    prometheus.labelMapOk [a, b] (<[b := vb]> (<[a := va]> (∅ : GMap GoString GoString))) := by
  refine ⟨by simp [hab], ?_, ?_⟩
  · intro k
    by_cases hkb : k = b
    · subst hkb; simp
    · by_cases hka : k = a
      · subst hka; simp [Ne.symm hab]
      · simp [hka, hkb, Ne.symm hka, Ne.symm hkb]
  · intro k w hw
    by_cases hkb : b = k
    · subst hkb; simp at hw; subst hw; exact hb
    · by_cases hka : a = k
      · subst hka; simp [hkb] at hw; subst hw; exact ha
      · simp [hka, hkb] at hw

/-- A three-entry label map for a three-label vector. -/
private theorem labelMapOk_three (a b c va vb vc : GoString) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : utf8Valid va) (hb : utf8Valid vb) (hc : utf8Valid vc) :
    prometheus.labelMapOk [a, b, c]
      (<[c := vc]> (<[b := vb]> (<[a := va]> (∅ : GMap GoString GoString)))) := by
  refine ⟨by simp [hab, hac, hbc], ?_, ?_⟩
  · intro k
    by_cases hkc : k = c
    · subst hkc; simp
    · by_cases hkb : k = b
      · subst hkb; simp [Ne.symm hbc]
      · by_cases hka : k = a
        · subst hka; simp [Ne.symm hab, Ne.symm hac]
        · simp [hka, hkb, hkc, Ne.symm hka, Ne.symm hkb, Ne.symm hkc]
  · intro k w hw
    by_cases hkc : c = k
    · subst hkc; simp at hw; subst hw; exact hc
    · by_cases hkb : b = k
      · subst hkb; simp [hkc] at hw; subst hw; exact hb
      · by_cases hka : a = k
        · subst hka; simp [hkb, hkc] at hw; subst hw; exact ha
        · simp [hka, hkb, hkc] at hw

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

theorem etcdhttp.recordMetrics.wp_proof
    (hCWith : prometheus.CounterVec.With.spec (GF := GF) (hG := hG)) :
    etcdhttp.recordMetrics.spec (GF := GF) (hG := hG) := by
  intro ct name status hct hn hs
  wp_start
  ihave Hi : (go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.etcdhttpInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  iunfold go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.etcdhttpInit at Hi
  icases Hi with ⟨-, -, ⟨%gv, #Hgv, %Hgvok⟩, ⟨%cv, #Hcv, %Hcvl⟩⟩
  ihave #Hppkg : isPkgInitSome (PROP := IProp GF)
      pkg_id.github_com.prometheus.client_golang.prometheus $$ []
  · iPkgInit
  wp_auto
  wp_if_destruct
  all_goals
    try wp_auto
    wp_apply wp_map_make1 (K := GoString) (V := GoString) as %lm Hlm
    wp_apply wp_mapInsert go.string lm _ _ _ $$ [$Hlm] as Hlm
    wp_apply wp_mapInsert go.string lm _ _ _ $$ [$Hlm] as Hlm
    (try wp_auto)
    wp_apply Hgvok.2 lm _ _ $$ [Hlm] as %g ⟨%gi, %Hg, #Hgset, -⟩
    · iframe Hlm; iframe #; ipureintro
      exact labelMapOk_two _ _ _ _ (by decide) hct hn
    subst Hg
    (try wp_auto)
    wp_apply Hgset
    (try wp_auto)
    wp_apply wp_map_make1 (K := GoString) (V := GoString) as %lm2 Hlm
    wp_apply wp_mapInsert go.string lm2 _ _ _ $$ [$Hlm] as Hlm
    wp_apply wp_mapInsert go.string lm2 _ _ _ $$ [$Hlm] as Hlm
    wp_apply wp_mapInsert go.string lm2 _ _ _ $$ [$Hlm] as Hlm
    (try wp_auto)
    wp_apply hCWith cv lm2 _ _ _ $$ [Hlm] as %c ⟨%ci, %Hc, #Hcs, -⟩
    · iframe Hlm; iframe #; ipureintro
      exact ⟨Hcvl, labelMapOk_three _ _ _ _ _ _ (by decide) (by decide) (by decide) hct hn hs⟩
    subst Hc
    (try wp_auto)
    iunfold prometheus.counterSpec at Hcs
    icases Hcs with ⟨#Hinc, -⟩
    wp_apply Hinc
    (try wp_auto)
    iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial
