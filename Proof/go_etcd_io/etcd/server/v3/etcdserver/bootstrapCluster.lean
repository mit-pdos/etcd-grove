/-
Proof of `bootstrapCluster.spec` (claim #34, stage 2, 2026-11-25; `bootstrap.go:330-345` at the etcd
pin), by Go's case on the WAL record. A first start (`bwal == nil`): the switch's second case
(`bwal == nil && cfg.NewCluster`, the first is excluded by `bootCfgFresh`'s `NewCluster`),
`bootstrapNewClusterNoWAL`'s spec, then the error check. (Bootstrap restart S4-B, 2026-12-02) A restart
(`bwal.haveWAL`): the switch's third case, `bootstrapClusterWithWAL.spec`, then the error check.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapCluster
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapNewClusterNoWAL
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapClusterWithWAL

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `bootstrapCluster.wp_proofRun` for any predicate of the error (p2-su-err). -/
theorem bootstrapCluster.wp_proofRunErr (Er : GoInterface → IProp GF) [hA : ErrAny Er] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Q : IProp GF)
    (hWW : clusterWithRunErr Er cfg Q) : clusterRunErr Er cfg Q := by
    intro w prt dq bw dqm mt hw Hhw
    wp_start as ⟨#Hzlg, %Hcfg, Hpr, Hw, Hm⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hw with ⟨Hw, %Hwnn⟩
    iStructNamedPrefix Hw "W"
    wp_auto
    try rw [decide_eq_false Hwnn]
    try wp_auto
    try rw [decide_eq_false Hwnn]
    try wp_auto
    try rw [Hhw]
    try wp_auto
    try rw [decide_eq_false Hwnn]
    try wp_auto
    wp_apply (hWW bw.meta' dqm mt) $$ [Hpr Hm] as %c %err ⟨Hm, Hres⟩
    · iframe Hpr Hm; iframe #; ipureintro; exact Hcfg
    ihave Hw : (w ↦{dq} bw : IProp GF) $$ [Wlg WhaveWAL Ww Wst Wents Wsnapshot Wmeta']
    · iapply typedPointsto_combine _ _ _ Hwnn
      simp only [TypedPointsto.typedPointstoDef, Hhw]
      iframe
    try wp_auto
    icases Hres with (He | ⟨%Heq, Hok⟩)
    · ihave %Hne := hA.ne _ $$ He
      obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
        cases err with
        | nil => exact absurd rfl Hne
        | ok ei => exact ⟨ei, rfl⟩
      try wp_auto
      iapply HΦ
      iframe Hw Hm
      ileft; iexact He
    subst Heq
    try wp_auto
    iapply HΦ
    iframe Hw Hm
    iright
    isplitr
    · ipureintro; rfl
    iexact Hok

theorem bootstrapCluster.wp_proofRun (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Q : IProp GF)
    (hWW : clusterWithRun cfg Q) : clusterRun cfg Q :=
  bootstrapCluster.wp_proofRunErr errNe cfg Q hWW

theorem bootstrapCluster.wp_proof
    (hNew : bootstrapNewClusterNoWAL.spec (GF := GF) (hG := hG))
    (hWW : bootstrapClusterWithWAL.spec (GF := GF) (hG := hG)) :
    bootstrapCluster.spec (GF := GF) (hG := hG) := by
  intro cfg w U H prt dq bw dqm mt Hf Hr
  by_cases hw : w = null
  · -- a first start
    subst hw
    obtain ⟨Hfresh, HU, Hfips, HiOk⟩ := Hf rfl
    simp only [↓reduceIte]
    have hnc : cfg.NewCluster' = true := Hfresh.1
    wp_start as ⟨#Hzlg, #Hro, #Hrt, #Hnet⟩
    wp_auto
    rw [show decide (true = !cfg.NewCluster') = false by simp [hnc]]
    try wp_auto
    rw [show decide (true = cfg.NewCluster') = true by simp [hnc]]
    try wp_auto
    wp_apply (hNew cfg U H prt Hfresh HU Hfips HiOk) $$ [] as %c %err Hres
    · iframe #
    try wp_auto
    icases Hres with (%Hne | ⟨%Heq, Hok⟩)
    · obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
        cases err with
        | nil => exact absurd rfl Hne
        | ok ei => exact ⟨ei, rfl⟩
      try wp_auto
      iapply HΦ
      ileft; ipureintro; exact Hne
    subst Heq
    try wp_auto
    iapply HΦ
    iright
    isplitr
    · ipureintro; rfl
    iexact Hok
  · -- a restart
    have Hhw := Hr hw
    simp only [hw, ↓reduceIte]
    exact bootstrapCluster.wp_proofRun cfg _ (hWW cfg) w prt dq bw dqm mt hw Hhw

/-- The first start of `wp_proof` for any `Er` (`ErrAny`): the error is `bootstrapNewClusterNoWAL`'s. -/
theorem bootstrapCluster.wp_proofFreshErr (Er : GoInterface → IProp GF) [hA : ErrAny Er]
    (hNew : bootstrapNewClusterNoWAL.specErr Er (GF := GF) (hG := hG)) :
    bootstrapCluster.specFreshErr Er (GF := GF) (hG := hG) := by
  intro cfg U H prt Hfresh HU Hfips HiOk
  have hnc : cfg.NewCluster' = true := Hfresh.1
  wp_start as ⟨#Hzlg, #Hro, #Hrt, #Hnet⟩
  wp_auto
  rw [show decide (true = !cfg.NewCluster') = false by simp [hnc]]
  try wp_auto
  rw [show decide (true = cfg.NewCluster') = true by simp [hnc]]
  try wp_auto
  wp_apply (hNew cfg U H prt Hfresh HU Hfips HiOk) $$ [] as %c %err Hres
  · iframe #
  try wp_auto
  icases Hres with (He | ⟨%Heq, Hok⟩)
  · ihave %Hne := hA.ne _ $$ He
    obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl Hne
      | ok ei => exact ⟨ei, rfl⟩
    try wp_auto
    iapply HΦ
    ileft; iexact He
  subst Heq
  try wp_auto
  iapply HΦ
  iright
  isplitr
  · ipureintro; rfl
  iexact Hok

/-- The first start, with the members given or discovered. -/
theorem bootstrapCluster.wp_proofFreshSrcErr (Er : GoInterface → IProp GF) [hA : ErrAny Er] (D : Prop)
    (hNew : bootstrapNewClusterNoWAL.specSrcErr Er D (GF := GF) (hG := hG)) :
    bootstrapCluster.specFreshSrcErr Er D (GF := GF) (hG := hG) := by
  intro cfg U0 U H prt Hfresh HD HU Hfips HiOk HiOk1
  have hnc : cfg.NewCluster' = true := Hfresh.1
  wp_start as ⟨#Hzlg, #Hro, #Hrt, #Hnet, Hsrc⟩
  wp_auto
  rw [show decide (true = !cfg.NewCluster') = false by simp [hnc]]
  try wp_auto
  rw [show decide (true = cfg.NewCluster') = true by simp [hnc]]
  try wp_auto
  wp_apply (hNew cfg U0 U H prt Hfresh HD HU Hfips HiOk HiOk1) $$ [Hsrc] as %c %err ⟨Hsrc, Hres⟩
  · iframe #; iframe Hsrc
  try wp_auto
  icases Hres with (He | ⟨%Heq, Hok⟩)
  · ihave %Hne := hA.ne _ $$ He
    obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl Hne
      | ok ei => exact ⟨ei, rfl⟩
    try wp_auto
    iapply HΦ
    iframe Hsrc
    ileft; iexact He
  subst Heq
  try wp_auto
  iapply HΦ
  iframe Hsrc
  iright
  isplitr
  · ipureintro; rfl
  iexact Hok

end proof

end EtcdGrove
end Perennial
