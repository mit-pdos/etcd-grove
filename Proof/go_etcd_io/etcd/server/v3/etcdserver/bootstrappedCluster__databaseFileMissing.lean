/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrappedCluster__databaseFileMissing.lean`.
Lean-first (bootstrap restart S1, 2026-11-29).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedCluster__databaseFileMissing
public import Spec.github_com.Masterminds.semver.v3.New
public import Spec.github_com.Masterminds.semver.v3.Version__LessThan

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

theorem bootstrappedCluster.databaseFileMissing.wp_proof
    (hNew : semver.New.spec (GF := GF) (hG := hG))
    (hLt : semver.Version.LessThan.spec (GF := GF) (hG := hG)) :
    bootstrappedCluster.databaseFileMissing.spec (GF := GF) (hG := hG) := by
  intro c s bc sto bk dq dqs dqb
  wp_start as ⟨Hc, Hs, Hb, #Hcv, Hva⟩
  iunfold clusterVersionMono at Hcv
  icases Hcv with ⟨%Hnn, #Hv⟩
  -- (AR-8) the apply thread's share of the version slot, lent to both reads
  iunfold membership.rcVerApp at Hva
  icases Hva with ⟨%γv, %bv, Hvat⟩
  ihave Htok : membership.rcVerTok (GF := GF) bc.cl' (some (γv, bv)) $$ [Hvat]
  · rw [membership.rcVerTok_some]; iexact Hvat
  icases typedPointsto_not_null_dup _ _ _ $$ Hc with ⟨Hc, %Hcnn⟩
  iStructNamedPrefix Hc "C"
  icases typedPointsto_not_null_dup _ _ _ $$ Hs with ⟨Hs, %Hsnn⟩
  iStructNamedPrefix Hs "S"
  icases typedPointsto_not_null_dup _ _ _ $$ Hb with ⟨Hb, %Hbnn⟩
  iStructNamedPrefix Hb "K"
  wp_auto
  ihave #Hv0 := Hv $$ %(some (γv, bv))
  wp_apply Hv0 $$ [Htok] as %v Hr
  · iexact Htok
  icases Hr with ⟨Hr, Htok, %Hret⟩
  icases Hr with (%hv | ⟨%hv, #Hx⟩)
  · -- the version unknown: not a v3 cluster
    subst hv
    wp_auto
    ihave Hc : (c ↦{dq} bc : IProp GF) $$ [Cremotes Ccl CnodeID]
    · iapply typedPointsto_combine _ _ _ Hcnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ihave Hs : (s ↦{dqs} sto : IProp GF) $$ [Sbackend Swal]
    · iapply typedPointsto_combine _ _ _ Hsnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ihave Hb : (sto.backend' ↦{dqb} bk : IProp GF) $$ [KbeHooks Kbe Kci KbeExist Ksnapshot]
    · iapply typedPointsto_combine _ _ _ Hbnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ihave Hva : membership.rcVerApp (GF := GF) bc.cl' $$ [Htok]
    · iunfold membership.rcVerApp; iexists γv, bv; rw [← membership.rcVerTok_some]; iexact Htok
    iapply HΦ
    iframe
    ipureintro; intro _; rfl
  · (try wp_auto)
    simp only [decide_eq_false hv, Bool.not_false]
    (try wp_auto)
    wp_apply hNew as %o ⟨%ho, %orig, #Ho⟩
    have hb : bv = true := by
      cases bv
      · exact absurd ((Hret _ _ rfl).2 rfl) hv
      · rfl
    ihave #Hv1 := Hv $$ %(some (γv, bv))
    wp_apply Hv1 $$ [Htok] as %v' Hr'
    · iexact Htok
    icases Hr' with ⟨Hr', Htok, %Hret'⟩
    icases Hr' with (%hf | ⟨%hv', ⟨%x', #Hx'⟩⟩)
    · exact absurd ((Hret' _ _ rfl).1 hf) (by simp [hb])
    wp_apply (hLt v' o DFrac.discard DFrac.discard x' _) $$ [Hx' Ho] as ⟨-, -⟩
    · iframe #
    wp_auto
    wp_if_destruct
    · (try wp_auto)
      ihave Hc : (c ↦{dq} bc : IProp GF) $$ [Cremotes Ccl CnodeID]
      · iapply typedPointsto_combine _ _ _ Hcnn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      ihave Hs : (s ↦{dqs} sto : IProp GF) $$ [Sbackend Swal]
      · iapply typedPointsto_combine _ _ _ Hsnn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      ihave Hb : (sto.backend' ↦{dqb} bk : IProp GF) $$ [KbeHooks Kbe Kci KbeExist Ksnapshot]
      · iapply typedPointsto_combine _ _ _ Hbnn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      ihave Hva : membership.rcVerApp (GF := GF) bc.cl' $$ [Htok]
      · iunfold membership.rcVerApp; iexists γv, bv; rw [← membership.rcVerTok_some]; iexact Htok
      iapply HΦ
      iframe
      ipureintro; intro _; rfl
    · (try wp_auto)
      ihave Hc : (c ↦{dq} bc : IProp GF) $$ [Cremotes Ccl CnodeID]
      · iapply typedPointsto_combine _ _ _ Hcnn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      ihave Hs : (s ↦{dqs} sto : IProp GF) $$ [Sbackend Swal]
      · iapply typedPointsto_combine _ _ _ Hsnn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      ihave Hb : (sto.backend' ↦{dqb} bk : IProp GF) $$ [KbeHooks Kbe Kci KbeExist Ksnapshot]
      · iapply typedPointsto_combine _ _ _ Hbnn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      ihave Hva : membership.rcVerApp (GF := GF) bc.cl' $$ [Htok]
      · iunfold membership.rcVerApp; iexists γv, bv; rw [← membership.rcVerTok_some]; iexact Htok
      iapply HΦ
      iframe
      ipureintro; intro h; simp [h]

end proof

end EtcdGrove
end Perennial
