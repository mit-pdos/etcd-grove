/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/migrationPlan__unsafeExecute.lean` (#102 item 11 stage 2, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.migrationPlan__unsafeExecute
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.migrationStep__unsafeExecute
public import Spec.github_com.Masterminds.semver.v3.Version__String
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Logger__Info

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.storage.schema

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

theorem schema.migrationPlan.unsafeExecute.wp_proof
    (hSt : schema.migrationStep.unsafeExecute.spec (GF := GF) (hG := hG))
    (hStr : semver.Version.String.spec (GF := GF) (hG := hG))
    (hZStr : zap.String.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    schema.migrationPlan.unsafeExecute.spec (GF := GF) (hG := hG) := by
  intro lg tx p sts SV Tok
  wp_start as ⟨#Hlg, #Hps, #Hok, #Hr, #Hp, #Hd, HT⟩
  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave %Hlen := ownSlice_len _ _ _ $$ Hps
  wp_auto
  ihave Hinv : (∃ (n : Nat) (s : migrationStep),
      "i" ∷ i_ptr ↦ W64 (n : Int) ∗ "s" ∷ s_ptr ↦ s ∗ "tx" ∷ tx_ptr ↦ GoInterface.ok tx ∗
      "lg" ∷ lg_ptr ↦ lg ∗ "err" ∷ err_ptr ↦ GoInterface.nil ∗ "HT" ∷ Tok ∗ "%Hn" ∷ ⌜n ≤ sts.length⌝ ∗
      "HΦ" ∷ (Tok -∗ Φ #(GoInterface.nil)) : IProp GF) $$ [i s tx lg err HT HΦ]
  · iexists 0, _
    iframe
    ipureintro; omega
  wp_for Hinv
  by_cases hn : n < sts.length
  · have hc : sint.Z (W64 (n : Int)) < sint.Z p.len := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    have h0 : (0 : Int) ≤ sint.Z (W64 (n : Int)) := by word
    (try simp only [h0, hc, and_self, ↓reduceIte])
    have hsm : (sint.Z (W64 (n : Int))).toNat = n := by word
    wp_apply (wp_load_slice_index (t := migrationStep.ty) p (sint.Z (W64 (n : Int))) sts DFrac.discard sts[n] h0) $$ [Hps] as _
    · iframe Hps; ipureintro; rw [hsm]; exact List.getElem?_eq_getElem hn
    (try wp_auto)
    ihave #Hst := Hok $$ %sts[n] %(List.getElem_mem hn)
    ihave %htgt : ⌜∃ ma mi o, sts[n].target' = go_etcd_io.etcd.api.v3.version.verOf ma mi o⌝ $$ []
    · iunfold schema.migStepOk at Hst
      icases Hst with ⟨%h, -⟩
      ipureintro; exact h
    have hw : ∀ s, (s = [] ∨ s = semver.render sts[n].target') → schema.svWritten s := by
      intro s hs
      rcases hs with hs | hs
      · exact Or.inl hs
      · obtain ⟨ma, mi, o, h⟩ := htgt
        rw [hs, h]; exact schema.svWritten_render ma mi o
    wp_method_call
    wp_call
    (try wp_auto)
    wp_apply (hSt lg tx sts[n] SV Tok) $$ [$HT] as HT
    · iframe Hst Hr Hd
      iapply schema.svPutSpec_mono _ _ _ _ hw $$ Hp
    (try wp_auto)
    ihave %Hsnn := typedPointsto_not_null _ _ _ $$ s
    iStructNamed s
    wp_apply hStr $$ [$target] as target
    ihave s : s_ptr ↦ sts[n] $$ [target actions]
    · iapply typedPointsto_combine _ _ _ Hsnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    (try wp_auto)
    wp_apply hZStr as %f -
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
    isplitr
    · ipureintro; rfl
    iintro %fs ⟨Hfs, -⟩
    (try wp_auto)
    wp_apply hInfo $$ []
    · iframe #
    (try wp_auto)
    iapply wp_for_post_do
    (try wp_auto)
    iexists n + 1, sts[n]
    have hw : W64 (n : Int) + W64 1 = W64 ((n + 1 : Nat) : Int) := by word
    rw [hw]
    iframe
    ipureintro; omega
  · have hc : ¬ sint.Z (W64 (n : Int)) < sint.Z p.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    iapply HΦ; iexact HT

end proof

end EtcdGrove
end Perennial
