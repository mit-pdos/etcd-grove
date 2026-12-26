/-
Proof of `Spec/go_etcd_io/etcd/client/pkg/v3/logutil/ConvertToZapFormat.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.logutil.ConvertToZapFormat

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.Assumptions]
theorem logutil.ConvertToZapFormat.wp_proof (wp_Errorf : fmt.ErrorfErrs.spec (GF := GF) (hG := hG)) :
    logutil.ConvertToZapFormat.spec (GF := GF) (hG := hG) := by
  intro format
  wp_start
  ihave #Hv := go_etcd_io.etcd.client.pkg.v3.logutil.logutilInit_of_isPkgInit $$ Hpkg
  iunfold go_etcd_io.etcd.client.pkg.v3.logutil.logutilInit at Hv
  icases Hv with ⟨-, #Hfmt, -⟩
  wp_auto
  by_cases h1 : format = go!"console"
  · rw [decide_eq_true h1]
    wp_auto
    unfold go_etcd_io.etcd.client.pkg.v3.logutil.ConsoleLogFormat
    wp_auto
    iapply HΦ
    rw [show logutil.zapFormat format = some go!"console" from ite_eq_left h1]
    ipureintro; exact ⟨rfl, rfl⟩
  rw [decide_eq_false h1]
  wp_auto
  by_cases h2 : format = go!"json"
  · rw [decide_eq_true h2]
    wp_auto
    unfold go_etcd_io.etcd.client.pkg.v3.logutil.JSONLogFormat
    wp_auto
    iapply HΦ
    rw [show logutil.zapFormat format = some go!"json" from (ite_eq_right h1).trans (ite_eq_left (.inl h2))]
    ipureintro; exact ⟨rfl, rfl⟩
  rw [decide_eq_false h2]
  wp_auto
  by_cases h3 : format = go!""
  · rw [decide_eq_true h3]
    wp_auto
    iapply HΦ
    rw [show logutil.zapFormat format = some go!"json" from (ite_eq_right h1).trans (ite_eq_left (.inr h3))]
    ipureintro; exact ⟨rfl, rfl⟩
  rw [decide_eq_false h3]
  wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %asl ⟨Hasl, -⟩
  try wp_auto
  wp_apply wp_Errorf _ _ _ [] (by errargs_wf) $$ [$Hasl] as %ei #Hei
  · iapply BigSepL.bigSepL_nil.2; iempintro
  try wp_auto
  iapply HΦ
  rw [show logutil.zapFormat format = none from (ite_eq_right h1).trans (ite_eq_right (by simp only [h2, h3, _root_.or_self, not_false_eq_true]))]
  iexists ei
  iframe Hei
  ipureintro; exact ⟨rfl, rfl⟩

end proof

end EtcdGrove
end Perennial
