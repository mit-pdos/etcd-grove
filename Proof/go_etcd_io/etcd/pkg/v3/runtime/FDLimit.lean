/-
Proof of `Spec/go_etcd_io/etcd/pkg/v3/runtime/FDLimit.lean`, over the trusted model
(`TrustedCode/go_etcd_io/etcd/pkg/v3/runtime.lean`; prove-ps2-srvgoroutines, 2026-11-24).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.runtime.FDLimit
public import Proof.syscall.ErrorOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.runtime.Assumptions]

/-- What the model gives: the spec's outcomes, the limit below `2 ^ 31`. -/
theorem runtime.FDLimit.wp_proofBounded :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.runtime }}
      (App (Val (@! go_etcd_io.etcd.pkg.v3.runtime.FDLimit)) (Val #()))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        ⌜(err = GoInterface.nil ∨ n = W64 0) ∧ uint.Z n < 2 ^ 31⌝ ∗ fmtErrorOkOrNil err }} := by
  wp_start
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  (try wp_auto)
  wp_apply wp_ArbitraryInt as %e -
  by_cases he : e = W64 0
  · subst he
    rw [decide_eq_true (rfl : W64 0 = W64 0)]
    (try wp_auto)
    wp_apply wp_ArbitraryInt as %n -
    (try wp_auto)
    by_cases hn : uint.Z n < uint.Z (W64 (2 ^ 31))
    · rw [decide_eq_true hn]
      (try wp_auto)
      iapply HΦ
      isplitr
      · ipureintro; exact ⟨.inl rfl, by word⟩
      iapply fmtErrorOkOrNil_nil
    · rw [decide_eq_false hn]
      (try wp_auto)
      iapply HΦ
      isplitr
      · ipureintro; exact ⟨.inl rfl, by word⟩
      iapply fmtErrorOkOrNil_nil
  · rw [decide_eq_false he]
    (try wp_auto)
    wp_apply wp_errno
    (try wp_auto)
    iapply HΦ
    isplitr
    · ipureintro; exact ⟨.inr rfl, by word⟩
    iapply fmtErrorOkOrNil_of
    iapply (errnoErr_fmtErrorOk e he) $$ Hsys

theorem runtime.FDLimit.wp_proof : runtime.FDLimit.spec (GF := GF) (hG := hG) := by
  iintro %Φ #Hp HΦ
  iapply runtime.FDLimit.wp_proofBounded $$ Hp
  inext
  iintro %n %err ⟨%h, #He⟩
  iapply HΦ
  isplitr
  · ipureintro; exact h.1
  iexact He

end proof

end EtcdGrove
end Perennial
