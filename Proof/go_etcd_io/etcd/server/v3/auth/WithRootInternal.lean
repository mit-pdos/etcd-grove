/-
Proof of the spec of the same name (pr-nocrash/etcd-22493, 2026-11-27): `WithRootInternal` with auth
off, over `WithRoot`'s spec and the caller's `IsAuthEnabled` contract. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.auth.WithRootInternal

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth auth

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

theorem auth.WithRootInternal.wp_proof
    (hWR : auth.authStore.WithRoot.spec (GF := GF) (hG := hG)) :
    auth.WithRootInternal.spec (GF := GF) (hG := hG) := by
  intro st tp RD ctx
  wp_start as ⟨HRD, #Htp, %Hnp, #HIE⟩
  wp_auto
  cases htp : tp with
  | nil =>
    wp_auto
    wp_apply hWR st RD ctx $$ [HRD] as HRD
    · iframe #; iframe HRD
    iapply HΦ; iexact HRD
  | ok ti =>
    obtain ⟨tty, tv⟩ := ti
    have htv : tv.isPanic = false := Hnp _ htp
    by_cases hj : tty = go.GoType.PointerType tokenJWT.ty
    · simp only [hj, _root_.decide_true, ↓reduceIte]
      wp_auto
      wp_apply HIE $$ HRD as %b ⟨HRD, Hv⟩
      iunfold enabledVerdict at Hv
      icases Hv with %Hb
      subst Hb
      wp_auto
      wp_apply hWR st RD ctx $$ [HRD] as HRD
      · iframe #; iframe HRD
      iapply HΦ; iexact HRD
    · simp only [hj, _root_.decide_false, ↓reduceIte]
      wp_auto
      wp_apply hWR st RD ctx $$ [HRD] as HRD
      · iframe #; iframe HRD
      iapply HΦ; iexact HRD

end proof

end EtcdGrove
end Perennial
