/-
The trust boundary: `bcrypt.CompareHashAndPassword` (names only: password hashing is out of the
auth plan's scope, D-AU6; the auth plan's E2j, 2026-10-26).

(etcd-grove#94 N8, 2026-12-15) The table entry is pinned by the package's `Assumptions` to an `opaque`
body (`TrustedCode/`, goose `trusted`): the axiom is `bcrypt.CompareHashAndPassword.implOk`, of that body, with the model witness
`bcrypt.CompareHashAndPassword.implOk_witness`, and `bcrypt.CompareHashAndPassword.wp_proof` is a theorem from it.
-/
module

public import Spec.golang_org.x.crypto.bcrypt.CompareHashAndPassword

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

/-- `bcrypt.CompareHashAndPassword.spec` (`Spec/golang_org/x/crypto/bcrypt/CompareHashAndPassword.lean`) of a body `impl` in place of the table entry. -/
abbrev bcrypt.CompareHashAndPassword.implSpec (impl : val) : Prop :=
  ∀ (hash pw : GoSlice) (h p : List w8) (dh dp : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.golang_org.x.crypto.bcrypt ∗ hash ↦*{dh} h ∗
      pw ↦*{dp} p }}
    (App (App (Val impl) (Val #hash)) (Val #pw))
  {{ (err : GoInterface), RET #err; hash ↦*{dh} h ∗ pw ↦*{dp} p }}

include sem in
/-- **Trust boundary**: `bcrypt.CompareHashAndPassword.spec` of the `opaque` body `golang_org.x.crypto.bcrypt.CompareHashAndPassword.impl` (`TrustedCode/`, goose
`trusted`; etcd-grove#94 N8, 2026-12-15), to which the package's `Assumptions` pin the table entry. Until
then the axiom `bcrypt.CompareHashAndPassword.wp_proof` over the entry itself, which an instance could bind to another body. -/
axiom bcrypt.CompareHashAndPassword.implOk [_root_.Perennial.golang_org.x.crypto.bcrypt.Assumptions] : bcrypt.CompareHashAndPassword.implSpec (GF := GF) (hG := hG) _root_.Perennial.golang_org.x.crypto.bcrypt.CompareHashAndPassword.impl

/-- **A model of `golang_org.x.crypto.bcrypt.CompareHashAndPassword.impl`**: the body that returns a nil error, the slices untouched has `bcrypt.CompareHashAndPassword.implSpec`, in every
semantics instance, so interpreting the `opaque` as it turns `bcrypt.CompareHashAndPassword.implOk` into this theorem. -/
theorem bcrypt.CompareHashAndPassword.implOk_witness :
    bcrypt.CompareHashAndPassword.implSpec (GF := GF) (hG := hG)
      (λ: "hash", λ: "pw", #GoInterface.nil : val) := by
  intro hash pw h p dh dp
  wp_start as ⟨Hh, Hp⟩
  iapply HΦ
  iframe

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : golang_org.x.crypto.bcrypt.Assumptions]

/-- `bcrypt.CompareHashAndPassword.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem bcrypt.CompareHashAndPassword.wp_proof : bcrypt.CompareHashAndPassword.spec (GF := GF) (hG := hG) := by
  unfold bcrypt.CompareHashAndPassword.spec
  simp only [func_unfold]
  exact bcrypt.CompareHashAndPassword.implOk

end link

end EtcdGrove
end Perennial
