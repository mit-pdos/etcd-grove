/-
The trust boundary: `bcrypt.CompareHashAndPassword` (names only: password hashing is out of the
auth plan's scope, D-AU6; the auth plan's E2j, 2026-10-26).

(etcd-grove#94 N8, 2026-12-15) The table entry is pinned by the package's `Assumptions` to an `opaque`
body (`TrustedCode/`, goose `trusted`): the axiom is `bcrypt.CompareHashAndPassword.implOk`, of that body, with the model witness
`bcrypt.CompareHashAndPassword.implOk_witness`, and `bcrypt.CompareHashAndPassword.wp_proof` is a theorem from it.
-/
module

public import Spec.golang_org.x.crypto.bcrypt.CompareHashAndPassword
public import Proof.golang_org.x.crypto.bcrypt.ModelHash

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

/-- `bcrypt.CompareHashAndPassword.spec` (`Spec/golang_org/x/crypto/bcrypt/CompareHashAndPassword.lean`) of a body `impl` in place of the table entry, and a hash function `H` in place of `bcrypt.rawHash`. -/
abbrev bcrypt.CompareHashAndPassword.implSpec (H : Nat → List w8 → List w8 → List w8) (impl : val) : Prop :=
  ∀ (hash pw : GoSlice) (h p : List w8) (dh dp : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.golang_org.x.crypto.bcrypt ∗ hash ↦*{dh} h ∗
      pw ↦*{dp} p }}
    (App (App (Val impl) (Val #hash)) (Val #pw))
  {{ (err : GoInterface), RET #err; hash ↦*{dh} h ∗ pw ↦*{dp} p ∗
      ⌜bcrypt.verdictBy H h p (err = GoInterface.nil)⌝ }}

include sem in
/-- **Trust boundary**: `bcrypt.CompareHashAndPassword.spec` of the `opaque` body `golang_org.x.crypto.bcrypt.CompareHashAndPassword.impl` (`TrustedCode/`, goose
`trusted`; etcd-grove#94 N8, 2026-12-15), to which the package's `Assumptions` pin the table entry. Until
then the axiom `bcrypt.CompareHashAndPassword.wp_proof` over the entry itself, which an instance could bind to another body. -/
axiom bcrypt.CompareHashAndPassword.implOk [_root_.Perennial.golang_org.x.crypto.bcrypt.Assumptions] : bcrypt.CompareHashAndPassword.implSpec (GF := GF) (hG := hG) bcrypt.rawHash _root_.Perennial.golang_org.x.crypto.bcrypt.CompareHashAndPassword.impl

/-- **`bcrypt.CompareHashAndPassword.implOk` has a model**: the body `bcrypt.CompareHashAndPassword.model`, at the
hash function `bcrypt.modelHash`, in every semantics instance. The two other bcrypt axioms hold at the same
hash function (`bcrypt.GenerateFromPassword.implOk_witness`, `bcrypt.noCollision_aaPw_witness`), so the three
are consistent together. -/
theorem bcrypt.CompareHashAndPassword.implOk_witness [_root_.Perennial.golang_org.x.crypto.bcrypt.Assumptions] :
    bcrypt.CompareHashAndPassword.implSpec (GF := GF) (hG := hG) bcrypt.modelHash
      bcrypt.CompareHashAndPassword.model := by
  intro hash pw h p dh dp
  wp_start as ⟨Hh, Hp⟩
  wp_apply wp_bytes_to_string hash h dh $$ Hh as Hh
  try wp_auto
  wp_apply wp_bytes_to_string pw p dp $$ Hp as Hp
  try wp_auto
  wp_apply bcrypt.wp_modelBit p
  try wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %Hlen
  by_cases h0 : h.length = 0
  · obtain rfl := List.eq_nil_of_length_eq_zero h0
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    intro cost salt k _ e
    simp [bcrypt.record] at e
  have hn0 : decide (W64 (h.length : Int) = W64 0) = false := by
    simp only [decide_eq_false_iff_not]; word
  rw [hn0]
  obtain ⟨x, hx⟩ : ∃ x, h[h.length - 1]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  wp_auto
  have hi : sint.nat (W64 (h.length : Int) - W64 1) = h.length - 1 := by word
  have hp0 : 0 ≤ sint.Z (W64 (h.length : Int) - W64 1) := by word
  simp only [hi, hp0, ite_true, hx]
  wp_auto
  by_cases hb : bcrypt.fifth p = W8 49 <;> by_cases hl : x = W8 49 <;>
    simp only [hb, hl, _root_.decide_true, _root_.decide_false, decide_false] <;> wp_auto
  · iapply HΦ; iframe; ipureintro
    exact bcrypt.verdictBy_modelHash hx (by rw [bcrypt.keyOf_fifth]; simp only [hb, hl] <;> simp)
  · wp_alloc e as He
    wp_auto
    iapply HΦ; iframe; ipureintro
    exact bcrypt.verdictBy_modelHash hx (by rw [bcrypt.keyOf_fifth]; simp only [hb, hl] <;> simp)
  · wp_alloc e as He
    wp_auto
    iapply HΦ; iframe; ipureintro
    exact bcrypt.verdictBy_modelHash hx (by rw [bcrypt.keyOf_fifth]; simp only [hb, hl] <;> simp)
  · iapply HΦ; iframe; ipureintro
    exact bcrypt.verdictBy_modelHash hx (by rw [bcrypt.keyOf_fifth]; simp only [hb, hl] <;> simp)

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
