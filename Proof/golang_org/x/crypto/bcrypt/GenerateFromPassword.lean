/-
The trust boundary: `bcrypt.GenerateFromPassword` (names only: password hashing is out of the
auth plan's scope, D-AU6; the auth plan's E2x, 2026-10-26).

(etcd-grove#94 batch S, 2026-12-16) The table entry is pinned by the package's `Assumptions` to an `opaque`
body (`TrustedCode/`, goose `trusted`): the axiom is `bcrypt.GenerateFromPassword.implOk`, of that body, with the
model witness `bcrypt.GenerateFromPassword.implOk_witness`, and `bcrypt.GenerateFromPassword.wp_proof` is a theorem
from it. `InvalidCostError.Error`, the method of the second error type the post names, is pinned the same way
(`notes/axiom-review/pinS-http.md`).
-/
module

public import Spec.golang_org.x.crypto.bcrypt.GenerateFromPassword
public import Proof.golang_org.x.crypto.bcrypt.ModelHash
public import Proof.errors.NewVar
public import Perennial.Proof.errors.NewVar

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

/-- `bcrypt.GenerateFromPassword.spec` (`Spec/golang_org/x/crypto/bcrypt/GenerateFromPassword.lean`) of a body `impl`
in place of the table entry, and a hash function `H` in place of `bcrypt.rawHash`. -/
abbrev bcrypt.GenerateFromPassword.implSpec (H : Nat → List w8 → List w8 → List w8) (impl : val) : Prop :=
  ∀ (pw : GoSlice) (p : List w8) (dp : DFrac) (cost : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.golang_org.x.crypto.bcrypt ∗
      isPkgInit (PROP := IProp GF) pkg_id.crypto.rand ∗ pw ↦*{dp} p }}
    (App (App (Val impl) (Val #pw)) (Val #cost))
  {{ (h : GoSlice) (err : GoInterface), RET (PairV #h #err);
      pw ↦*{dp} p ∗
      ((∃ ei : GoInterfaceOk, ⌜err = GoInterface.ok ei ∧ _root_.Perennial.errors.isLeafError ei ∧
          methodSet ei.ty !! go!"Is" ≠ some (go.Signature [go.error] false [go.bool]) ∧
          methodSet ei.ty !! go!"GRPCStatus" = none ∧
          (methodSet ei.ty !! go!"Format" = none ∧
            methodSet ei.ty !! go!"Error" = some (go.signature.Signature [] false [go.string])) ∧
          ((_root_.Perennial.errors.IsPointerError ei ∧
              ei.ty = go.GoType.PointerType _root_.Perennial.errors.errorString.ty) ∨
            (ei.ty = golang_org.x.crypto.bcrypt.InvalidCostError.ty ∧ ∃ c : w64, ei.v = #c))⌝ ∗
          (∃ m : GoString, □ ∀ Φ : val → IProp GF, ▷ Φ #m -∗
            WP (App (Val #(methods ei.ty go!"Error" ei.v)) (Val #())) {{ Φ }}) ∗ ⌜h = slice.nil⌝ ∗
          ⌜72 < p.length ∨ 31 < sint.Z cost⌝) ∨
        ⌜err = GoInterface.nil⌝ ∗ ⌜p.length ≤ 72 ∧ sint.Z cost ≤ 31⌝ ∗ ∃ hs : List w8, h ↦* hs ∗
          ⌜bcrypt.isHashByOf H hs p ∧ hs.length = 60⌝) }}

include sem in
/-- **Trust boundary**: `bcrypt.GenerateFromPassword.spec` of the `opaque` body
`golang_org.x.crypto.bcrypt.GenerateFromPassword.impl` (`TrustedCode/`, goose `trusted`; etcd-grove#94 batch S,
2026-12-16), to which the package's `Assumptions` pin the table entry (and `InvalidCostError.Error.impl`, the
`Error` of the second error type the post names). Until then the axiom `bcrypt.GenerateFromPassword.wp_proof` over
the entry itself, which an instance could bind to another body. -/
axiom bcrypt.GenerateFromPassword.implOk [_root_.Perennial.golang_org.x.crypto.bcrypt.Assumptions] :
    bcrypt.GenerateFromPassword.implSpec (GF := GF) (hG := hG) bcrypt.rawHash
      _root_.Perennial.golang_org.x.crypto.bcrypt.GenerateFromPassword.impl

/-- **`bcrypt.GenerateFromPassword.implOk` has a model** (`bcrypt.GenerateFromPassword.model`), in every semantics
instance: interpreting the `opaque` as it turns the axiom into this theorem. Its errors are `errors.New` ones (the
translated `errors.New`, which the package's `Assumptions` pin through its `errors` import). -/
theorem bcrypt.GenerateFromPassword.implOk_witness [_root_.Perennial.golang_org.x.crypto.bcrypt.Assumptions] :
    bcrypt.GenerateFromPassword.implSpec (GF := GF) (hG := hG) bcrypt.modelHash
      bcrypt.GenerateFromPassword.model := by
  intro pw p dp cost
  wp_start as Hp
  ihave %Hlen := ownSlice_len _ _ _ $$ Hp
  wp_if_destruct
  · wp_alloc x as Hx
    iStructNamed Hx
    ipersist s
    (try wp_auto)
    iapply HΦ
    iframe
    ileft
    iexists ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩
    obtain ⟨hptr, hleaf, his, hgrpc, hfmt⟩ := errorString_errLeaf (x := x)
    isplitr
    · ipureintro; exact ⟨rfl, hleaf, his, hgrpc, hfmt, Or.inl ⟨hptr, rfl⟩⟩
    isplitr
    · iexists _
      imodintro
      iintro %Φ' HΦ'
      rw [method_unfold]
      wp_auto
      iexact HΦ'
    ipureintro; refine ⟨rfl, Or.inl ?_⟩; word
  (try wp_auto)
  wp_if_destruct
  · wp_alloc x as Hx
    iStructNamed Hx
    ipersist s
    (try wp_auto)
    iapply HΦ
    iframe
    ileft
    iexists ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩
    obtain ⟨hptr, hleaf, his, hgrpc, hfmt⟩ := errorString_errLeaf (x := x)
    isplitr
    · ipureintro; exact ⟨rfl, hleaf, his, hgrpc, hfmt, Or.inl ⟨hptr, rfl⟩⟩
    isplitr
    · iexists _
      imodintro
      iintro %Φ' HΦ'
      rw [method_unfold]
      wp_auto
      iexact HΦ'
    ipureintro; refine ⟨rfl, Or.inr ?_⟩; word
  (try wp_auto)
  wp_apply wp_bytes_to_string pw p dp $$ Hp as Hp
  wp_apply bcrypt.wp_modelBit p
  by_cases hb : bcrypt.fifth p = W8 49 <;>
    simp only [hb, _root_.decide_true, _root_.decide_false, decide_false] <;> (try wp_auto)
  · skip
    wp_apply wp_string_to_bytes (go!"$2a$10$....................................................1") as %sl ⟨Hsl, -⟩
    try wp_auto
    iapply HΦ
    iframe Hp
    iright
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; constructor <;> word
    iexists _
    iframe Hsl
    ipureintro
    refine ⟨⟨10, List.replicate 16 0, ⟨by decide, by decide, by simp⟩, ?_⟩, by decide⟩
    unfold bcrypt.modelHash
    rw [bcrypt.keyOf_fifth]
    simp only [hb, ite_true, ite_false]
    decide
  · skip
    wp_apply wp_string_to_bytes (go!"$2a$10$....................................................0") as %sl ⟨Hsl, -⟩
    try wp_auto
    iapply HΦ
    iframe Hp
    iright
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; constructor <;> word
    iexists _
    iframe Hsl
    ipureintro
    refine ⟨⟨10, List.replicate 16 0, ⟨by decide, by decide, by simp⟩, ?_⟩, by decide⟩
    unfold bcrypt.modelHash
    rw [bcrypt.keyOf_fifth]
    simp only [hb, ite_true, ite_false]
    decide

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : golang_org.x.crypto.bcrypt.Assumptions]

/-- `bcrypt.GenerateFromPassword.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem bcrypt.GenerateFromPassword.wp_proof : bcrypt.GenerateFromPassword.spec (GF := GF) (hG := hG) := by
  unfold bcrypt.GenerateFromPassword.spec
  simp only [func_unfold]
  exact bcrypt.GenerateFromPassword.implOk

end link

end EtcdGrove
end Perennial
