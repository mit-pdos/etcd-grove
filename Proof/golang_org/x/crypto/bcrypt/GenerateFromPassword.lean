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
public import Proof.errors.NewVar
public import Perennial.Proof.errors.NewVar

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section models
variable [GooseExts] [GoGlobalContext]

/-- `a > b` on Go `int`s, as goose writes a comparison in a condition. -/
def bcrypt.gtIntE (a b : Expr) : Expr :=
  App (Val (GoInstruction (Convert go.untypedBool go.bool)))
    (App (Val (GoInstruction (GoOp GoGt go.int))) (Pair a b))

/-- **A model of `GenerateFromPassword`**: a password over 72 bytes, or a cost above 31 (signed), gives a nil hash and
an `errors.New` error (`errors.New.impl`, Perennial's translation of `errors.New`); otherwise a nil hash (an empty byte slice) and no error. (Go returns `ErrPasswordTooLong` or an
`InvalidCostError` in the first case and a fresh hash in the second; the spec allows the model's choices.) -/
def bcrypt.GenerateFromPassword.model : val :=
  LamV "pw" (Lam "cost"
    (If (bcrypt.gtIntE
          (App (App (Val (GoInstruction (FuncResolve go.len [go.GoType.SliceType go.byte]))) (Val #()))
            (Var "pw"))
          (Val #(W64 72)))
      (Pair (Val #(slice.nil : GoSlice))
        (App (Val _root_.Perennial.errors.New.impl) (Val #(go!"bcrypt: password length exceeds 72 bytes"))))
      (If (bcrypt.gtIntE (Var "cost") (Val #(W64 31)))
        (Pair (Val #(slice.nil : GoSlice))
          (App (Val _root_.Perennial.errors.New.impl) (Val #(go!"bcrypt: invalid cost"))))
        (Pair (Val #(slice.nil : GoSlice)) (Val #GoInterface.nil)))))

end models

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `bcrypt.GenerateFromPassword.spec` (`Spec/golang_org/x/crypto/bcrypt/GenerateFromPassword.lean`) of a body `impl`
in place of the table entry. -/
abbrev bcrypt.GenerateFromPassword.implSpec (impl : val) : Prop :=
  ∀ (pw : GoSlice) (p : List w8) (dp : DFrac) (cost : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.golang_org.x.crypto.bcrypt ∗ pw ↦*{dp} p }}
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
        ⌜err = GoInterface.nil⌝ ∗ ⌜p.length ≤ 72 ∧ sint.Z cost ≤ 31⌝ ∗ ∃ hs : List w8, h ↦* hs) }}

include sem in
/-- **Trust boundary**: `bcrypt.GenerateFromPassword.spec` of the `opaque` body
`golang_org.x.crypto.bcrypt.GenerateFromPassword.impl` (`TrustedCode/`, goose `trusted`; etcd-grove#94 batch S,
2026-12-16), to which the package's `Assumptions` pin the table entry (and `InvalidCostError.Error.impl`, the
`Error` of the second error type the post names). Until then the axiom `bcrypt.GenerateFromPassword.wp_proof` over
the entry itself, which an instance could bind to another body. -/
axiom bcrypt.GenerateFromPassword.implOk [_root_.Perennial.golang_org.x.crypto.bcrypt.Assumptions] :
    bcrypt.GenerateFromPassword.implSpec (GF := GF) (hG := hG)
      _root_.Perennial.golang_org.x.crypto.bcrypt.GenerateFromPassword.impl

/-- **`bcrypt.GenerateFromPassword.implOk` has a model** (`bcrypt.GenerateFromPassword.model`), in every semantics
instance: interpreting the `opaque` as it turns the axiom into this theorem. Its errors are `errors.New` ones (the
translated `errors.New`, which the package's `Assumptions` pin through its `errors` import). -/
theorem bcrypt.GenerateFromPassword.implOk_witness [_root_.Perennial.golang_org.x.crypto.bcrypt.Assumptions] :
    bcrypt.GenerateFromPassword.implSpec (GF := GF) (hG := hG) bcrypt.GenerateFromPassword.model := by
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
  iapply HΦ
  iframe
  iright
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; constructor <;> word
  iexists []
  iapply ownSlice_nil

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
