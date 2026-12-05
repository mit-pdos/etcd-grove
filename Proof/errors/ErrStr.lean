/- Lean-first (no Rocq counterpart).

# Errors whose `Error()` returns and whose tree is well formed (`http.errStrOk`, `http.errTreeOk`)

Moved unchanged from `Proof/net/http/Boundary.lean` (F2b-2 (a), 2026-12-05, ledger): the vocabulary is
about `errors` only, and the error sources below `net/http` (bbolt, `io`, `os`) state it of their errors
(the `errStrOk` of a streamed request body's `Read` errors, F2b-2 in `notes/audit.md`). The namespace
stays `http`, so no user changes. Generic in `HasLC` since F2b-2 (b) (2026-12-05: `io.CopyN`'s spec, generic, states it).
-/
module

public import Proof.errors.NewVar
public import Perennial.Proof.errors.Base
public import Perennial.Proof.ProofPrelude

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **An error `ei` is of a well-formed error tree** (persistent; Perennial's `errors.errorIsTree`):
for a pointer target, it is in a tree `S` whose `Is` and `Unwrap` methods return, and whose errors
of the target's type hold pointers (`errors.TreeTyped`, Go's typing): what `errors.Is(err, target)`
needs (`errors.Is.spec`). (2026-10-23, rafthttp stage 5c: the stream reader's `run` asks
`errors.Is` of the errors `dial` and `decodeLoop` return.) -/
def errTreeOk (ei : GoInterfaceOk) : IProp GF :=
  iprop(□ ∀ target : GoInterface,
    ⌜∀ tii, target = GoInterface.ok tii → _root_.Perennial.errors.IsPointerError tii⌝ -∗
    ∃ (S : GoInterface → Prop) (M : GoInterfaceOk → Prop),
      ⌜S (GoInterface.ok ei) ∧ _root_.Perennial.errors.TreeTyped S target⌝ ∗
      _root_.Perennial.errors.errorIsTree S M target)

instance errTreeOk_persistent (ei : GoInterfaceOk) : Persistent (errTreeOk (GF := GF) ei) := by
  unfold errTreeOk; infer_instance

/-- **An error whose `Error()` returns** (persistent; `nil`, or a value whose `Error` method
returns some string, of a well-formed error tree, `errTreeOk`, and which has no `Format` method):
what net/http's errors are (rafthttp logs them, `err.Error()`, and asks `errors.Is` of them; the
tree since 2026-10-23, stage 5c). No `Format` (premise-fixes-4, 2026-11-10): `fmt` prints such an
error with its `Error` (`fmt.argOk`); none of the errors net/http and rafthttp return has one
(`examples/premisefix/fmtarg`). Its `Error` is `Error() string` (fmt soundness 2, 2026-11-18: what
`fmt.argOk` asks since; true of every non-nil Go `error` value's dynamic type). -/
def errStrOk (e : GoInterface) : IProp GF :=
  iprop(⌜e = GoInterface.nil⌝ ∨ ∃ ei : GoInterfaceOk, ⌜e = GoInterface.ok ei⌝ ∗
    □ (∀ Φ : val → IProp GF, ▷ (∀ s : GoString, Φ #s) -∗
      WP (App (Val #(methods ei.ty go!"Error" ei.v)) (Val #())) {{ Φ }}) ∗ errTreeOk ei ∗
    ⌜methodSet ei.ty !! go!"Format" = none ∧
      methodSet ei.ty !! go!"Error" = some (go.signature.Signature [] false [go.string])⌝)

instance errStrOk_persistent (e : GoInterface) : Persistent (errStrOk (GF := GF) e) := by
  unfold errStrOk; infer_instance

/-- An `errors.New` error's `Error()` returns (`errorsNewVar`'s method fact), and it is a leaf of
an error tree (`ErrorStringLeaf`). (prove-http3, 2026-11-21: moved from rafthttp's `Codec.lean`.) -/
theorem errorString_errStrOk [_root_.Perennial.errors.Assumptions] (x : Loc) (msg : GoString) :
    ⊢ (□ ∀ Φ : val → IProp GF, ▷ Φ #msg -∗
        WP (App (Val #(methods (go.GoType.PointerType _root_.Perennial.errors.errorString.ty)
          go!"Error" #x)) (Val #())) {{ Φ }}) -∗
      errStrOk (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x) := by
  iintro #HM
  unfold errStrOk
  iright
  iexists ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩
  isplitr
  · ipureintro; rfl
  isplitr
  · iintro !> %Φ HΦ
    iapply HM
    inext
    iapply HΦ
  have hl := errorString_leaf x
  isplitl
  rotate_left
  · ipureintro; exact ⟨ErrorStringLeaf.noFormat, EtcdGrove.errorString_errorSig⟩
  unfold errTreeOk
  iintro !> %target %Ht
  iexists (· = interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x),
    (fun _ => False)
  isplitr
  · ipureintro
    exact ⟨rfl, _root_.Perennial.errors.treeTyped_pointer _ _ hl.1⟩
  iapply _root_.Perennial.errors.errorIsTree_leaf _ _ _ hl.2.1 hl.2.2

/-- `nil` is an error whose `Error()` returns (vacuously). -/
theorem errStrOk_nil : ⊢ errStrOk (GF := GF) GoInterface.nil := by
  unfold errStrOk
  ileft; ipureintro; rfl

end defs

end http
end EtcdGrove
end Perennial
