/-
**The shared interpretations of net/http's error predicates** (`netErrRaw`, `transportErrRaw`; etcd-grove#94 pinH
H1v, 2026-12-16; `Interp.lean`): the error of the consistency-only reading, which `RoundTrip` returns when its dial
fails. Untrusted.

**The model error** is `context.DeadlineExceeded`'s value, `deadlineExceededError{}` (`deErr`): what a dial that
times out amounts to. Go's (go1.27.3) `Transport.RoundTrip` returns the dial's error as it is (`transport.go:714-718`,
`getConn`'s result; `dialConn`'s `wrapErr` returns it unwrapped when no proxy is used, `transport.go:1871-1877`;
`dial`, `transport.go:1372-1379`), and
etcd's transport dials with a `net.Dialer` of timeout `dialtimeoutd` (`client/pkg/transport/transport.go:43-48`,
`timeout_transport.go`): a dial that times out returns a `*net.OpError` wrapping `net`'s `errTimeout`, whose `Is`
answers `true` for `context.DeadlineExceeded` (go1.27.3 `net/net.go:615-636`, `errTimeout`, `timeoutError.Is`). The model collapses that
tree to the sentinel it stands for. What the axioms state of a `netErr`/`transportErr` holds of both: its `Error()`
returns and its tree is well formed (`errStrOk`), and `errors.Is` of it against an `errors.New` sentinel of the
program's (`rafthttp.errMemberRemoved`, `lease.ErrLeaseNotFound`) answers `false` (`WitErr.lean`).

**Why not an `*errorString` leaf**: the interpretation is a pure reading of the error value (until the heap fixup of
2026-12-16 the opaques took no heap instance; they now take `[HeapGS] [go.Semantics]`, which the reading ignores). A pure reading
cannot tell two `*errorString` pointers apart (that takes the message cells, `errStrCell`, heap facts), so the
consumers' `errors.Is(e, sentinel) = false` would be unprovable; a leaf of another dynamic type is told apart from
every `*errorString` sentinel by its type alone. The interpretation pins only the type
(`go.GoType.Named "context.deadlineExceededError" []`, `context.deadlineExceededError.ty` unfolded: `.ty` takes a
`GoGlobalContext`, which the opaques do not).
-/
module

public import Proof.net.http.Boundary
public import Proof.errors.CtxErr

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

open Iris Iris.BI

section interp
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors}

/-- **The consistency-only reading's error** (pure): a non-nil error of dynamic type
`context.deadlineExceededError` (`context.DeadlineExceeded`'s type; see the file header). -/
def modelErr (e : GoInterface) : IProp GF :=
  iprop(⌜∃ ii : GoInterfaceOk, e = GoInterface.ok ii ∧
    ii.ty = go.GoType.Named go!"context.deadlineExceededError" []⌝)

/-- `netErrRaw`'s interpretation: `RoundTrip`'s dial error (`modelErr`). -/
def netErrRaw.interp [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (e : GoInterface) : IProp GF := modelErr e

set_option linter.unusedVariables false in
/-- `transportErrRaw`'s interpretation: `Client.Do`'s error is the transport's (go1.27.3 `client.go:609-751`, wrapped in a
`*url.Error` there, `uerr`; the model's `Do` returns the dial error itself, `modelErr`). -/
def transportErrRaw.interp [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (ctx : GoInterfaceOk) (e : GoInterface) : IProp GF := modelErr e

end interp

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `context.DeadlineExceeded`'s value, `deadlineExceededError{}` (Perennial's `context.isInit`), as a literal: the
model error the model bodies return (without reading the global, so without `isPkgInit context`). -/
abbrev deErr : GoInterface :=
  interface.mkOk _root_.Perennial.context.deadlineExceededError.ty
    #(zero_val _root_.Perennial.context.deadlineExceededError)

omit [GooseSemantics] [GooseInterp] in
/-- The model error is `modelErr`. -/
theorem modelErr_deErr : ⊢ modelErr (GF := GF) deErr := by
  unfold modelErr
  ipureintro
  exact ⟨_, rfl, by unfold _root_.Perennial.context.deadlineExceededError.ty; rfl⟩

omit [GooseSemantics] [GooseInterp] in
/-- The model error is not `nil`. -/
theorem deErr_ne_nil : deErr ≠ GoInterface.nil := by
  simp

omit [GooseSemantics] [GooseInterp] in
/-- `modelErr`'s type is `deadlineExceededError`'s. -/
theorem modelErr_ty (e : GoInterface) :
    modelErr (GF := GF) e ⊢
      ⌜∃ ii : GoInterfaceOk, e = GoInterface.ok ii ∧ ii.ty = _root_.Perennial.context.deadlineExceededError.ty⌝ := by
  unfold modelErr
  iintro %h
  ipureintro
  obtain ⟨ii, he, hty⟩ := h
  exact ⟨ii, he, by unfold _root_.Perennial.context.deadlineExceededError.ty; exact hty⟩

omit [GooseSemantics] [GooseInterp] in
/-- `deadlineExceededError` is no pointer type. -/
theorem deadlineExceededError_ty_ne_ptr (T : go.GoType) :
    _root_.Perennial.context.deadlineExceededError.ty ≠ go.GoType.PointerType T := by
  unfold _root_.Perennial.context.deadlineExceededError.ty; simp

variable [ctx_sem : _root_.Perennial.context.Assumptions]

/-- **The model error's `Error()` returns, and its tree is a leaf** (`errStrOk`): `deadlineExceededError`'s `Error`
returns the literal `"context deadline exceeded"` (translated, go1.27.3 `context/context.go:176`), its method set is
`Error`, `Temporary`, `Timeout` (no `Is`, `Unwrap`, `As`, `Format`), and its type is no pointer type, so a pointer
target's errors of its type are vacuously pointers (`TreeTyped`). -/
theorem errStrOk_deErr : ⊢ errStrOk (GF := GF) deErr := by
  have h := fun m => go.method_set_is (t := _root_.Perennial.context.deadlineExceededError.ty) m
  have hF := h go!"Format"; have hE := h go!"Error"
  simp only [go.methodSetLookup_cons, go.methodSetLookup_nil, gooseReduceIteDecide] at hF hE
  have hl := deadlineExceededError_leaf (GF := GF)
    (#(zero_val _root_.Perennial.context.deadlineExceededError))
  unfold errStrOk
  iright
  iexists ⟨_root_.Perennial.context.deadlineExceededError.ty,
    #(zero_val _root_.Perennial.context.deadlineExceededError)⟩
  isplitr
  · ipureintro; rfl
  isplitr
  · iintro !> %Φ HΦ
    wp_method_call
    unfold _root_.Perennial.context.deadlineExceededError.Error.impl
    wp_auto
    iapply HΦ
  isplitl
  rotate_left
  · ipureintro; exact ⟨hF, hE⟩
  unfold errTreeOk
  iintro !> %target %Ht
  iexists (· = GoInterface.ok ⟨_root_.Perennial.context.deadlineExceededError.ty,
      #(zero_val _root_.Perennial.context.deadlineExceededError)⟩), (fun _ => False)
  isplitr
  · ipureintro
    refine ⟨rfl, ?_⟩
    intro ii tii hS htgt hty
    cases hS
    obtain ⟨T, l, hT, -⟩ := Ht tii htgt
    exact absurd (hty.trans hT) (deadlineExceededError_ty_ne_ptr T)
  iapply _root_.Perennial.errors.errorIsTree_leaf _ _ _ hl.1 hl.2

end lemmas

end http
end EtcdGrove
end Perennial
