/-
**A `*cancelCtx` made by `context`** (k8s 7f-4, Addendum T-j, 2026-11-13; T-h5's option (A),
decided by etcd-grove-81): a persistent fact of a location, `context.madeCancelCtx c`, that
the weak context vocabulary `v3rpc.ctxDoneErr` (`SrvCtxWeak.lean`) states of the `*cancelCtx` a
context's `Value(&cancelCtxKey)` and `parentCancelCtx` find, in place of Perennial's `isCancelCtx`,
whose invariant (`cancelCtxInv`: a stored error is `Canceled`'s or `DeadlineExceeded`'s value) is false
of a `*timerCtx` made over etcd's require-leader wrapper once it is done (Addendum T-h1). A definition
since 2026-12-28 (until then an opaque, its law `context.madeCancelCtx_of_isCancelCtx` an axiom):
Perennial's `isCancelCtxOfX`, with the errors `c` stores hidden. Lean-first.
-/
module

public import Perennial.Proof.context

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The `*cancelCtx` at `c` was made by `context`, or is a zero `cancelCtx` from `reflect.New`**
(persistent; k8s 7f-4, Addendum T-j; widened 2026-11-26, `notes/axiom-review/madecancelctx-per-index.md`;
a definition since 2026-12-28): Perennial's `isCancelCtxOfX c γ P X` (`c.mu`'s lock invariant and the
invariant of the cells `done` and `err`) for some errors `X` that `c` stores and hands to its children's
`cancel` (Perennial's `isCancelCtx`: context errors). What holds it, in Go. Either:
* `c` was allocated by one of `context`'s allocations of a `cancelCtx` (go1.27.3
  `src/context/context.go`): `withCancel`'s `&cancelCtx{}` (`:278`; `WithCancel` `:241`,
  `WithCancelCause` `:269`, and `WithDeadlineCause`'s `WithCancel(parent)` when the parent's deadline is
  earlier, `:637`), the `cancelCtx` embedded in `WithDeadlineCause`'s `&timerCtx{…}` (`:641`;
  `WithDeadline`, `WithTimeout(Cause)`), or the one embedded in `AfterFunc`'s `&afterFuncCtx{…}`
  (`:327`); and its fields (`mu`, `done`, `children`, `err`, `cause`, `Context`) are read and written
  only by `context`'s code, under its own `mu` where `context` takes it; or
* `c` is a fresh zero `cancelCtx` a program made with `reflect.New` of `cancelCtx`'s type (reached
  through `reflect.New.spec` and `reflNew_pointsto`), whose state is `context`'s protocol at the start:
  no `done` channel, no `err`, no `children`, no `cause`; it differs from one `context` made only in
  its embedded `Context` field, which is `nil`.

So, in Go, `context`'s functions may use it as a parent: `parentCancelCtx` (`:383-397`) compares its
`done`, `propagateCancel` (`:476-528`) registers a child in its `children` or cancels the child with
its `err` and `cause`, under its `mu`, `removeChild` (`:400-414`) deletes a child under its `mu`, and
`Cause` (`:289-307`) reads its `cause` under its `mu`, without a panic or a data race. None of them
reads the found `*cancelCtx`'s `Context` field (`propagateCancel` writes the *child's*, `:477, 514`);
only its own `cancel` (`removeChild(c.Context, c)`, `:578`), `Value` (`:446`), `String` (`:544`) and
the promoted `Deadline` do, and those panic on the `reflect.New` zero value (nil interface).

**The obligation of every consumer.** A spec or axiom that takes `madeCancelCtx` (directly, through
`madeCancelCtxAny`, or through `v3rpc.ctxDoneErr`/`v3rpc.ctxChildErr`'s `"#HValue"`/`"#HParentCC"`)
must never read, nor let Go read, the found `*cancelCtx`'s embedded `Context` field: it may reach
the found `*cancelCtx` only through `parentCancelCtx`, `propagateCancel`, `removeChild` and `Cause`.
The consumers (2026-11-26, `grep -rn 'madeCancelCtx\|ctxDoneErr\|ctxChildErr' --include=*.lean`; none
in Perennial):
* `leasehttp.RenewHTTP.wp_proof` (TRUSTED axiom; premise `v3rpc.ctxDoneErr ctx cd` of
  `leasehttp.RenewHTTP.spec`): its Go reaches the found `*cancelCtx` only inside `context`, through
  net/http's `WithCancelCause(req.Context())` (go1.27.3 `net/http/transport.go:675`) and
  `WithDeadline` (`client.go:373, 380`, a client timeout; `withCancel`/`WithDeadlineCause` →
  `propagateCancel`, `:476-528`: `parentCancelCtx` and `Cause` of the request context, then the found
  one's `mu`, `err`, `cause`, `children`), their cancel functions (the child's `cancel` →
  `removeChild(child.Context, …)`, `:578, 400-414`: the found one's `mu`, `children`) and `Cause`
  (`:289-307`: `mu`, `cause`; `transport.go:698, 1640, 1651`). Its other context calls (`Done`, `Err`,
  `Value` at other keys, `WithoutCancel`, `transport.go:1596`) are on the request context or on
  children `context` made over it, whose `value` walk (`:776-800`) goes from a child's `Context` to
  the request context and down its own chain; a `reflect.New` zero `*cancelCtx` is never on that
  chain (each context of it needs the `"#HDeadline"` WP of `ctxDoneErr`/`isContext`, which the zero
  value's promoted `Deadline`, a call through its nil `Context`, does not have).
* `EtcdServer.waitLeader.spec` (premise `v3rpc.ctxDoneErr ctx cd`; proved over the real code):
  its Go only selects on `ctx.Done()`; a verified program gets no points-to and no method spec of
  the found `*cancelCtx` from `madeCancelCtx` (only `context`'s own code opens its lock and invariant),
  so it cannot read its fields.
* The proofs that pass it on (`EtcdServer.LeaseRenew`, `EtcdServer.PromoteMember`, over the real
  code) and the laws that give it (`madeCancelCtx_of_isCancelCtx`, `madeCancelCtxAny_of_isCancelCtxAny`,
  `v3rpc.ctxDoneErr_of_srvCtxWeak`, `_of_isContext`, `_of_child`): verified, or producers; they read
  nothing of the found `*cancelCtx` for the same reason.
A new consumer is added to this list with its reason.

It says nothing of which errors `c` stores (`X` is hidden; unlike Perennial's `isCancelCtx`, whose
invariant has them be context errors): a `*timerCtx` made over a parent already done stores the parent's `Err()`,
which for etcd's require-leader wrapper is `rpctypes.ErrGRPCNoLeader` (Addendum T-h1,
`TestWithTimeoutWeak`).

What it excludes (Addendum T-h5): any other value of type `*cancelCtx`, which a program can build
with `reflect` (the type is unexported): a nil pointer (`parentCancelCtx` loads its `done` through it:
`TestRenewHTTPNilCancelCtxPanics`), or a non-nil copy of a real one (its own `mu` over the real one's
`children` map: a data race).

Given by: `context.madeCancelCtx_of_X` (every `isCancelCtxOfX` is one, of `context`'s allocations or of a
`reflect.New` zero value). -/
def context.madeCancelCtx (c : Loc) : IProp GF :=
  iprop(∃ (X : _root_.Perennial.context.CtxErrs GF) (γ : _root_.Perennial.context.ContextNames)
    (P : IProp GF), _root_.Perennial.context.isCancelCtxOfX c γ P X)

instance context.madeCancelCtx_persistent (c : Loc) :
    Persistent (context.madeCancelCtx (GF := GF) c) := by
  unfold context.madeCancelCtx; infer_instance

/-- **The result of `Value(&cancelCtxKey)`**, as `context.isCancelCtxAny` with `madeCancelCtx` in
place of `isCancelCtx` (persistent): if it is a `*cancelCtx`, `context` made it; `nil`, or a value of
another dynamic type, otherwise. -/
def context.madeCancelCtxAny (v : GoInterface) : IProp GF :=
  match v with
  | interface.ok ii =>
    if ii.ty = go.GoType.PointerType _root_.Perennial.context.cancelCtx.ty then
      iprop(∃ c : Loc, ⌜ii.v = #c⌝ ∗ context.madeCancelCtx c)
    else iprop(True)
  | interface.nil => iprop(True)

instance context.madeCancelCtxAny_persistent (v : GoInterface) :
    Persistent (context.madeCancelCtxAny (GF := GF) v) := by
  unfold context.madeCancelCtxAny
  split
  · split <;> infer_instance
  · infer_instance

end defs

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.context.Assumptions]

/-- **Every `*cancelCtx` Perennial's model describes is a `madeCancelCtx`**, whatever errors it stores
(k8s 7f-4, Addendum T-j; at context errors an axiom until 2026-12-28). That includes a `reflect.New` zero
`cancelCtx` (`reflect.New.spec` with `reflNew_pointsto` gives its points-tos), the second case of
`madeCancelCtx`'s docstring. -/
theorem context.madeCancelCtx_of_X (c : Loc) (γ : _root_.Perennial.context.ContextNames)
    (P : IProp GF) (X : _root_.Perennial.context.CtxErrs GF) :
    (_root_.Perennial.context.isCancelCtxOfX c γ P X : IProp GF) ⊢ context.madeCancelCtx c := by
  unfold context.madeCancelCtx
  iintro #H
  iexists X, γ, P
  iexact H

/-- `madeCancelCtx_of_X` for a `*cancelCtx` with context errors. -/
theorem context.madeCancelCtx_of_isCancelCtx (c : Loc) :
    (_root_.Perennial.context.isCancelCtx c : IProp GF) ⊢ context.madeCancelCtx c := by
  unfold _root_.Perennial.context.isCancelCtx _root_.Perennial.context.isCancelCtxOf
  iintro ⟨%γ, %P, %X, #H, -⟩
  iapply context.madeCancelCtx_of_X $$ H

/-- `isCancelCtxAny ⊢ madeCancelCtxAny`, by `madeCancelCtx_of_isCancelCtx`. -/
theorem context.madeCancelCtxAny_of_isCancelCtxAny (v : GoInterface) :
    (_root_.Perennial.context.isCancelCtxAny v : IProp GF) ⊢ context.madeCancelCtxAny v := by
  unfold _root_.Perennial.context.isCancelCtxAny context.madeCancelCtxAny
  rcases v with ii | _
  · simp only
    split
    · iintro ⟨%c, %Hv, #Hc⟩
      iexists c
      isplitr
      · ipureintro; exact Hv
      iapply context.madeCancelCtx_of_isCancelCtx $$ Hc
    · iintro -; itrivial
  · iintro -; itrivial

end laws

end EtcdGrove
end Perennial
