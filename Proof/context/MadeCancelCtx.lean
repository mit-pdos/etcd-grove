/-
**A `*cancelCtx` made by `context`** (k8s 7f-4, Addendum T-j, 2026-11-13; T-h5's option (A),
decided by etcd-grove-81): a persistent fact of a location, `context.madeCancelCtx c`, that
the weak context vocabulary `v3rpc.ctxDoneErr` (`SrvCtxWeak.lean`) states of the `*cancelCtx` a
context's `Value(&cancelCtxKey)` and `parentCancelCtx` find, in place of Perennial's `isCancelCtx`,
whose invariant (`cancelCtxInv`: a stored error is `Canceled`'s or `DeadlineExceeded`'s value) is false
of a `*timerCtx` made over etcd's require-leader wrapper once it is done (Addendum T-h1). A definition
since 2026-12-28 (until then an opaque, its law `context.madeCancelCtx_of_isCancelCtx` an axiom):
Perennial's `isCancelCtxOfA` with the errors stored a parameter `E`, which the predicate hides. Lean-first.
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

/-- Perennial's `childCancelSpec P k` with the errors `k`'s `cancel` takes a parameter `E` (Perennial's:
`isCtxErr`). -/
def context.childCancelSpecE (E : GoInterface → IProp GF) (P : IProp GF) (k : GoInterface) : IProp GF :=
  match k with
  | .ok ki => iprop(⌜ki.ty = go.GoType.PointerType _root_.Perennial.context.cancelCtx.ty ∨
      ki.ty = go.GoType.PointerType _root_.Perennial.context.timerCtx.ty ∨
      ki.ty = go.GoType.PointerType _root_.Perennial.context.afterFuncCtx.ty⌝ ∗
    □ (∀ (err cause : GoInterface) (Φ : val → IProp GF),
      ⌜_root_.Perennial.context.isTypedErr err⌝ -∗ E err -∗ □ P -∗ ▷ Φ #() -∗
      WP (App (App (App (Val #(methods ki.ty go!"cancel" ki.v)) (Val #false)) (Val #err))
        (Val #cause)) {{ Φ }}))
  | .nil => iprop(False)

/-- Perennial's `cancelCtxLockInv c γ P R` (what `c.mu` protects: `children`, `cause`, the other halves of
the ghost cells) with the children's `cancel` taking the errors `E`. -/
def context.cancelCtxLockInvE (E : GoInterface → IProp GF) (c : Loc)
    (γ : _root_.Perennial.context.ContextNames) (P R : IProp GF) : IProp GF :=
  iprop(∃ (children : GoMap) (cause : GoError) (od : Option GoChan) (closed : Bool),
    "children" ∷ structFieldRef _root_.Perennial.context.cancelCtx go!"children" c ↦ children ∗
    "cause" ∷ structFieldRef _root_.Perennial.context.cancelCtx go!"cause" c ↦ cause ∗
    "Hcl" ∷ (if closed then
        iprop(_root_.Perennial.context.ContextClosed γ ∗ ⌜children = map.nil⌝)
      else iprop(dghostVar γ.closedGn (.own (1 : Qp).half) false ∗
        (⌜children = map.nil⌝ ∨ ∃ M : GMap GoInterface Unit, ownMap children (DFrac.own 1) M ∗
          □ (∀ (k : GoInterface) (u : Unit), ⌜M !! k = some u⌝ -∗ context.childCancelSpecE E P k)))) ∗
    "Hod" ∷ (match od with
      | none => iprop(dghostVar γ.doneGn (.own (1 : Qp).half) (none : Option GoChan) ∗
          ⌜closed = false⌝)
      | some ch => iprop(dghostVar γ.doneGn .discard (some ch) ∗
          (if closed then iprop(True)
           else ∃ γch, ownBroadcastChan ch γch
             iprop(P ∗ _root_.Perennial.context.ContextClosed γ) .Pending))) ∗
    "HR" ∷ R)

/-- Perennial's `cancelCtxInv c γ P A` (the `atomic.Value` cells `done` and `err`) with the error `c`
stores one of `E` (Perennial's: `isCtxErr`). -/
def context.cancelCtxInvE (E : GoInterface → IProp GF) (c : Loc)
    (γ : _root_.Perennial.context.ContextNames) (P : IProp GF) (A : GoInterface → Prop) : IProp GF :=
  iprop(∃ (od : Option GoChan) (e : GoInterface),
    "Hdone" ∷ sync.atomic.ownValue (structFieldRef _root_.Perennial.context.cancelCtx go!"done" c)
      (DFrac.own 1) (_root_.Perennial.context.doneAny od) ∗
    "Hdg" ∷ (match od with
      | none => dghostVar γ.doneGn (.own (1 : Qp).half) (none : Option GoChan)
      | some ch => ∃ γch, _root_.Perennial.context.isContextDone
          (_root_.Perennial.context.cdesc γ P) ch γch ∗
          _root_.Perennial.context.doneFresh γ P ch) ∗
    "Herr" ∷ sync.atomic.ownValue (structFieldRef _root_.Perennial.context.cancelCtx go!"err" c)
      (DFrac.own 1) e ∗
    "Hcg" ∷ (if e = interface.nil then dghostVar γ.closedGn (.own (1 : Qp).half) false
      else iprop(⌜_root_.Perennial.context.isTypedErr e⌝ ∗ E e ∗ □ P ∗
        _root_.Perennial.context.ContextClosed γ ∗ ⌜A e⌝)))

/-- **The `*cancelCtx` at `c` was made by `context`, or is a zero `cancelCtx` from `reflect.New`**
(persistent; k8s 7f-4, Addendum T-j; widened 2026-11-26, `notes/axiom-review/madecancelctx-per-index.md`;
a definition since 2026-12-28): Perennial's `isCancelCtxOfA c γ P A` (`c.mu`'s lock invariant and the
invariant of the cells `done` and `err`) for some errors `E` that `c` stores and hands to its children's
`cancel`, where Perennial fixes `E := isCtxErr`. What holds it, in Go. Either:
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
* `v3rpc.wp_WithTimeout_weak` (TRUSTED axiom): a producer, not a consumer: its premise is
  `srvCtxWeak parent pd` (Perennial's `isCancelCtx`, not `madeCancelCtx`); its post gives
  `madeCancelCtx` (`v3rpc.ctxChildErr`) only of the `cancelCtx` embedded in the `*timerCtx` it
  allocates (`:641`) or of `withCancel`'s (`:278`): made by `context`.
* `EtcdServer.waitLeader.spec` (premise `v3rpc.ctxDoneErr ctx cd`; proved over the real code):
  its Go only selects on `ctx.Done()`; a verified program gets no points-to and no method spec of
  the found `*cancelCtx` from `madeCancelCtx` (only `context`'s own code opens its lock and invariant),
  so it cannot read its fields.
* The proofs that pass it on (`EtcdServer.LeaseRenew`, `EtcdServer.PromoteMember`, over the real
  code) and the laws that give it (`madeCancelCtx_of_isCancelCtx`, `madeCancelCtxAny_of_isCancelCtxAny`,
  `v3rpc.ctxDoneErr_of_srvCtxWeak`, `_of_isContext`, `_of_child`): verified, or producers; they read
  nothing of the found `*cancelCtx` for the same reason.
A new consumer is added to this list with its reason.

It says nothing of which errors `c` stores (`E` is hidden; unlike Perennial's `isCancelCtx`, whose
invariant has them be context errors): a `*timerCtx` made over a parent already done stores the parent's `Err()`,
which for etcd's require-leader wrapper is `rpctypes.ErrGRPCNoLeader` (Addendum T-h1,
`TestWithTimeoutWeak`).

What it excludes (Addendum T-h5): any other value of type `*cancelCtx`, which a program can build
with `reflect` (the type is unexported): a nil pointer (`parentCancelCtx` loads its `done` through it:
`TestRenewHTTPNilCancelCtxPanics`), or a non-nil copy of a real one (its own `mu` over the real one's
`children` map: a data race).

Given by: `context.madeCancelCtx_of_isCancelCtx` (every `isCancelCtxOfA` is one, of `context`'s
allocations or of a `reflect.New` zero value), and the local axiom `v3rpc.wp_WithTimeout_weak` (of
the new `*timerCtx`'s embedded `cancelCtx`, through `v3rpc.ctxChildErr`'s `"#HValue"` and
`"#HParentCC"`). No other spec may give it. -/
def context.madeCancelCtx (c : Loc) : IProp GF :=
  iprop(∃ (E : GoInterface → IProp GF) (γ : _root_.Perennial.context.ContextNames) (P R : IProp GF)
      (A : GoInterface → Prop),
    (∃ γm, sync.isMutex γm (structFieldRef _root_.Perennial.context.cancelCtx go!"mu" c)
      (context.cancelCtxLockInvE E c γ P R)) ∗
    inv _root_.Perennial.context.cancelCtxN (context.cancelCtxInvE E c γ P A) ∗
    _root_.Perennial.context.isClosedchanInit)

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

/-- **Every `*cancelCtx` Perennial's model describes is a `madeCancelCtx`** (k8s 7f-4, Addendum T-j; an
axiom until 2026-12-28): at `E := isCtxErr` the definition is Perennial's. That includes a `reflect.New`
zero `cancelCtx` (`reflect.New.spec` with `reflNew_pointsto` gives its points-tos), the second case of
`madeCancelCtx`'s docstring. -/
theorem context.madeCancelCtx_of_isCancelCtx (c : Loc) (γ : _root_.Perennial.context.ContextNames)
    (P : IProp GF) (A : GoInterface → Prop) :
    (_root_.Perennial.context.isCancelCtxOfA c γ P A : IProp GF) ⊢ context.madeCancelCtx c := by
  unfold _root_.Perennial.context.isCancelCtxOfA context.madeCancelCtx
  iintro ⟨%R, #Hmu, #Hinv, #Hcci⟩
  have hk : ∀ k : GoInterface, context.childCancelSpecE (GF := GF)
      _root_.Perennial.context.isCtxErr P k = _root_.Perennial.context.childCancelSpec P k := by
    intro k; cases k <;> rfl
  have hl : context.cancelCtxLockInvE (GF := GF) _root_.Perennial.context.isCtxErr c γ P R =
      _root_.Perennial.context.cancelCtxLockInv c γ P R := by
    unfold context.cancelCtxLockInvE _root_.Perennial.context.cancelCtxLockInv
      _root_.Perennial.context.childrenInv
    simp only [hk]
    rfl
  have hi : context.cancelCtxInvE (GF := GF) _root_.Perennial.context.isCtxErr c γ P A =
      _root_.Perennial.context.cancelCtxInv c γ P A := rfl
  iexists _root_.Perennial.context.isCtxErr, γ, P, R, A
  rw [hl, hi]
  iframe #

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
      iunfold _root_.Perennial.context.isCancelCtx at Hc
      icases Hc with ⟨%γ, %P, #Hc⟩
      ihave ⟨%A, #HA⟩ := _root_.Perennial.context.isCancelCtxOf_A c γ P $$ Hc
      iapply context.madeCancelCtx_of_isCancelCtx c γ P A
      iexact HA
    · iintro -; itrivial
  · iintro -; itrivial

end laws

end EtcdGrove
end Perennial
