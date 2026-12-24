/-
**The initializers of a package's `KeyValue` variables, in one step** (real start-up's initializers,
2026-12-24): goose's translation of `var ( X1 = K1.String("v1"); X2 = K2.String("v2"); ... )` as a
function of the list of the variables (`kvAllocs`, `kvInits`), and their WPs by induction on the list.
`semconv/v1.40.0` has 592 of them: stepped through one by one, the proof is quadratic in their number
(each step's context holds every variable's cell). The list is read off
the translation by unification (`kvAllocs_cons`, `kvInits_cons`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_opentelemetry_io.otel.attribute.Key__String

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
variable [package_sem : go_opentelemetry_io.otel.«attribute».Assumptions]

/-- The allocation of the variables `xs`, then `rest`: goose's translation. -/
def kvAllocs : List GoString → Expr → Expr
  | [], rest => rest
  | x :: xs, rest =>
    (App (App (Val exceptionSeq) (Lam BAnon (kvAllocs xs rest))) (App (Val doExecute)
      (App (Val (go.GlobalAlloc x go_opentelemetry_io.otel.«attribute».KeyValue.ty)) (Val #()))))

/-- The initializers `X = K.String(v)` of the variables `(X, K, v)`, then `rest`: goose's translation. -/
def kvInits : List (GoString × GoString × GoString) → Expr → Expr
  | [], rest => rest
  | (x, k, v) :: xs, rest =>
    (Let "$r0" (Let "$a0" (Val #v)
      (App (App (Val (GoInstruction (MethodResolve go_opentelemetry_io.otel.«attribute».Key.ty go!"String")))
        (Val #k)) (Var "$a0")))
      (App (App (Val exceptionSeq) (Lam BAnon (kvInits xs rest))) (App (Val doExecute)
        (App (Val (GoInstruction (GoStore go_opentelemetry_io.otel.«attribute».KeyValue.ty)))
          (Pair (App (Val (GoInstruction (GlobalVarAddr x))) (Val #())) (Var "$r0"))))))

/-- The cells of the variables `xs`, their values unspecified. -/
def kvCells (xs : List GoString) : IProp GF :=
  iprop([∗list] x ∈ xs, ∃ kv : go_opentelemetry_io.otel.«attribute».KeyValue, globalAddr x ↦ kv)

/-! The translation read as `kvAllocs`/`kvInits`, one variable at a time (`repeat apply …_cons; exact …_nil _`):
by `rfl` at once, the unifier takes minutes on 592 variables. -/

theorem kvAllocs_nil (e : Expr) : e = kvAllocs [] e := rfl

theorem kvInits_nil (e : Expr) : e = kvInits [] e := rfl

theorem kvAllocs_cons {x : GoString} {xs : List GoString} {e rest : Expr} (h : e = kvAllocs xs rest) :
    (App (App (Val exceptionSeq) (Lam BAnon e)) (App (Val doExecute)
      (App (Val (go.GlobalAlloc x go_opentelemetry_io.otel.«attribute».KeyValue.ty)) (Val #())))) =
      kvAllocs (x :: xs) rest := by
  rw [h]; rfl

theorem kvInits_cons {x k v : GoString} {xs : List (GoString × GoString × GoString)} {e rest : Expr}
    (h : e = kvInits xs rest) :
    (Let "$r0" (Let "$a0" (Val #v)
      (App (App (Val (GoInstruction (MethodResolve go_opentelemetry_io.otel.«attribute».Key.ty go!"String")))
        (Val #k)) (Var "$a0")))
      (App (App (Val exceptionSeq) (Lam BAnon e)) (App (Val doExecute)
        (App (Val (GoInstruction (GoStore go_opentelemetry_io.otel.«attribute».KeyValue.ty)))
          (Pair (App (Val (GoInstruction (GlobalVarAddr x))) (Val #())) (Var "$r0")))))) =
      kvInits ((x, k, v) :: xs) rest := by
  rw [h]; rfl

/-- The cells in the other order: goose allocates the variables last first. -/
theorem kvCells_reverse (xs ys : List GoString) :
    kvCells (GF := GF) (hG := hG) xs ⊢ ⌜xs = ys.reverse⌝ -∗ kvCells ys := by
  iintro H %h
  subst h
  unfold kvCells
  iapply (BigSepL.bigSepL_perm (List.reverse_perm ys)).1
  iexact H

/-- The allocations `kvAllocs xs rest` give the cells. In the `exceptionDo` of the package's initializer. -/
theorem wp_kvAllocs (xs : List GoString) (rest e : Expr) (he : e = kvAllocs xs rest) (Φ : val → IProp GF) :
    (kvCells xs -∗ WP (App (Val exceptionDo) rest) {{ Φ }}) ⊢ WP (App (Val exceptionDo) e) {{ Φ }} := by
  subst he
  induction xs with
  | nil =>
    simp only [kvAllocs, kvCells]
    iintro H
    iapply H
    iapply BigSepL.bigSepL_nil.2
    itrivial
  | cons x xs ih =>
    simp only [kvAllocs]
    iintro H
    wp_apply wp_GlobalAlloc (V := go_opentelemetry_io.otel.«attribute».KeyValue) x _ as Hx
    iapply ih
    iintro Hxs
    iapply H
    simp only [kvCells]
    iapply BigSepL.bigSepL_cons.2
    iframe Hxs
    iexists _
    iexact Hx

theorem subst_kvInits (xs : List (GoString × GoString × GoString)) (rest : Expr) (w : val)
    (hr : subst "$r0" w rest = rest) : subst "$r0" w (kvInits xs rest) = kvInits xs rest := by
  cases xs with
  | nil => exact hr
  | cons x xs => simp [kvInits, subst]

/-- The initializers `kvInits xs rest` run, on the cells. In the `exceptionDo` of the package's
initializer. -/
theorem wp_kvInits (hS : «attribute».Key.String.spec (GF := GF) (hG := hG))
    (xs : List (GoString × GoString × GoString)) (rest e : Expr) (he : e = kvInits xs rest)
    (hr : ∀ w, subst "$r0" w rest = rest) (Φ : val → IProp GF) :
    kvCells (xs.map (·.1)) ∗ WP (App (Val exceptionDo) rest) {{ Φ }} ⊢ WP (App (Val exceptionDo) e) {{ Φ }} := by
  subst he
  induction xs with
  | nil =>
    simp only [kvInits]
    iintro ⟨-, H⟩
    iexact H
  | cons x xs ih =>
    obtain ⟨x, k, v⟩ := x
    simp only [kvInits, List.map_cons, kvCells]
    iintro ⟨Hc, H⟩
    icases BigSepL.bigSepL_cons.1 $$ Hc with ⟨⟨%kv0, Hx⟩, Hxs⟩
    wp_pures
    wp_apply hS as %kv -
    rw [subst_kvInits xs rest _ (hr _)]
    iapply ih
    unfold kvCells
    iframe

end proof

end EtcdGrove
end Perennial
