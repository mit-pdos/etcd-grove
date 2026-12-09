/-
Tactics for taking a time receipt (`⧗ 1`, Perennial's `GooseLang/Receipts.lean`) from a Go step
(D19b, 2026-10-18). Lean-first (no Rocq counterpart).

`wp_auto` takes every pure step, the resolution of a function or method (`FuncResolve`,
`MethodResolve`) included, and drops its receipt. `wp_take_receipt as Hr` instead steps (pure
steps, loads, stores and allocations of local variables named as `wp_auto` names them, one at a
time) up to the next resolution in evaluation position and takes
that step with `wp_go_step_receipt'`, naming the receipt `Hr`; the WP is then of the resolved
call, which `wp_apply` takes as usual. It fails if a call comes first.
-/
module

public import Perennial.Golang.Theory.Auto
public import Perennial.Golang.Theory.PostLifting
public import Perennial.Golang.Theory.Mem
public import Perennial.Golang.Theory.Predeclared

@[expose] public section

namespace Perennial

set_option hygiene false in
/-- Step (pure steps, loads, stores, allocations) until a `FuncResolve` or `MethodResolve` is in evaluation
position. -/
macro "wp_to_resolve" : tactic => `(tactic|
  repeat (
    fail_if_success wp_bind (App (Val (GoInstruction (FuncResolve _ _))) (Val _))
    fail_if_success wp_bind (App (Val (GoInstruction (MethodResolve _ _))) (Val _))
    first | wp_pure | wp_load | wp_store | wp_alloc_auto))

set_option hygiene false in
/-- Step to the next function or method resolution and take it, with its time receipt `H`. -/
macro "wp_take_receipt" " as " H:ident : tactic => `(tactic| (
  wp_to_resolve
  first
    | wp_bind (App (Val (GoInstruction (FuncResolve _ _))) (Val _))
    | wp_bind (App (Val (GoInstruction (MethodResolve _ _))) (Val _))
  iapply wp_go_step_receipt'
  case hv => exact isPanic_intoVal _
  inext
  iintro $H:ident -
  iapply wp_value'))

section preceipt
open Iris Iris.BI Iris.ProgramLogic
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable [GoSemanticsFunctions] [go.PreSemantics]

/-- `wp_go_step_preceipt` with an empty evaluation context (use after `wp_bind`). -/
theorem wp_go_step_preceipt' (i : GoInstruction) (v : val) (e : Expr)
    [go.IsGoStepPureDet i v e] {s : Stuckness} {E : CoPset} (Φ : val → IProp GF) (m : Nat)
    (hv : v.isPanic = false) :
    ⧖ m ∗ ▷ (⧗ 1 -∗ ⧖ (m + 1) -∗ £ 1 -∗ WP e @ s; E {{ Φ }})
    ⊢ WP (App (Val (GoInstruction i)) (Val v)) @ s; E {{ Φ }} :=
  wp_go_step_preceipt i v e Φ [] m hv

end preceipt

set_option hygiene false in
/-- Step to the next function or method resolution and take it, raising the persistent time
receipt `H : ⧖ m` (in the intuitionistic context) to `⧖ (m + 1)`, still named `H` (D19b stage 5,
2026-10-18). -/
macro "wp_raise_receipt" H:ident : tactic => `(tactic| (
  wp_to_resolve
  first
    | wp_bind (App (Val (GoInstruction (FuncResolve _ _))) (Val _))
    | wp_bind (App (Val (GoInstruction (MethodResolve _ _))) (Val _))
  iapply wp_go_step_preceipt'
  case hv => exact isPanic_intoVal _
  isplitr
  · iexact $H:ident
  iclear $H:ident
  inext
  iintro - #$H:ident -
  iapply wp_value'))

/-! ## Raising `⧖` at any Go instruction (#90 r24)

`wp_raise_receipt` raises the persistent receipt at a function or method resolution only. The
lemmas below raise it at the other Go instructions a proof steps through: a pure instruction
(`StructFieldRef`, `GoZeroVal`, `CompositeLiteral`, `Convert`, ...: `wp_go_step_preceipt'`), and the
typed loads, stores and allocations of the types whose points-to is the heap's (`Loc`, `Bool`,
`GoMap`, ...: `hdef`) or a plain scalar's bytes (`w64`). The latter take their instruction's first
step, the internal one (`⤳[internal]`, passed explicitly as `isGoStep_det_internal`), with
`wp_go_step_preceipt'` and finish as Perennial's `IntoValTyped` instances do. -/

section tick
open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [go.PreSemantics]
variable {s : Stuckness} {E : CoPset}

attribute [local instance] go.tagged_internal_inst

/-- A load of a heap-typed value with the receipt raised. -/
theorem wp_load_heap_tick {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]
    (hdef : ∀ (l : Loc) (v : V) dq, typedPointstoDef (GF := GF) l v dq = heapPointsto l dq #v)
    (t : go.GoType) (l : Loc) (dq : DFrac) (v : V) (m : Nat) (Φ : val → IProp GF)
    [h : go.IsGoStepPureDetTagged internal (GoInstruction.GoLoad t) #l (App (Val Read) (Val #l))] :
    ⧖ m ∗ l ↦{dq} v ∗ ▷ (⧖ (m + 1) -∗ l ↦{dq} v -∗ Φ #v)
    ⊢ WP (App (Val (GoInstruction (GoLoad t))) (Val #l)) @ s; E {{ Φ }} := by
  rw [typedPointsto_unseal]
  simp only [typedPointstoWrap, hdef]
  iintro ⟨#Hm, ⟨Hl, %Hnn⟩, HΦ⟩
  haveI := h.isGoStep_det_internal
  iapply (wp_go_step_preceipt' (GoLoad t) #l _ Φ m (isPanic_intoVal _))
  isplitr
  · iexact Hm
  inext
  iintro - #Hm' -
  wp_apply_core _internal_wp_untyped_read l dq #v (isPanic_intoVal _) $$ Hl
  iintro Hl
  iapply HΦ $$ Hm'
  iframe Hl
  ipureintro; exact Hnn

/-- A store of a heap-typed value with the receipt raised. -/
theorem wp_store_heap_tick {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]
    (hdef : ∀ (l : Loc) (v : V) dq, typedPointstoDef (GF := GF) l v dq = heapPointsto l dq #v)
    (t : go.GoType) (l : Loc) (v w : V) (m : Nat) (Φ : val → IProp GF)
    [h : go.IsGoStepPureDetTagged internal (GoInstruction.GoStore t) (PairV #l #w)
      (App (App (Val Store) (Val #l)) (Val #w))] :
    ⧖ m ∗ l ↦ v ∗ ▷ (⧖ (m + 1) -∗ l ↦ w -∗ Φ #())
    ⊢ WP (App (Val (GoInstruction (GoStore t))) (Val (PairV #l #w))) @ s; E {{ Φ }} := by
  rw [typedPointsto_unseal]
  simp only [typedPointstoWrap, hdef]
  iintro ⟨#Hm, ⟨Hl, %Hnn⟩, HΦ⟩
  haveI := h.isGoStep_det_internal
  iapply (wp_go_step_preceipt' (GoStore t) (PairV #l #w) _ Φ m rfl)
  isplitr
  · iexact Hm
  inext
  iintro - #Hm' -
  wp_apply_core _internal_wp_untyped_store l #v #w (isPanic_intoVal _) $$ Hl
  iintro Hl
  iapply HΦ $$ Hm'
  iframe Hl
  ipureintro; exact Hnn

/-- An allocation of a heap-typed value with the receipt raised. -/
theorem wp_alloc_heap_tick {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]
    (hdef : ∀ (l : Loc) (v : V) dq, typedPointstoDef (GF := GF) l v dq = heapPointsto l dq #v)
    (t : go.GoType) (v : V) (m : Nat) (Φ : val → IProp GF)
    [h : go.IsGoStepPureDetTagged internal (GoInstruction.GoAlloc t) #v (Alloc (Val #v))] :
    ⧖ m ∗ ▷ (⧖ (m + 1) -∗ ∀ l : Loc, l ↦ v -∗ Φ #l)
    ⊢ WP (App (Val (GoInstruction (GoAlloc t))) (Val #v)) @ s; E {{ Φ }} := by
  rw [typedPointsto_unseal]
  simp only [typedPointstoWrap, hdef]
  iintro ⟨#Hm, HΦ⟩
  haveI := h.isGoStep_det_internal
  iapply (wp_go_step_preceipt' (GoAlloc t) #v _ Φ m (isPanic_intoVal _))
  isplitr
  · iexact Hm
  inext
  iintro - #Hm' -
  wp_apply_core wp_alloc_untyped _ (isPanic_intoVal _)
  iintro %l Hl
  icases heapPointsto_non_null_dup l _ _ $$ Hl with ⟨Hl, %Hnn⟩
  iapply HΦ $$ Hm'
  iframe Hl
  ipureintro; exact Hnn

/-- A load of a plain scalar's bytes with the receipt raised (`wp_load_plain_scalar`). -/
theorem wp_load_plain_scalar_tick (w : Nat) {t t_under : go.GoType} [go.IsUnderlying t t_under]
    [go.IsPlainScalar t_under w] (l : Loc) (dq : DFrac) (bs : List w8) (v : val)
    (hlen : bs.length = w) (hv : bytesVal w bs = some v) (m : Nat) (Φ : val → IProp GF) :
    ⧖ m ∗ bytesPointsto (GF := GF) l dq bs ∗ ▷ (⧖ (m + 1) -∗ bytesPointsto l dq bs -∗ Φ v)
    ⊢ WP (App (Val (GoInstruction (GoLoad t))) (Val #l)) @ s; E {{ Φ }} := by
  subst hlen
  haveI := go.bytes_to bs.length bs v hv
  iintro ⟨#Hm, Hbs, HΦ⟩
  iapply (wp_go_step_preceipt' (GoLoad t) #l _ Φ m (isPanic_intoVal _))
  isplitr
  · iexact Hm
  inext
  iintro - #Hm' -
  wp_pures
  wp_apply_core wp_readBytes l dq bs $$ Hbs
  iintro Hbs
  wp_pures
  iapply HΦ $$ Hm' Hbs

/-- A load of a `w64` (`int`, `int64`, `uint64`, their named types) with the receipt raised. -/
theorem wp_load_w64_tick {t t_under : go.GoType} [go.IsUnderlying t t_under]
    [go.IsPlainScalar t_under 8] (l : Loc) (dq : DFrac) (v : w64) (m : Nat) (Φ : val → IProp GF) :
    ⧖ m ∗ l ↦{dq} v ∗ ▷ (⧖ (m + 1) -∗ l ↦{dq} v -∗ Φ #v)
    ⊢ WP (App (Val (GoInstruction (GoLoad t))) (Val #l)) @ s; E {{ Φ }} := by
  rw [typedPointsto_unseal]
  simp only [typedPointstoWrap, typedPointstoDef_w64]
  iintro ⟨#Hm, ⟨Hbs, %Hnn⟩, HΦ⟩
  iapply (wp_load_plain_scalar_tick 8 (t := t) l dq (natBytes _ v.toNat) #v (natBytes_length _ _)
    (bytesVal_valBytes (by rw [go.intoVal_unfold]; rfl)) m Φ)
  iframe Hm Hbs
  inext
  iintro #Hm' Hbs
  iapply HΦ $$ Hm'
  iframe Hbs
  ipureintro; exact Hnn

/-- An allocation of a `w64` (`int`, `int64`, `uint64`, their named types) with the receipt
raised (`wp_alloc_plain_scalar`). -/
theorem wp_alloc_w64_tick {t t_under : go.GoType} [go.IsUnderlying t t_under]
    [go.IsPlainScalar t_under 8] (v : w64) (m : Nat) (Φ : val → IProp GF) :
    ⧖ m ∗ ▷ (⧖ (m + 1) -∗ ∀ l : Loc, l ↦ v -∗ Φ #l)
    ⊢ WP (App (Val (GoInstruction (GoAlloc t))) (Val #v)) @ s; E {{ Φ }} := by
  rw [typedPointsto_unseal]
  simp only [typedPointstoWrap, typedPointstoDef_w64]
  have hv : valBytes 8 #v = some (natBytes 8 v.toNat) := by rw [go.intoVal_unfold]; rfl
  have := valBytes_not_panic hv
  iintro ⟨#Hm, HΦ⟩
  iapply (wp_go_step_preceipt' (GoAlloc t) #v _ Φ m (isPanic_intoVal _))
  isplitr
  · iexact Hm
  inext
  iintro - #Hm' -
  wp_pures
  wp_apply_core wp_alloc_bytes 8 #v (natBytes 8 v.toNat) hv
  iintro %l Hbs
  icases bytesPointsto_non_null l _ (natBytes 8 v.toNat) (by simp [natBytes]) $$ Hbs with ⟨Hbs, %Hnn⟩
  iapply HΦ $$ Hm'
  iframe Hbs
  ipureintro; exact Hnn

end tick

set_option hygiene false in
/-- Step (pure steps) until a Go instruction applied to a value is in evaluation position. -/
macro "wp_to_instr" : tactic => `(tactic| (
  (try wp_expr_simp)
  repeat (
    fail_if_success wp_bind (App (Val (GoInstruction _)) (Val _))
    wp_pure)))

set_option hygiene false in
/-- Take the next Go instruction, a pure one (a resolution, `StructFieldRef`, `GoZeroVal`,
`CompositeLiteral`, `Convert`, ...), raising the persistent receipt `H : ⧖ m` (intuitionistic) to
`⧖ (m + 1)`, still named `H`. -/
macro "wp_tick" H:ident : tactic => `(tactic| (
  wp_to_instr
  wp_bind (App (Val (GoInstruction _)) (Val _))
  iapply wp_go_step_preceipt'
  case hv => first | exact isPanic_intoVal _ | rfl
  isplitr
  · iexact $H:ident
  iclear $H:ident
  inext
  iintro - #$H:ident -
  try (iapply wp_value')))

set_option hygiene false in
/-- Take the next Go instruction, a typed load from the points-to `Hl` (of a `Loc`, a `Bool`, a
`GoFunc` or a `w64`), raising `H`; `Hl` is given back. -/
macro "wp_tick_load" H:ident Hl:ident : tactic => `(tactic| (
  wp_to_instr
  wp_bind (App (Val (GoInstruction (GoLoad _))) (Val _))
  first
    | (iapply (wp_load_heap_tick (V := Loc) (fun _ _ _ => rfl))
       isplitr
       · iexact $H:ident
       isplitl [$Hl:ident]
       · iexact $Hl:ident)
    | (iapply (wp_load_heap_tick (V := Bool) (fun _ _ _ => rfl))
       isplitr
       · iexact $H:ident
       isplitl [$Hl:ident]
       · iexact $Hl:ident)
    | (iapply (wp_load_heap_tick (V := GoFunc) (fun _ _ _ => rfl))
       isplitr
       · iexact $H:ident
       isplitl [$Hl:ident]
       · iexact $Hl:ident)
    | (iapply wp_load_w64_tick
       isplitr
       · iexact $H:ident
       isplitl [$Hl:ident]
       · iexact $Hl:ident)
  iclear $H:ident
  inext
  iintro #$H:ident $Hl:ident))

set_option hygiene false in
/-- `wp_tick_load` from a persistent points-to `Hl` (intuitionistic, `↦□`), kept. -/
macro "wp_tick_loadp" H:ident Hl:ident : tactic => `(tactic| (
  wp_to_instr
  wp_bind (App (Val (GoInstruction (GoLoad _))) (Val _))
  first
    | (iapply (wp_load_heap_tick (V := Loc) (fun _ _ _ => rfl))
       isplitr
       · iexact $H:ident
       isplitr
       · iexact $Hl:ident)
    | (iapply wp_load_w64_tick
       isplitr
       · iexact $H:ident
       isplitr
       · iexact $Hl:ident)
  iclear $H:ident
  inext
  iintro #$H:ident -))

set_option hygiene false in
/-- Take the next Go instruction, a typed store to the points-to `Hl` (of a `Loc`, a `Bool` or a `GoFunc`),
raising `H`; `Hl` is given back at the new value. -/
macro "wp_tick_store" H:ident Hl:ident : tactic => `(tactic| (
  wp_to_instr
  wp_bind (App (Val (GoInstruction (GoStore _))) (Val _))
  first
    | (iapply (wp_store_heap_tick (V := Loc) (fun _ _ _ => rfl))
       isplitr
       · iexact $H:ident
       isplitl [$Hl:ident]
       · iexact $Hl:ident)
    | (iapply (wp_store_heap_tick (V := Bool) (fun _ _ _ => rfl))
       isplitr
       · iexact $H:ident
       isplitl [$Hl:ident]
       · iexact $Hl:ident)
    | (iapply (wp_store_heap_tick (V := GoFunc) (fun _ _ _ => rfl))
       isplitr
       · iexact $H:ident
       isplitl [$Hl:ident]
       · iexact $Hl:ident)
  iclear $H:ident
  inext
  iintro #$H:ident $Hl:ident))

set_option hygiene false in
/-- Take the next Go instruction, an allocation of a `Loc`, a `Bool` or a `w64`, raising `H`; the new
location is `x` and its points-to `Hl`. -/
macro "wp_tick_alloc" H:ident x:ident Hl:ident : tactic => `(tactic| (
  wp_to_instr
  wp_bind (App (Val (GoInstruction (GoAlloc _))) (Val _))
  first
    | iapply (wp_alloc_heap_tick (V := Loc) (fun _ _ _ => rfl))
    | iapply (wp_alloc_heap_tick (V := Bool) (fun _ _ _ => rfl))
    | iapply wp_alloc_w64_tick
  isplitr
  · iexact $H:ident
  iclear $H:ident
  inext
  iintro #$H:ident %$x:ident $Hl:ident))

end Perennial
