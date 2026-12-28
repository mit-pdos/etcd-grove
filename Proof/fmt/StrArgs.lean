/-
**The arguments of `fmt.ErrorfStrs.spec`** (2026-12-23, #91): `fmt.strArgsAt B ds args`, each argument suits the directive of the format
that prints it. Pure: what a caller lends of a slice argument is `B` and Perennial's `fmt.bytesOwn` (`Perennial/Proof/fmt/Args.lean`).
Also `fmt.lendStrs1`, the `B` that lends one `[]string`. Definitions and facts of them; the spec's proof is `ErrorfStrs.lean`. Lean-first.
-/
module

public import Perennial.Proof.fmt.Args
public import Code.io.fs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section pure
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions]

/-- **The argument `a` suits the directive `d`**: it is `nil`; a basic value (`fmt.ArgWf`), under any verb; a `[]string` or `[]byte` whose
contents the caller lends (`B a`), under any verb; or an `io/fs.FileMode` under a verb that calls its `String()` (`%v %s %x %X %q`, and
`%w` is not one of them), without `#`. -/
def fmt.strArgAt (B : GoInterface → Option _root_.Perennial.fmt.Lent) (d : _root_.Perennial.fmt.Directive)
    (a : GoInterface) : Prop :=
  match a with
  | .nil => True
  | .ok ii => _root_.Perennial.fmt.ArgWf ii ∨ (B a).isSome ∨
      (d.verb ∈ _root_.Perennial.fmt.methodVerbs ∧ d.sharpV = false ∧
        ii.ty = _root_.Perennial.io.fs.FileMode.ty ∧ ∃ m : w32, ii.v = #m)

/-- **Each argument suits its directive**, in order. An argument past the last directive is printed as by `%v` (Go's `%!(EXTRA …)`). -/
def fmt.strArgsAt (B : GoInterface → Option _root_.Perennial.fmt.Lent) :
    List _root_.Perennial.fmt.Directive → List GoInterface → Prop
  | _, [] => True
  | d :: ds, a :: xs => fmt.strArgAt B d a ∧ fmt.strArgsAt B ds xs
  | [], a :: xs => fmt.strArgAt B ⟨W8 118, false⟩ a ∧ fmt.strArgsAt B [] xs

/-- Arguments that are `nil` or basic values suit any directives. -/
theorem fmt.strArgsAt_basic (B : GoInterface → Option _root_.Perennial.fmt.Lent)
    (ds : List _root_.Perennial.fmt.Directive) (args : List GoInterface)
    (h : ∀ a ∈ args, a = GoInterface.nil ∨ ∃ ii, a = interface.ok ii ∧ _root_.Perennial.fmt.ArgWf ii) :
    fmt.strArgsAt B ds args := by
  induction args generalizing ds with
  | nil => cases ds <;> exact trivial
  | cons a xs ih =>
    have ha : ∀ d, fmt.strArgAt B d a := fun d => by
      rcases h a (List.mem_cons_self ..) with rfl | ⟨ii, rfl, hw⟩
      · exact trivial
      · exact Or.inl hw
    have hxs := fun ds => ih ds fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases ds with
    | nil => exact ⟨ha _, hxs _⟩
    | cons d ds => exact ⟨ha _, hxs _⟩

open Classical in
/-- **Lend the one argument `x`**, a `[]string` holding `ss`. -/
def fmt.lendStrs1 (x : GoInterface) (ss : List GoString) : GoInterface → Option _root_.Perennial.fmt.Lent :=
  fun y => if y = x then some (.strings ss) else none

theorem fmt.lendStrs1_self (x : GoInterface) (ss : List GoString) :
    fmt.lendStrs1 x ss x = some (.strings ss) := by
  simp [fmt.lendStrs1]

end pure

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Lending nothing. -/
theorem fmt.bytesOwn_noLent (dq : DFrac) (args : List GoInterface) :
    ⊢ _root_.Perennial.fmt.bytesOwn (GF := GF) dq (fun _ => none) args := by
  unfold _root_.Perennial.fmt.bytesOwn
  induction args with
  | nil => iapply BigSepL.bigSepL_nil.2; iempintro
  | cons a xs ih =>
    iapply BigSepL.bigSepL_cons.2
    isplitl []
    · unfold _root_.Perennial.fmt.bytesArgOwn; iempintro
    · iapply ih

/-- **A `[]string`'s points-to lends the one argument holding it.** -/
theorem fmt.bytesOwn_lendStrs1 (sl : GoSlice) (ss : List GoString) (dq : DFrac) :
    sl ↦*{dq} ss ⊢ _root_.Perennial.fmt.bytesOwn (GF := GF) dq
      (fmt.lendStrs1 (interface.ok (interface.mk (go.GoType.SliceType go.string) #sl)) ss)
      [interface.ok (interface.mk (go.GoType.SliceType go.string) #sl)] := by
  unfold _root_.Perennial.fmt.bytesOwn
  iintro Hsl
  iapply BigSepL.bigSepL_cons.2
  isplitl [Hsl]
  · unfold _root_.Perennial.fmt.bytesArgOwn
    rw [fmt.lendStrs1_self]
    simp only []
    iexists _, sl
    iframe Hsl
    ipureintro; exact ⟨rfl, rfl, rfl⟩
  · iapply BigSepL.bigSepL_nil.2; iempintro

end lemmas

end EtcdGrove
end Perennial
