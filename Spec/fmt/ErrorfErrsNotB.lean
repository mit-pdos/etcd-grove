/-
`fmt.Errorf(format, args...)` wrapping one error argument (`%w`), with the contents of `[]byte`/`[]string`
arguments lent (2026-12-19, for `leasehttp.RenewHTTP`'s ``fmt.Errorf(`lease: %w. data = "%s"`, err, b)``, `b` a
`[]byte`): `fmt.ErrorfErrsNot.spec` over Perennial's `fmt.Errorf.spec_bytes`. Each argument is
`fmt.errArgAt errs` its directive or lent (`(B a).isSome`: Go calls no method of a `[]byte` or `[]string`), the
B-variant of `fmt.errArgsWf` (`fmt.errArgsWfB`, discharged by `errargs_wfB` at a literal format); the lent contents
(`fmt.bytesOwn dqb B args`) come back. Proved (`Proof/fmt/ErrorfErrsNotB.lean`, from `fmt.wp_Errorf_wrap1B`,
`Proof/fmt/ErrorfBytes.lean`). Lean-first.
-/
module

public import Spec.fmt.ErrorfErrsNot

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section args
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

/-- One argument under its directive: `fmt.errArgAt`, or lent (`B a` names its contents). -/
def fmt.errArgAtB (B : GoInterface → Option _root_.Perennial.fmt.Lent) (errs : List GoInterfaceOk)
    (d : fmt.Directive) (a : GoInterface) : Prop :=
  fmt.errArgAt errs d a ∨ (B a).isSome = true

/-- `fmt.errArgsAt` with `fmt.errArgAtB`. -/
def fmt.errArgsAtB (B : GoInterface → Option _root_.Perennial.fmt.Lent) (errs : List GoInterfaceOk) :
    List fmt.Directive → List GoInterface → Prop
  | _, [] => True
  | d :: ds, a :: xs => fmt.errArgAtB B errs d a ∧ fmt.errArgsAtB B errs ds xs
  | [], a :: xs => fmt.errArgAtB B errs ⟨W8 118, false⟩ a ∧ fmt.errArgsAtB B errs [] xs

/-- `fmt.errArgsWf` with lent arguments: no `#` in the format, its directives parse, and each argument is
`fmt.errArgAtB` its directive. -/
def fmt.errArgsWfB (B : GoInterface → Option _root_.Perennial.fmt.Lent) (errs : List GoInterfaceOk)
    (format : GoString) (args : List GoInterface) : Prop :=
  W8 35 ∉ format ∧ ∃ ds, fmt.fmtDirectives format = some ds ∧ fmt.errArgsAtB B errs ds args

theorem fmt.errArgsWfB_intro {B : GoInterface → Option _root_.Perennial.fmt.Lent}
    {errs : List GoInterfaceOk} {format : GoString} {args : List GoInterface}
    {ds : List fmt.Directive} (h0 : W8 35 ∉ format) (h : fmt.fmtDirectives format = some ds)
    (h2 : fmt.errArgsAtB B errs ds args) : fmt.errArgsWfB B errs format args := ⟨h0, ds, h, h2⟩

end args

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev fmt.ErrorfErrsNotB.spec : Prop :=
  ∀ (B : GoInterface → Option _root_.Perennial.fmt.Lent) (dqb : DFrac)
    (format : GoString) (args_sl : GoSlice) (args : List GoAny) (errs : List GoInterfaceOk)
    (e : GoInterfaceOk) (t : GoInterface),
  fmt.errArgsWfB B errs format args → fmt.wrapsErr format args e → e ∈ errs →
  (∀ tii, t = interface.ok tii → _root_.Perennial.errors.IsPointerError tii ∧
    tii.ty ≠ go.GoType.PointerType _root_.Perennial.fmt.wrapError.ty) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ args_sl ↦* args ∗
        _root_.Perennial.fmt.bytesOwn dqb B args ∗
        ([∗list] e ∈ errs, errOk e) ∗ errTreeNot (GoInterface.ok e) t ∗ errTreeTerm (GoInterface.ok e) }}
      (App (App (Val (@! _root_.Perennial.fmt.Errorf)) (Val #format)) (Val #args_sl))
    {{ (err : GoInterfaceOk), RET #(interface.ok err); _root_.Perennial.fmt.bytesOwn dqb B args ∗
        errOk err ∗ errTreeNot (GoInterface.ok err) t ∗ errTreeTerm (GoInterface.ok err) }}

end spec

/-- **`fmt.errArgsWfB` of a call with a literal format**: as `errargs_wf`, and a lent argument by
`(B a).isSome` (`simp` with the lemmas given, e.g. `errargs_wfB [fmt.lend1_self]`). -/
syntax "errargs_wfB" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| errargs_wfB $[[$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    `(tactic| (
      refine fmt.errArgsWfB_intro (by decide) (by rfl) ?_
      simp only [fmt.errArgsAtB, fmt.errArgAtB, fmt.errArgAt, fmt.errArgVerbs, interface.mkOk]
      repeat' first
        | exact True.intro
        | refine ⟨?_, ?_⟩
        | exact Or.inl (Or.inl (argWf_uint32 _))
        | exact Or.inl (Or.inl (argWf_uint64 _))
        | exact Or.inl (Or.inl (argWf_int64 _))
        | exact Or.inl (Or.inl (argWf_int _))
        | exact Or.inl (Or.inl (argWf_string _))
        | (apply Or.inl; apply Or.inr; refine ⟨?_, ?_, ?_⟩
           · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, _root_.true_or, _root_.or_true]
           · decide
           · first | rfl | exact True.intro)
        | (apply Or.inr; simp [$ls,*])))

end EtcdGrove
end Perennial
