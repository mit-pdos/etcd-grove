/-
`fmt.Errorf(format, e)` with one `%w` of an `errors.New` error, as package initializers call it (real
start-up's initializers, 2026-12-24): `fmt.wp_Errorf_wrap1` at that argument. Lean-first (no Rocq counterpart).
-/
module

public import Proof.fmt.ErrorfArgs
public import Proof.errors.ErrorStringOk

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
variable [package_sem : _root_.Perennial.fmt.Assumptions]

/-- **`fmt.Errorf(format, x)`, whose only directive is `%w`, of an `errors.New` error `x`**: a `*fmt.wrapError`
that holds `x`, whose `Error()` returns a string. -/
theorem fmt.wp_Errorf_wrapVar (format msg : GoString) (x : Loc) (args_sl : GoSlice)
    (h0 : W8 35 ∉ format) (hd : _root_.Perennial.fmt.fmtDirectives format = some [⟨W8 119, false⟩]) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗
        args_sl ↦* [GoInterface.ok ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩] ∗
        □ ∀ Φ : val → IProp GF, ▷ Φ #msg -∗
          WP (App (Val #(methods (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) go!"Error" #x))
            (Val #())) {{ Φ }} }}
      (App (App (Val (@! _root_.Perennial.fmt.Errorf)) (Val #format)) (Val #args_sl))
    {{ (l : Loc), RET #(interface.mkOk (go.GoType.PointerType _root_.Perennial.fmt.wrapError.ty) #l);
        errOk ⟨go.GoType.PointerType _root_.Perennial.fmt.wrapError.ty, #l⟩ ∗
        l.[_root_.Perennial.fmt.wrapError, go!"err"] ↦□
          GoInterface.ok ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩ }} := by
  iintro %Φ ⟨#Hpkg, Hsl, #Hx⟩ HΦ
  ihave #He := errorString_errOk x msg $$ Hx
  have hw : fmt.errArgsWf [⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩] format
      [GoInterface.ok ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩] :=
    ⟨h0, _, hd, Or.inr ⟨List.mem_singleton.2 rfl, by decide, rfl⟩, trivial⟩
  wp_apply (fmt.wp_Errorf_wrap1 format args_sl
    [GoInterface.ok ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩]
    [⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩]
    ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩
    hw ⟨_, 0, hd, by rfl, rfl⟩ (List.mem_singleton.2 rfl)) $$ [$Hpkg $Hsl]
  · iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => errOk (GF := GF) e)).2
    iexact He
  iexact HΦ

end proof

end EtcdGrove
end Perennial
