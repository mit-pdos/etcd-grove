/-
`fmt.Errorf(format, args...)` of a format with no `%w`, with the contents of `[]byte`/`[]string` arguments lent
(2026-12-19, for `leasehttp.RenewHTTP`'s `fmt.Errorf("lease: unknown error(%s)", b)`, `b` a `[]byte`):
`fmt.ErrorfPlain.spec` over Perennial's `fmt.Errorf.spec_bytes` in place of `fmt.Errorf.spec`. The contents named
by `B` are lent (`fmt.bytesOwn dqb B xs`, given back), and a lent argument is admitted under any directive
(`fmt.argsOkB`). `fmt.lend1` (`Proof/fmt/ErrorfBytes.lean`) lends one `[]byte`; `fmt.argsOkB_allLent` and
`fmt.bytesOwn_lend1` there discharge the premises of a call whose only arguments are lent. Proved
(`Proof/fmt/ErrorfPlainB.lean`, from `fmt.wp_Errorf_bytes`). Lean-first.
-/
module

public import Spec.fmt.ErrorfPlain

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.fmt.Assumptions]

/-- See the file header. -/
abbrev fmt.ErrorfPlainB.spec : Prop :=
  ∀ (B : GoInterface → Option _root_.Perennial.fmt.Lent) (dqb : DFrac)
    (format : GoString) (args_sl : GoSlice) (xs : List GoInterface) (dq : DFrac),
  (∃ ds, fmt.fmtDirectives format = some ds ∧ ∀ d ∈ ds, d.verb ≠ W8 119) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ args_sl ↦*{dq} xs ∗
      _root_.Perennial.fmt.bytesOwn dqb B xs ∗
      _root_.Perennial.fmt.argsOkB B fmt.errorfVerbs format xs }}
    (App (App (Val (@! _root_.Perennial.fmt.Errorf)) (Val #format)) (Val #args_sl))
  {{ (x : Loc), RET #(interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x);
      args_sl ↦*{dq} xs ∗ _root_.Perennial.fmt.bytesOwn dqb B xs ∗
      ∃ msg : GoString, errStrCell x msg ∗ ⌜fmt.litPrefix format <+: msg⌝ ∗
      □ ∀ Φ : val → IProp GF, ▷ Φ #msg -∗
        WP (App (Val #(methods (go.GoType.PointerType _root_.Perennial.errors.errorString.ty)
          go!"Error" #x)) (Val #())) {{ Φ }} }}

end spec

end EtcdGrove
end Perennial
