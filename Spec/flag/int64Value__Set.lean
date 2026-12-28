/-
`(*int64Value).Set(s)` of the decimal text of a number that is not negative: nil, and the variable is the number.
(`strconv.ParseInt` in base 0: the other texts it accepts, `-1`, `0x10`, `1_000`, are not covered, nor are its errors.)
Lean-first (`--quota-backend-bytes` on the command line, 2026-12-27; no Rocq counterpart).
-/
module

public import Proof.flag.Values

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI map

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev flag.int64Value.Set.spec : Prop :=
  ∀ (p : Loc) (v n : w64), 0 ≤ sint.Z n →
  {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ p ↦ v }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.flag.int64Value.ty @!! go!"Set")) (Val #(_root_.Perennial.internal.strconv.fmtInt n (W64 10))))
  {{ RET #(GoInterface.nil); p ↦ n }}

end spec

end EtcdGrove
end Perennial
