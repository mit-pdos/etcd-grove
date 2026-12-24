/-
`(*uint64Value).Set(s)` of a number's decimal text: nil, and the variable is the number. (`strconv.ParseUint` in base 0:
the other texts it accepts, `0x10`, `1_000`, are not covered, nor are its errors.)
Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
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
abbrev flag.uint64Value.Set.spec : Prop :=
  ∀ (p : Loc) (v n : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ p ↦ v }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.flag.uint64Value.ty @!! go!"Set")) (Val #(_root_.Perennial.internal.strconv.fmtUint n (W64 10))))
  {{ RET #(GoInterface.nil); p ↦ n }}

end spec

end EtcdGrove
end Perennial
