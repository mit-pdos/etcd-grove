/-
`strconv.AppendInt` in base 10 (`strconv/itoa.go`, over `internal/strconv`'s, both translated by Perennial). Lean-first
(no Rocq counterpart).
-/
module

public import Perennial.Proof.strconv.Base
public import Perennial.Proof.internal.strconv.FormatBasics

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
variable [package_sem : _root_.Perennial.strconv.Assumptions]

/-- `strconv.AppendInt(dst, i, 10)`: `dst` with the decimal digits of the signed `i` (after a `-` if it is negative) after it, the result owned with its capacity. -/
abbrev strconv.AppendInt.spec : Prop :=
  ∀ (dst : GoSlice) (bs : List w8) (i : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.strconv ∗ dst ↦* bs ∗ ownSliceCap w8 dst (DFrac.own 1) }}
      (App (App (App (Val (@! _root_.Perennial.strconv.AppendInt)) (Val #dst)) (Val #i)) (Val #(W64 10)))
    {{ (dst' : GoSlice), RET #dst';
        dst' ↦* (bs ++ _root_.Perennial.internal.strconv.fmtInt i (W64 10)) ∗ ownSliceCap w8 dst' (DFrac.own 1) }}

end spec

end EtcdGrove
end Perennial
