/-
`sortFlags(flags)`: a fresh slice of the pointers a map from names to flags holds, sorted by name.
Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Proof.flag.Defs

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
abbrev flag.sortFlags.spec : Prop :=
  ∀ (r : Loc) (m : GMap GoString Loc) (fls : List _root_.Perennial.flag.Flag),
  (fls.map (·.Name')).Nodup → (∀ n, (m !! n).isSome ↔ n ∈ fls.map (·.Name')) → fls.length ≤ 2 ^ 62 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ flag.ownMapN r m ∗
      □ (∀ n l, ⌜m !! n = some l⌝ → ∃ fl, ⌜fl ∈ fls ∧ fl.Name' = n⌝ ∗ flag.isFlagPtr l fl) }}
    (App (Val (@! _root_.Perennial.flag.sortFlags)) (Val #r))
  {{ (sl : GoSlice) (ls : List Loc) (fls' : List _root_.Perennial.flag.Flag), RET #sl; flag.ownMapN r m ∗ sl ↦* ls ∗
      ⌜flag.visitOrder fls' fls ∧ ls.length = fls'.length⌝ ∗
      □ (∀ (i : Nat) (l : Loc) (fl : _root_.Perennial.flag.Flag), ⌜ls[i]? = some l ∧ fls'[i]? = some fl⌝ →
        flag.isFlagPtr l fl) }}

end spec

end EtcdGrove
end Perennial
