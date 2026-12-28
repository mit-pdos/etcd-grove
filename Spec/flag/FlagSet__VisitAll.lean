/-
`(*FlagSet).VisitAll(fn)` calls `fn` once on every registered flag, in the order of the names. The caller's
invariant `Q done` says what holds after the flags `done`; it starts from the flag set itself, which `VisitAll`
does not read any more once it has sorted the flags, so `fn` may use it. (The bound on the number of flags is
`slices.SortFunc`'s.)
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
abbrev flag.FlagSet.VisitAll.spec : Prop :=
  ∀ (f : Loc) (st : flag.FlagSetSt) (fn : GoFunc) (Q : List _root_.Perennial.flag.Flag → IProp GF),
  st.flags.length ≤ 2 ^ 62 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ flag.ownFlagSet f st ∗ (flag.ownFlagSet f st -∗ Q []) ∗
      □ (∀ (done rest : List _root_.Perennial.flag.Flag) (fl : _root_.Perennial.flag.Flag) (l : Loc),
        ⌜flag.visitOrder (done ++ fl :: rest) st.flags⌝ → flag.isFlagPtr l fl →
        {{ Q done }} (App (Val #fn) (Val #l)) {{ RET #(); Q (done ++ [fl]) }}) }}
    (App (Val (f @!! go.GoType.PointerType _root_.Perennial.flag.FlagSet.ty @!! go!"VisitAll")) (Val #fn))
  {{ (fls : List _root_.Perennial.flag.Flag), RET #(); ⌜flag.visitOrder fls st.flags⌝ ∗ Q fls }}

end spec

end EtcdGrove
end Perennial
