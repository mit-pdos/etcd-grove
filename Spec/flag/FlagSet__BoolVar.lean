/-
`(*FlagSet).BoolVar(p, name, value, usage)`: `*p` is the default `value`, and the flag `name` bound to `p` joins
the set (`FlagSet.Var`'s premises on the name).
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
abbrev flag.FlagSet.BoolVar.spec : Prop :=
  ∀ (f : Loc) (st : flag.FlagSetSt) (p : Loc) (name : GoString) (v v0 : Bool) (usage : GoString),
  flag.nameOk name → name ∉ st.flags.map (·.Name') →
  {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ flag.ownFlagSet f st ∗ p ↦ v0 }}
    (App (App (App (App (Val (f @!! go.GoType.PointerType _root_.Perennial.flag.FlagSet.ty @!! go!"BoolVar")) (Val #p)) (Val #name)) (Val #v)) (Val #usage))
  {{ RET #(); flag.ownFlagSet f (st.add ⟨name, usage, flag.ptrValue _root_.Perennial.flag.boolValue.ty p, if v then go!"true" else go!"false"⟩) ∗ p ↦ v }}

end spec

end EtcdGrove
end Perennial
