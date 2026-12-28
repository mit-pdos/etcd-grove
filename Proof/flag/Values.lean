/-
The built-in flag values: the `flag.Value` that `FlagSet.BoolVar(p, ...)` and its like register, a pointer to the
caller's variable. The variable stays its owner's (`p ↦ v`); `Proof/flag/ValueLaws.lean` gives their contracts.
Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Proof.flag.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI map

/-- The flag value of the variable at `p` of the built-in value type `T` (`boolValue.ty`, ...). -/
abbrev flag.ptrValue [GooseExts] [GoGlobalContext] (T : go.GoType) (p : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType T) #p

end EtcdGrove
end Perennial
