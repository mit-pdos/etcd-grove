/-
`NewFlagSet(name, errorHandling)`: a new flag set with no flags. (Neither the name nor the error handling
shows in the state: only failing paths read them.)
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
abbrev flag.NewFlagSet.spec : Prop :=
  ∀ (name : GoString) (errorHandling : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.flag }}
    (App (App (Val (@! _root_.Perennial.flag.NewFlagSet)) (Val #name)) (Val #errorHandling))
  {{ (f : Loc), RET #f; flag.ownFlagSet f {} }}

end spec

end EtcdGrove
end Perennial
