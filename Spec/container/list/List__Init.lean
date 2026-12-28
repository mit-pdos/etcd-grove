module

public import Proof.container.list.Defs

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.list
open Iris Iris.BI Iris.ProofMode container.list

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [container.list.Assumptions]

abbrev List.Init.spec : Prop :=
  ∀ (l : Loc) (v : List'),
  {{ isPkgInit (PROP := IProp GF) pkg_id.container.list ∗ l ↦ v }}
    (App (Val (l @!! go.GoType.PointerType List'.ty @!! go!"Init")) (Val #()))
  {{ RET #l; ownList l [] 1 }}

end Perennial.EtcdGrove.list
