module

public import Proof.container.list.Path

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.list
open Iris Iris.BI Iris.ProofMode container.list

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [container.list.Assumptions]

abbrev List.lazyInit.spec : Prop :=
  ∀ (l : Loc) (xs : List Entry),
  {{ isPkgInit (PROP := IProp GF) pkg_id.container.list ∗ ownList l xs 1 }}
    (App (Val (l @!! go.GoType.PointerType List'.ty @!! go!"lazyInit")) (Val #()))
  {{ RET #(); ownList l xs 1 }}

end Perennial.EtcdGrove.list
