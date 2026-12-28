module

public import Proof.container.list.Path

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.list
open Iris Iris.BI Iris.ProofMode container.list

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [container.list.Assumptions]

abbrev List.Back.spec : Prop :=
  ∀ (l : Loc) (xs : List Entry) (q : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.container.list ∗ ownList l xs q }}
    (App (Val (l @!! go.GoType.PointerType List'.ty @!! go!"Back")) (Val #()))
  {{ RET #(back null xs); ownList l xs q }}

end Perennial.EtcdGrove.list
