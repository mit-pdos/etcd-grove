module

public import Proof.container.list.Defs

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.list
open Iris Iris.BI Iris.ProofMode container.list

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [container.list.Assumptions]

abbrev List.move.spec : Prop :=
  ∀ (l : Loc) (pre post : List Entry) (e : Loc) (v : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.container.list ∗ ownList l (pre ++ (e,v) :: post) 1 }}
    (App (App (Val (l @!! go.GoType.PointerType List'.ty @!! go!"move")) (Val #e))
      (Val #(root (GF := GF) l)))
  {{ RET #(); ownList l ((e,v) :: (pre ++ post)) 1 }}

end Perennial.EtcdGrove.list
