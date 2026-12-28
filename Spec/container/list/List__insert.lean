module

public import Proof.container.list.Defs

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.list
open Iris Iris.BI Iris.ProofMode container.list

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [container.list.Assumptions]

abbrev List.insert.spec : Prop :=
  ∀ (l : Loc) (xs : List Entry) (e : Loc) (v : GoInterface), xs.length + 1 < 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.container.list ∗ ownList l xs 1 ∗
      e ↦ (container.list.Element.mk null null null v) }}
    (App (App (Val (l @!! go.GoType.PointerType List'.ty @!! go!"insert")) (Val #e))
      (Val #(root (GF := GF) l)))
  {{ RET #e; ownList l ((e,v) :: xs) 1 }}

end Perennial.EtcdGrove.list
