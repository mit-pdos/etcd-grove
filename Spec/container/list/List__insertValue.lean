module

public import Proof.container.list.Defs

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.list
open Iris Iris.BI Iris.ProofMode container.list

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [container.list.Assumptions]

abbrev List.insertValue.spec : Prop :=
  ∀ (l : Loc) (xs : List Entry) (v : GoInterface), xs.length + 1 < 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.container.list ∗ ownList l xs 1 }}
    (App (App (Val (l @!! go.GoType.PointerType List'.ty @!! go!"insertValue")) (Val #v))
      (Val #(root (GF := GF) l)))
  {{ (e : Loc), RET #e; ownList l ((e,v) :: xs) 1 }}

end Perennial.EtcdGrove.list
