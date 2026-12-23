module

public import Proof.container.list.Defs

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.list
open Iris Iris.BI Iris.ProofMode container.list

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [container.list.Assumptions]

abbrev New.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.container.list }}
    (App (Val (@! container.list.New)) (Val #()))
  {{ (l : Loc), RET #l; ownList l [] 1 }}

end Perennial.EtcdGrove.list
