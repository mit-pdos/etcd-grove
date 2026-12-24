module

public import Proof.k8s_io.utils.lru.Defs

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.lru
open Iris Iris.BI Iris.ProofMode k8s_io.utils.lru

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [k8s_io.utils.lru.Assumptions]

abbrev Cache.Len.spec : Prop :=
  ∀ (c : Loc) (max : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.utils.lru ∗ reader c max }}
    (App (Val (c @!! go.GoType.PointerType Cache.ty @!! go!"Len")) (Val #()))
  {{ (n : w64), RET #n; reader c max }}

end Perennial.EtcdGrove.lru
