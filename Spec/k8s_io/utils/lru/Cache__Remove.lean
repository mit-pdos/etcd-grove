module

public import Proof.k8s_io.utils.lru.Defs

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.lru
open Iris Iris.BI Iris.ProofMode k8s_io.utils.lru

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [k8s_io.utils.lru.Assumptions]

abbrev Cache.Remove.spec : Prop :=
  ∀ (c : Loc) (max : w64) (k : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.utils.lru ∗ isCache c max }}
    (App (Val (c @!! go.GoType.PointerType Cache.ty @!! go!"Remove")) (Val #(sync.mapStrKey k)))
  {{ RET #(); True }}

end Perennial.EtcdGrove.lru
