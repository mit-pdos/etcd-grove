module

public import Proof.k8s_io.utils.lru.Defs

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.lru
open Iris Iris.BI Iris.ProofMode k8s_io.utils.lru

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [k8s_io.utils.lru.Assumptions]

/-- The capacity must be positive and leave room to insert one item before eviction. -/
abbrev Cache.Add.spec : Prop :=
  ∀ (c : Loc) (max : w64) (k : GoString) (v : GoInterface),
  0 < max.toNat → max.toNat + 1 < 2^63 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.utils.lru ∗ isCache c max }}
    (App (App (Val (c @!! go.GoType.PointerType Cache.ty @!! go!"Add"))
      (Val #(sync.mapStrKey k))) (Val #v))
  {{ RET #(); True }}

end Perennial.EtcdGrove.lru
