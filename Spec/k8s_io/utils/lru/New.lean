module

public import Proof.k8s_io.utils.lru.Defs

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.lru
open Iris Iris.BI Iris.ProofMode k8s_io.utils.lru

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [k8s_io.utils.lru.Assumptions]

abbrev New.spec : Prop :=
  ∀ max : w64,
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.utils.lru }}
    (App (Val (@! k8s_io.utils.lru.New)) (Val #max))
  {{ (c : Loc), RET #c; isCache c max ∗
      [∗list] _x ∈ List.replicate (Int.toNat sync.rwmutex.actualMaxReaders) (), reader c max }}

end Perennial.EtcdGrove.lru
