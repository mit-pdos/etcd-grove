module

public import Proof.k8s_io.utils.lru.Cache__Add
public import Proof.k8s_io.utils.lru.Cache__Remove
public import Proof.k8s_io.utils.internal.third_party.forked.golang.golang_lru.MutationLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.lru
open Iris Iris.BI Iris.ProofMode k8s_io.utils.lru

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [k8s_io.utils.lru.Assumptions]

theorem Cache.wp_Add : Cache.Add.spec (GF := GF) (hG := hG) :=
  Cache.Add.wp_proof innerLru.Cache.wp_Add

theorem Cache.wp_Remove : Cache.Remove.spec (GF := GF) (hG := hG) :=
  Cache.Remove.wp_proof innerLru.Cache.wp_Remove

end Perennial.EtcdGrove.lru
