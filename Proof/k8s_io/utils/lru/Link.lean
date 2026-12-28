module

public import Proof.k8s_io.utils.lru.New
public import Proof.k8s_io.utils.lru.Cache__Len
public import Proof.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Link

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.lru
open Iris Iris.BI Iris.ProofMode k8s_io.utils.lru

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [k8s_io.utils.lru.Assumptions]

theorem wp_New : New.spec (GF := GF) (hG := hG) :=
  New.wp_proof innerLru.wp_New

theorem Cache.wp_Len : Cache.Len.spec (GF := GF) (hG := hG) :=
  Cache.Len.wp_proof innerLru.Cache.wp_Len

end Perennial.EtcdGrove.lru
