module

public import Proof.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Cache__removeElement
public import Proof.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Cache__Remove
public import Proof.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Cache__RemoveOldest
public import Proof.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Cache__Add
public import Proof.container.list.Link

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.innerLru
open Iris Iris.BI Iris.ProofMode k8s_io.utils.internal.third_party.forked.golang.golang_lru

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [k8s_io.utils.internal.third_party.forked.golang.golang_lru.Assumptions]

theorem Cache.wp_removeElement : Cache.removeElement.spec (GF := GF) (hG := hG) :=
  Cache.removeElement.wp_proof list.List.wp_Remove

theorem Cache.wp_Remove : Cache.Remove.spec (GF := GF) (hG := hG) :=
  Cache.Remove.wp_proof Cache.wp_removeElement

theorem Cache.wp_RemoveOldest : Cache.RemoveOldest.spec (GF := GF) (hG := hG) :=
  Cache.RemoveOldest.wp_proof list.List.wp_Back Cache.wp_removeElement

theorem Cache.wp_Add : Cache.Add.spec (GF := GF) (hG := hG) :=
  Cache.Add.wp_proof list.List.wp_MoveToFront list.List.wp_PushFront list.List.wp_Len
    Cache.wp_RemoveOldest

end Perennial.EtcdGrove.innerLru
