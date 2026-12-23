module

public import Spec.k8s_io.utils.lru.Cache__Len
public import Spec.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Cache__Len
public import Perennial.Proof.sync.Results

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.lru
open Iris Iris.BI Iris.ProofMode k8s_io.utils.lru

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [k8s_io.utils.lru.Assumptions]

theorem Cache.Len.wp_proof (innerLen : innerLru.Cache.Len.spec (GF := GF) (hG := hG)) :
    Cache.Len.spec (GF := GF) (hG := hG) := by
  intro c max
  wp_start as Hrd
  iunfold reader at Hrd
  icases Hrd with ⟨%ptr, #Hptr, Hrd⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply sync.RWMutex.wp_RLock $$ [$Hrd] as ⟨Hrl, HP⟩
  iunfold lockInv at HP
  icases HP with ⟨%s, Hcache⟩
  wp_apply innerLen $$ [$Hcache] as Hcache
  wp_apply sync.RWMutex.wp_RUnlock $$ [$Hrl Hcache] as Hrd
  · inext
    iunfold lockInv
    iexists s
    iexact Hcache
  iapply HΦ
  iunfold reader
  iexists ptr
  iframe Hptr Hrd

end Perennial.EtcdGrove.lru
