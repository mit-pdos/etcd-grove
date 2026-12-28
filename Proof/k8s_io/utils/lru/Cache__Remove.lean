module

public import Spec.k8s_io.utils.lru.Cache__Remove
public import Spec.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Cache__Remove
public import Perennial.Proof.sync.Results

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.lru
open Iris Iris.BI Iris.ProofMode k8s_io.utils.lru

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [k8s_io.utils.lru.Assumptions]

theorem Cache.Remove.wp_proof (innerRemove : innerLru.Cache.Remove.spec (GF := GF) (hG := hG)) :
    Cache.Remove.spec (GF := GF) (hG := hG) := by
  intro c max k
  wp_start as #Hc
  iunfold isCache at Hc
  icases Hc with ⟨%ptr, #Hptr, #Hguard⟩
  wp_apply wp_with_defer as %defer defer
  wp_apply sync.RWMutex.wp_Lock_guard $$ [$Hguard] as ⟨Hlk, HP⟩
  iunfold lockInv at HP
  icases HP with ⟨%s, Hcache⟩
  wp_apply (innerRemove ptr max s.val k) $$ [$Hcache] as ⟨%t, %ht, Hcache⟩
  have htbound : 0 < max.toNat → t.rows.length ≤ max.toNat := by
    intro hm
    rw [← innerLru.State.items_length, ht]
    exact Nat.le_trans (innerLru.removeItems_length_le k _) (by simpa using s.property hm)
  wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hcache]
  · inext
    iunfold lockInv
    iexists (⟨t, htbound⟩ : BoundedState max)
    iexact Hcache
  iapply HΦ
  itrivial

end Perennial.EtcdGrove.lru
