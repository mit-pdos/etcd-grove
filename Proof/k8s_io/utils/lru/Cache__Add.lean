module

public import Spec.k8s_io.utils.lru.Cache__Add
public import Spec.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Cache__Add
public import Perennial.Proof.sync.Results

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.lru
open Iris Iris.BI Iris.ProofMode k8s_io.utils.lru

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [k8s_io.utils.lru.Assumptions]

theorem Cache.Add.wp_proof (innerAdd : innerLru.Cache.Add.spec (GF := GF) (hG := hG)) :
    Cache.Add.spec (GF := GF) (hG := hG) := by
  intro c max k v hm hb
  wp_start as #Hc
  iunfold isCache at Hc
  icases Hc with ⟨%ptr, #Hptr, #Hguard⟩
  wp_apply wp_with_defer as %defer defer
  wp_apply sync.RWMutex.wp_Lock_guard $$ [$Hguard] as ⟨Hlk, HP⟩
  iunfold lockInv at HP
  icases HP with ⟨%s, Hcache⟩
  have hx := s.property hm
  have hlen : s.val.rows.length + 1 < 2^63 := by omega
  wp_apply (innerAdd ptr max s.val k v hlen) $$ [$Hcache] as ⟨%t, %ht, Hcache⟩
  have htbound : t.rows.length ≤ max.toNat := by
    rw [← innerLru.State.items_length, ht]
    exact innerLru.addItems_length_le max k v _ hm hb (by simpa using hx)
  wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hcache]
  · inext
    iunfold lockInv
    iexists (⟨t, fun _ => htbound⟩ : BoundedState max)
    iexact Hcache
  iapply HΦ
  itrivial

end Perennial.EtcdGrove.lru
