/- The health workload's counters (#102 item 9): the healthy quorum checks followed by a read of the member and the
answers of the local checks, for the result's note only. Their values never decide whether the workload panics, so the
mutex protects two arbitrary Go integers (as `MoveCount.lean`). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section counts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

def healthCountInv (cnt : Loc) : IProp GF :=
  iprop(∃ t m : w64,
    structFieldRef client.healthCount go!"fresh" cnt ↦ t ∗
    structFieldRef client.healthCount go!"local" cnt ↦ m)

theorem healthCountInv_close (cnt : Loc) (t m : w64) :
    structFieldRef client.healthCount go!"fresh" cnt ↦ t ∗
    structFieldRef client.healthCount go!"local" cnt ↦ m ⊢ healthCountInv (GF := GF) cnt := by
  iintro H
  iunfold healthCountInv
  iexists t, m
  iexact H

variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- The persistent handle shared by every loop's rounds and the final read. -/
def isHealthCount (cnt : Loc) : IProp GF :=
  iprop(∃ γ, sync.isMutex γ (structFieldRef client.healthCount go!"mu" cnt) (healthCountInv cnt))

instance isHealthCount_persistent (cnt : Loc) : Persistent (isHealthCount (GF := GF) cnt) := by
  unfold isHealthCount
  infer_instance

theorem isHealthCount_alloc (cnt : Loc) (E : CoPset) :
    cnt ↦ zero_val client.healthCount ⊢ |={E}=> isHealthCount (GF := GF) cnt := by
  iintro H
  iStructNamed H
  iunfold isHealthCount
  iapply sync.init_Mutex (healthCountInv cnt) E _ $$ mu
  inext
  let z := zero_val client.healthCount
  iapply healthCountInv_close cnt z.fresh' z.local'
  iframe

end counts

end etcd_dist_client
end EtcdGrove
end Perennial
