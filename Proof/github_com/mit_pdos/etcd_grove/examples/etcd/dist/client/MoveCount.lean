/- The moveLeader workload's counters (#101 item 10): rounds that found a leader and a target, and
transfers `MoveLeader` reported done, for the result's note only. Their values never decide whether
the workload panics, so the mutex protects two arbitrary Go integers. -/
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

def moveCountInv (cnt : Loc) : IProp GF :=
  iprop(∃ t m : w64,
    structFieldRef client.moveCount go!"tried" cnt ↦ t ∗
    structFieldRef client.moveCount go!"moved" cnt ↦ m)

theorem moveCountInv_close (cnt : Loc) (t m : w64) :
    structFieldRef client.moveCount go!"tried" cnt ↦ t ∗
    structFieldRef client.moveCount go!"moved" cnt ↦ m ⊢ moveCountInv (GF := GF) cnt := by
  iintro H
  iunfold moveCountInv
  iexists t, m
  iexact H

variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- The persistent handle shared by every loop's rounds and the final read. -/
def isMoveCount (cnt : Loc) : IProp GF :=
  iprop(∃ γ, sync.isMutex γ (structFieldRef client.moveCount go!"mu" cnt) (moveCountInv cnt))

instance isMoveCount_persistent (cnt : Loc) : Persistent (isMoveCount (GF := GF) cnt) := by
  unfold isMoveCount
  infer_instance

theorem isMoveCount_alloc (cnt : Loc) (E : CoPset) :
    cnt ↦ zero_val client.moveCount ⊢ |={E}=> isMoveCount (GF := GF) cnt := by
  iintro H
  iStructNamed H
  iunfold isMoveCount
  iapply sync.init_Mutex (moveCountInv cnt) E _ $$ mu
  inext
  let z := zero_val client.moveCount
  iapply moveCountInv_close cnt z.tried' z.moved'
  iframe tried moved

end counts

end etcd_dist_client
end EtcdGrove
end Perennial
