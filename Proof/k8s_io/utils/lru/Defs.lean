module

public import Proof.k8s_io.utils.lru.Base
public import Proof.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Defs
public import Perennial.Proof.sync.RWMutexGuard

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.lru
open Iris Iris.BI Iris.ProofMode k8s_io.utils.lru

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [k8s_io.utils.lru.Assumptions]

/-- A zero capacity disables eviction. A positive capacity bounds the length
at lock boundaries. Add checks the capacity to rule out insertion overflow. -/
abbrev BoundedState [GooseExts] (max : w64) :=
  {s : innerLru.State // 0 < max.toNat → s.rows.length ≤ max.toNat}

/-- The inner state can change while the writer holds the whole predicate. -/
def lockInv (ptr : Loc) (max : w64) (q : Qp) : IProp GF :=
  iprop(∃ s : BoundedState max, innerLru.ownCache ptr max s.val q)

/-- The inner pointer never changes. Writers can acquire the guard repeatedly. -/
def isCache (c : Loc) (max : w64) : IProp GF :=
  iprop(∃ ptr : Loc, structFieldRef Cache go!"cache" c ↦□ ptr ∗
    sync.isRWMutexGuard (structFieldRef Cache go!"lock" c) (lockInv ptr max))

instance isCache_persistent (c : Loc) (max : w64) :
    Persistent (isCache (GF := GF) c max) := by
  unfold isCache
  infer_instance

/-- A caller needs one reader slot for the duration of a read-locked operation. -/
def reader (c : Loc) (max : w64) : IProp GF :=
  iprop(∃ ptr : Loc, structFieldRef Cache go!"cache" c ↦□ ptr ∗
    sync.ownRWMutex (structFieldRef Cache go!"lock" c) (lockInv ptr max))

/-- All reader permissions from one fresh mutex. The owner can pair them
with another mutex before assigning a pair to each participating thread. -/
def freshReaders (R : IProp GF) : IProp GF :=
  iprop([∗list] _x ∈ List.replicate (Int.toNat sync.rwmutex.actualMaxReaders) (), R)

end Perennial.EtcdGrove.lru
