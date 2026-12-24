/- The proxy uses the LRU with string keys, arbitrary interface values
and no eviction callback. Each list node points to a separate entry. -/
module

public import Proof.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Base
public import Proof.container.list.Defs
public import Perennial.Proof.sync.MapDefs

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.innerLru
open Iris Iris.BI Iris.ProofMode k8s_io.utils.internal.third_party.forked.golang.golang_lru

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [k8s_io.utils.internal.third_party.forked.golang.golang_lru.Assumptions]

attribute [local instance high] sync.mapStrKeys

structure Row [GooseExts] where
  elem : Loc
  ptr : Loc
  key : GoString
  value : GoInterface

structure State [GooseExts] where
  ll : Loc
  table : Loc
  index : GMap GoInterface Loc
  rows : List Row

def Row.node (r : Row) : list.Entry :=
  (r.elem, interface.mkOk (go.GoType.PointerType entry.ty) #r.ptr)

def Row.cell (r : Row) : entry := ⟨sync.mapStrKey r.key, r.value⟩

/-- The table and the list contain exactly the same keys and element addresses. -/
def State.valid (s : State) : Prop :=
  (s.rows.map Row.key).Nodup ∧
  ∀ k e, s.index !! k = some e ↔
    ∃ r ∈ s.rows, k = sync.mapStrKey r.key ∧ e = r.elem

def ownCache (c : Loc) (max : w64) (s : State) (q : Qp) : IProp GF :=
  iprop(⌜s.valid⌝ ∗ c ↦{DFrac.own q} (Cache.mk max func.nil s.ll s.table) ∗
    s.table ↦${DFrac.own q} s.index ∗ list.ownList s.ll (s.rows.map Row.node) q ∗
    [∗list] r ∈ s.rows, r.ptr ↦{DFrac.own q} r.cell)

end Perennial.EtcdGrove.innerLru
