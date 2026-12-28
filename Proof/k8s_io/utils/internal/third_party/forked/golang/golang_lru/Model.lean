module

public import Proof.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Defs

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.innerLru
open Iris Iris.BI Iris.ProofMode k8s_io.utils.internal.third_party.forked.golang.golang_lru

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [k8s_io.utils.internal.third_party.forked.golang.golang_lru.Assumptions]

abbrev Item [GooseExts] := GoString × GoInterface

def Row.item (r : Row) : Item := (r.key, r.value)

def State.items (s : State) : List Item := s.rows.map Row.item

@[simp] theorem State.items_length (s : State) : s.items.length = s.rows.length :=
  List.length_map _

def removeItems (k : GoString) (xs : List Item) : List Item :=
  xs.filter (fun x => x.1 != k)

/-- A hit updates the value and moves it to the front. Only a miss can increase
the length, and only that case can evict the least recently used item. -/
def addItems (max : w64) (k : GoString) (v : GoInterface) (xs : List Item) : List Item :=
  let ys := (k,v) :: removeItems k xs
  if xs.length < ys.length ∧ max ≠ W64 0 ∧ max.toInt < ↑ys.length then ys.dropLast else ys

theorem removeItems_length_le (k : GoString) (xs : List Item) :
    (removeItems k xs).length ≤ xs.length :=
  List.length_filter_le _ _

theorem addItems_length_le (max : w64) (k : GoString) (v : GoInterface) (xs : List Item)
    (hm : 0 < max.toNat) (hb : max.toNat + 1 < 2^63) (hx : xs.length ≤ max.toNat) :
    (addItems max k v xs).length ≤ max.toNat := by
  have h := removeItems_length_le k xs
  have hm0 : max ≠ W64 0 := by word
  have hme : max.toInt = ↑max.toNat := by word
  simp only [addItems, List.length_cons, hme, hm0, ne_eq, not_false_eq_true, true_and]
  split <;> simp only [List.length_dropLast, List.length_cons] <;> omega

end Perennial.EtcdGrove.innerLru
