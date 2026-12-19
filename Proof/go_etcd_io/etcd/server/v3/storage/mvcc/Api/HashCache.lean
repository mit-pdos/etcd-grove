/- A reader may retain the evidence for its entry after releasing hashMu.
The cache can reorder and discard entries without changing that evidence. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.StoredHash

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.mvcc.api
open go_etcd_io.etcd.server.v3.storage.mvcc Iris Iris.BI Iris.ProofMode
variable [GooseExts] {GF : BundledGFunctors} [AllG GF]

/-- Only a store with a tracked backend exports hash evidence. -/
def cacheCert (a : Option AbsNames) (kh : KeyValueHash) : IProp GF :=
  match a with
  | some names => storedHash names kh
  | none => iprop(True)

instance cacheCert_persistent (a : Option AbsNames) (kh : KeyValueHash) :
    Persistent (cacheCert (GF := GF) a kh) := by
  cases a <;> simp only [cacheCert, storedHash] <;> infer_instance

/-- Membership suffices because the witness belongs to the value, independent
of its position or the number of times it occurs. -/
def hashCache (a : Option AbsNames) (xs : List KeyValueHash) : IProp GF :=
  iprop(□ ∀ kh : KeyValueHash, ⌜kh ∈ xs⌝ -∗ cacheCert a kh)

instance hashCache_persistent (a : Option AbsNames) (xs : List KeyValueHash) :
    Persistent (hashCache (GF := GF) a xs) := by unfold hashCache; infer_instance

theorem hashCache_empty (a : Option AbsNames) : ⊢ hashCache (GF := GF) a [] := by
  unfold hashCache
  iintro !> %kh %h
  simp at h

theorem hashCache_insert (a : Option AbsNames) (xs ys : List KeyValueHash) (h : KeyValueHash)
    (hp : (xs ++ [h]).Perm ys) :
    hashCache (GF := GF) a xs ∗ cacheCert a h ⊢ hashCache a ys := by
  unfold hashCache
  iintro ⟨#Hxs, #Hh⟩ !> %kh %hmem
  have hk := hp.mem_iff.mpr hmem
  rcases List.mem_append.mp hk with hold | hnew
  · iapply Hxs $$ %kh %hold
  · have heq : kh = h := List.mem_singleton.mp hnew
    subst kh
    iexact Hh

theorem hashCache_trim (a : Option AbsNames) (xs : List KeyValueHash) (lo hi : Nat) :
    hashCache (GF := GF) a xs ⊢ hashCache a (subslice lo hi xs) := by
  unfold hashCache
  iintro #Hxs !> %kh %hk
  unfold subslice at hk
  iapply Hxs $$ %kh %(List.mem_of_mem_take (List.mem_of_mem_drop hk))

theorem hashCache_lookup (a : Option AbsNames) (xs : List KeyValueHash) (j : Nat)
    (kh : KeyValueHash) (hx : xs[j]? = some kh) :
    hashCache (GF := GF) a xs ⊢ cacheCert a kh := by
  unfold hashCache
  iintro #Hxs
  iapply Hxs $$ %kh %(List.mem_of_getElem? hx)

end Perennial.EtcdGrove.mvcc.api
