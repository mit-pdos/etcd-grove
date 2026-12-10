/-
**Every lease of the KV model's table has a TTL at most `maxLeaseTTL`** (2026-12-09). Pure.

The model's table changes only by a grant that `leaseGrantOk` admits (which bounds its TTL by
`maxLeaseTTL`, as `lessor.Grant`'s `ErrLeaseTTLTooLarge`) and by a revocation (a filter); so the
bound of the initial table is kept by every entry. Symbolic in `maxLeaseTTL`: no proof here reads
its value.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVModelDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.etcd.server.v3.etcdserver

/-- **Every lease of `T` has a TTL at most `maxLeaseTTL`.** -/
def leaseTTLsLeMax (T : LeaseTable) : Prop :=
  ∀ p ∈ T, sint.Z p.2 ≤ maxLeaseTTL

theorem backendTable_ttlLeMax (rq : apply.IRRModel) {lt : LeaseTable} (h : leaseTTLsLeMax lt) :
    leaseTTLsLeMax (backendTable rq lt) := by
  unfold backendTable
  split
  · split
    · split
      · rename_i hok
        intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · exact h p hp
        · rw [List.mem_singleton.1 hp]; exact hok.2.1
      · exact h
    · exact h
  · split
    · split
      · intro p hp; exact h p (List.mem_filter.1 hp).1
      · exact h
    · exact h
  · exact h

theorem chainTable_ttlLeMax (ch : apply.Chain) (rq : apply.IRRModel) {lt : LeaseTable}
    (h : leaseTTLsLeMax lt) : leaseTTLsLeMax (chainTable ch rq lt) := by
  induction ch with
  | backend => exact backendTable_ttlLeMax rq h
  | corrupt c ih => unfold chainTable; split <;> first | exact h | exact ih
  | capped c ih => unfold chainTable; split <;> first | exact h | exact ih
  | auth _ c ih => exact ih
  | quota c ih => exact ih

theorem kvTable_ttlLeMax (c₀ : w64) (ch : apply.Chain) {lt : LeaseTable} (m : EntryModel)
    (h : leaseTTLsLeMax lt) : leaseTTLsLeMax (kvTable c₀ ch lt m) := by
  unfold kvTable
  split
  · split
    · exact h
    · split
      · unfold dispatchTable
        split
        · exact h
        · exact chainTable_ttlLeMax ch _ h
      · exact h
  · exact h

/-- **The request lemma**: every lease in the table of a raft log `A` has a TTL at most
`maxLeaseTTL`, when every lease of the initial table `lt₀` has. -/
theorem kvTableOf_ttlLeMax (c₀ : w64) (ch : apply.Chain) (A : List EntryModel) :
    ∀ lt₀ : LeaseTable, leaseTTLsLeMax lt₀ → leaseTTLsLeMax (kvTableOf c₀ ch lt₀ A) := by
  induction A with
  | nil => intro lt₀ h; exact h
  | cons m A ih => intro lt₀ h; exact ih _ (kvTable_ttlLeMax c₀ ch m h)

/-- From the empty table (the lessor `NewLessor` gives). -/
theorem kvTableOf_nil_ttlLeMax (c₀ : w64) (ch : apply.Chain) (A : List EntryModel) :
    ∀ p ∈ kvTableOf c₀ ch [] A, sint.Z p.2 ≤ maxLeaseTTL :=
  kvTableOf_ttlLeMax c₀ ch A [] (fun _ h => absurd h List.not_mem_nil)

end EtcdGrove
end Perennial
