/- A key keeps its creation revision until the log records a deletion.
Overwrites, multiple changes at a revision and changes elsewhere are allowed. -/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvMutex
public import Proof.go_etcd_io.etcd.client.v3.EtcdModelKV

@[expose] public section
namespace Perennial.EtcdGrove.concurrency

open mvcc txn

/-- Puts can change the value, version, modification revision and lease,
but keep the creation revision. This works for arbitrary mixed batches. -/
private theorem same_create_step (k : GoString) (c r : w64) :
    ∀ (cs : List Change) (s : List EtcdKv), s.Pairwise etcdKvLess →
      Change.del k ∉ cs → ((findKey k s).map EtcdKv.createRev = some c) →
      (findKey k (applyChanges r s cs)).map EtcdKv.createRev = some c
  | [], _, _, _, h => h
  | ch :: cs, s, hs, hd, h => by
    rw [applyChanges_cons]
    apply same_create_step k c r cs _ (applyChange_sorted hs r ch)
      (fun h => hd (List.mem_cons_of_mem _ h))
    cases ch with
    | del k' =>
      have hn : k' ≠ k := by intro he; subst k'; exact hd List.mem_cons_self
      simp only [applyChange, findKey_filter_ne, ite_eq_right hn]
      exact h
    | put k' val l =>
      by_cases he : k' = k
      · subst k'
        obtain ⟨v, hv, -, -, hcr, -⟩ := findKey_putKv_self hs r k val l
        simp [applyChange, hv, hcr, h]
      · simp only [applyChange, findKey_putKv_other hs r k k' val l he]
        exact h

def noKeyDelete (k : GoString) (a b : Nat) (L : Log) : Prop :=
  ∀ i cs, a < i → i ≤ b → L[i]? = some cs → Change.del k ∉ cs

theorem same_create_until (k : GoString) (c : w64) (L : Log) (a b : Nat) (hle : a ≤ b)
    (hb : b < L.length) (ha : HasKeyAt k c (stateAt L a)) (hd : noKeyDelete k a b L) :
    HasKeyAt k c (stateAt L b) := by
  have hfind : (findKey k (stateAt L b)).map EtcdKv.createRev = some c := by
    obtain ⟨v, hv, hk, hc⟩ := ha
    have h := findKey_of_mem_sorted (stateAt_sorted L a) hv
    rw [hk] at h
    induction b with
    | zero =>
      obtain rfl : a = 0 := by omega
      simp [h, hc]
    | succ i ih =>
      by_cases he : a = i + 1
      · subst a; simp [h, hc]
      rw [stateAt_succ L i hb]
      apply same_create_step k c _ _ _ (stateAt_sorted _ _)
        (hd (i + 1) _ (by omega) (Nat.le_refl _) (List.getElem?_eq_getElem hb))
      exact ih (by omega) (by omega) (fun j cs hj hji => hd j cs hj (by omega))
  obtain ⟨v, hv, hc⟩ := Option.map_eq_some_iff.mp hfind
  exact ⟨v, List.mem_of_find?_eq_some hv, findKey_key hv, hc⟩
