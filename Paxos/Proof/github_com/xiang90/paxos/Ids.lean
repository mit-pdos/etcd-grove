/-
The deployment's shape, as the protocol proof sees it (notes/paxos-plain-plan.md §5, items 1-2, and
§8): the numbers of acceptors `nA`, learners `nL` and clients `nC`, and the agents' ids.

paxos names its agents by integer ids (`netcluster.go`): acceptors `1 .. nA` (`acceptorIds`),
proposers `1001 + c` (`netProposerId`), learners `2001 + j` (`netLearnerId`), client boxes
`3001 + c` (`netBoxId`), for `c < nC`, `j < nL`. The code's bounds (`nA, nL, nC ≤ 1000`, `1 ≤ nA`)
keep the four ranges disjoint; the driver also requires `1 ≤ nC` (`paxosnet.WellFormed`).

A class rather than an explicit parameter (as swiftpaxos's `SwCounts`, rabia's `RabiaNs`): the
invariant (`PaxosOK`, `msgOK`, `paxosInv`) and every predicate built on it mention the ids, so
their statements are unchanged; the deployment's proof provides the instance from its deployment.

Quorums: a majority of the acceptors is any duplicate-free list of acceptor ids of length at
least `maj = nA / 2 + 1` (the proposer's and the learner's `majority()`, `len/2 + 1` of their
`nA`-entry maps); two quorums intersect (`quorum_inter`).
-/
module

public import Perennial.Std.Word.Automation
public import Perennial.Std.Word.Properties

@[expose] public section

noncomputable section

namespace Perennial

namespace github_com.xiang90.paxos

/-- The deployment's numbers of acceptors, learners and clients, within the code's bounds. -/
class PaxosNs where
  nA : Nat
  nL : Nat
  nC : Nat
  nA_pos : 1 ≤ nA
  nA_le : nA ≤ 1000
  nL_le : nL ≤ 1000
  nC_pos : 1 ≤ nC
  nC_le : nC ≤ 1000

/-- The ids `b, b + 1, ..., b + n - 1`. -/
def idRange (b n : Nat) : List w64 := (List.range n).map fun i : Nat => W64 ((b + i : Nat) : Int)

theorem uint_nat_W64_nat (k : Nat) (h : k < 2 ^ 64) : uint.nat (W64 ((k : Nat) : Int)) = k := by
  word

theorem mem_idRange {b n : Nat} (hb : b + n < 2 ^ 64) (x : w64) :
    x ∈ idRange b n ↔ b ≤ uint.nat x ∧ uint.nat x < b + n := by
  simp only [idRange, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [uint_nat_W64_nat _ (by omega)]
    omega
  · intro h
    refine ⟨uint.nat x - b, by omega, ?_⟩
    rw [show b + (uint.nat x - b) = uint.nat x by omega]
    exact w64_to_nat_id x

theorem idRange_nodup {b n : Nat} (hb : b + n < 2 ^ 64) : (idRange b n).Nodup := by
  unfold idRange List.Nodup
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro i j hi hj hij h
  apply hij
  simp only [List.mem_range] at hi hj
  have := congrArg (fun x : w64 => uint.nat x) h
  rw [uint_nat_W64_nat _ (by omega), uint_nat_W64_nat _ (by omega)] at this
  omega

theorem idRange_length (b n : Nat) : (idRange b n).length = n := by
  simp [idRange]

theorem idRange_take (b n k : Nat) (h : k ≤ n) : (idRange b n).take k = idRange b k := by
  simp only [idRange, ← List.map_take, List.take_range, Nat.min_eq_left h]

theorem idRange_succ (b k : Nat) :
    idRange b (k + 1) = idRange b k ++ [W64 ((b + k : Nat) : Int)] := by
  simp [idRange, List.range_succ]

theorem idRange_getElem? (b n i : Nat) (h : i < n) :
    (idRange b n)[i]? = some (W64 ((b + i : Nat) : Int)) := by
  simp [idRange, List.getElem?_range h]

variable [PaxosNs]

/-- The number of acceptors, learners, clients (the instance's). -/
abbrev nA : Nat := PaxosNs.nA
abbrev nL : Nat := PaxosNs.nL
abbrev nC : Nat := PaxosNs.nC

/-- Acceptor ids (`acceptorIds(nA)`: `1 .. nA`). -/
def accIds : List w64 := idRange 1 nA
/-- Proposer ids (`netProposerId c = 1001 + c`, `c < nC`). -/
def propIds : List w64 := idRange 1001 nC
/-- Learner ids (`learnerIds(nL)`: `netLearnerId j = 2001 + j`, `j < nL`). -/
def lrnIds : List w64 := idRange 2001 nL
/-- Client boxes (`netBoxId c = 3001 + c`, `c < nC`). -/
def boxIds : List w64 := idRange 3001 nC

/-- A majority of the acceptors (`majority()`: `len(acceptors)/2 + 1`, the map's `nA` entries). -/
def maj : Nat := nA / 2 + 1

theorem nA_bounds : 1 ≤ nA ∧ nA ≤ 1000 := ⟨PaxosNs.nA_pos, PaxosNs.nA_le⟩
theorem nL_bound : nL ≤ 1000 := PaxosNs.nL_le
theorem nC_bounds : 1 ≤ nC ∧ nC ≤ 1000 := ⟨PaxosNs.nC_pos, PaxosNs.nC_le⟩

theorem maj_le : maj ≤ nA := by have := nA_bounds; unfold maj; omega
theorem maj_pos : 1 ≤ maj := by unfold maj; omega
theorem maj_twice : nA < 2 * maj := by unfold maj; omega

theorem mem_accIds (x : w64) : x ∈ accIds ↔ 1 ≤ uint.nat x ∧ uint.nat x ≤ nA := by
  have := nA_bounds
  rw [accIds, mem_idRange (by omega)]; omega

theorem mem_propIds (x : w64) : x ∈ propIds ↔ 1001 ≤ uint.nat x ∧ uint.nat x < 1001 + nC := by
  have := nC_bounds
  rw [propIds, mem_idRange (by omega)]

theorem mem_lrnIds (x : w64) : x ∈ lrnIds ↔ 2001 ≤ uint.nat x ∧ uint.nat x < 2001 + nL := by
  have := nL_bound
  rw [lrnIds, mem_idRange (by omega)]

theorem mem_boxIds (x : w64) : x ∈ boxIds ↔ 3001 ≤ uint.nat x ∧ uint.nat x < 3001 + nC := by
  have := nC_bounds
  rw [boxIds, mem_idRange (by omega)]

theorem accIds_nodup : (accIds : List w64).Nodup := by
  have := nA_bounds; exact idRange_nodup (by omega)
theorem propIds_nodup : (propIds : List w64).Nodup := by
  have := nC_bounds; exact idRange_nodup (by omega)
theorem lrnIds_nodup : (lrnIds : List w64).Nodup := by
  have := nL_bound; exact idRange_nodup (by omega)
theorem boxIds_nodup : (boxIds : List w64).Nodup := by
  have := nC_bounds; exact idRange_nodup (by omega)

theorem accIds_length : (accIds : List w64).length = nA := idRange_length _ _
theorem lrnIds_length : (lrnIds : List w64).length = nL := idRange_length _ _

theorem prop_not_acc {x : w64} (h : x ∈ propIds) : x ∉ accIds := by
  have := nA_bounds; rw [mem_propIds] at h; rw [mem_accIds]; omega
theorem lrn_not_acc {x : w64} (h : x ∈ lrnIds) : x ∉ accIds := by
  have := nA_bounds; rw [mem_lrnIds] at h; rw [mem_accIds]; omega
theorem lrn_not_prop {x : w64} (h : x ∈ lrnIds) : x ∉ propIds := by
  have := nC_bounds; rw [mem_lrnIds] at h; rw [mem_propIds]; omega
theorem box_not_acc {x : w64} (h : x ∈ boxIds) : x ∉ accIds := by
  have := nA_bounds; rw [mem_boxIds] at h; rw [mem_accIds]; omega
theorem box_not_prop {x : w64} (h : x ∈ boxIds) : x ∉ propIds := by
  have := nC_bounds; rw [mem_boxIds] at h; rw [mem_propIds]; omega
theorem box_not_lrn {x : w64} (h : x ∈ boxIds) : x ∉ lrnIds := by
  have := nL_bound; rw [mem_boxIds] at h; rw [mem_lrnIds]; omega

/-- Client `c`'s proposer id (`netProposerId(c)`). -/
theorem prop_id_mem (c : w64) (hc : uint.nat c < nC) : W64 1001 + c ∈ propIds := by
  have := nC_bounds; rw [mem_propIds]; word

/-- Client `c`'s box id (`netBoxId(c)`). -/
theorem box_id_mem (c : w64) (hc : uint.nat c < nC) : W64 3001 + c ∈ boxIds := by
  have := nC_bounds; rw [mem_boxIds]; word

/-- Learner `j`'s id (`netLearnerId(j)`). -/
theorem lrn_id_mem (j : w64) (hj : uint.nat j < nL) : W64 2001 + j ∈ lrnIds := by
  have := nL_bound; rw [mem_lrnIds]; word

/-- The clients' indices `0 .. nC - 1` (Go's `c uint64`): client `c` holds proposer `1001 + c`
and box `3001 + c`. -/
def cliIds : List w64 := idRange 0 nC

theorem mem_cliIds (c : w64) : c ∈ cliIds ↔ uint.nat c < nC := by
  have := nC_bounds
  rw [cliIds, mem_idRange (by omega)]; omega

theorem cliIds_nodup : (cliIds : List w64).Nodup := by
  have := nC_bounds; exact idRange_nodup (by omega)

theorem cliIds_map_nodup (k : w64) : (cliIds.map (k + ·)).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  exact List.Pairwise.imp (fun {a b} (hab : a ≠ b) (h : k + a = k + b) => hab (by word)) cliIds_nodup

/-! ## Quorums -/

/-- `Q` is a majority of the acceptors: distinct acceptor ids, at least `maj` of them. -/
def isQuorum (Q : List w64) : Prop := Q.Nodup ∧ (∀ a ∈ Q, a ∈ accIds) ∧ maj ≤ Q.length

theorem nodup_acc_length_le {L : List w64} (hnd : L.Nodup) (h : ∀ a ∈ L, a ∈ accIds) :
    L.length ≤ nA := by
  rw [← accIds_length]
  exact List.Nodup.length_le_of_subset hnd h

/-- Two quorums intersect. -/
theorem quorum_inter {Q1 Q2 : List w64} (h1 : isQuorum Q1) (h2 : isQuorum Q2) :
    ∃ x, x ∈ Q1 ∧ x ∈ Q2 := by
  obtain ⟨n1, r1, l1⟩ := h1
  obtain ⟨n2, r2, l2⟩ := h2
  refine Classical.byContradiction fun hne => ?_
  have hnd : (Q1 ++ Q2).Nodup := by
    rw [List.nodup_append]
    exact ⟨n1, n2, fun a ha b hb hab => hne ⟨a, ha, hab ▸ hb⟩⟩
  have hl := nodup_acc_length_le hnd (by
    intro a ha; rcases List.mem_append.mp ha with h | h
    · exact r1 a h
    · exact r2 a h)
  have := maj_twice
  simp only [List.length_append] at hl
  omega

theorem quorum_nonempty {Q : List w64} (h : isQuorum Q) : ∃ a, a ∈ Q := by
  obtain ⟨_, _, hl⟩ := h
  have := maj_pos
  match Q, hl with
  | a :: _, _ => exact ⟨a, List.mem_cons_self⟩

/-- `majority()` of a map with the `nA` acceptors' entries: `nA / 2 + 1`, as Go computes it. -/
theorem sdiv_maj : BitVec.sdiv (W64 ((nA : Nat) : Int)) (W64 2) + W64 1 = W64 ((maj : Nat) : Int) := by
  have := nA_bounds
  unfold maj
  word

end github_com.xiang90.paxos

end Perennial
