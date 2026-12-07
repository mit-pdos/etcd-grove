/- Lean-first (no Rocq counterpart).

# The cache workload's orchestrator share (#84, cachelin step 6b)

`cacheShare addrs ns nops`: what the start hands the cache workload's orchestrator (`RunCache`,
`examples/etcd/dist/client/watch.go`), at the global ghost state. kv-style (`kvOrchPre`'s, at the cache's store of the
writers' inputs, `kvRG cacheG (kvSysT Γ.kv (cacheT γkm.ch)) kvEop`, `CacheStore.lean`): the cluster's view `Γ` (auth off) and its members at the endpoints `addrs`, the KV's
change list's lower bound at the boot (`[[]]`), the slot map of the remote library over the writers' inputs, the cache's
pending-writes invariant `pendCtxH` (`PendH.lean`: remote's `pendBody` with the reader registry and the plan)
with lintest's `libState` at the model's start, the slots' invariant with a token per call slot `(c, j)`,
`c < 2 · len(ns)` (writers and readers), `j < nops` (`cacheSlots`), and each writer machine's address serving the
store, with its call budget (`nops · readTries`). The names `γkm` are the cache adapter's (`client.KMNames`):
`PendH` reads only `γkm.kv` (the cluster's KV, `Γ.kv`) and `γkm.ch` (the change list).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.PendH
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Node

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork EtcdGrove.etcd_txnlin

/-! ## The call slots (pure) -/

/-- **The call slots** of `n` clients of `m` calls each: `(c, j)` for `c < n`, `j < m`. -/
def cacheSlots (n m : Nat) : List (Nat × Nat) :=
  (List.range (n * m)).map (fun i => (i / m, i % m))

theorem cacheSlots_nodup (n m : Nat) : (cacheSlots n m).Nodup := by
  unfold cacheSlots
  refine List.nodup_map_of_injective (fun x y h => ?_) List.nodup_range
  simp only [Prod.mk.injEq] at h
  rw [← Nat.div_add_mod x m, ← Nat.div_add_mod y m, h.1, h.2]

theorem mem_cacheSlots {n m c j : Nat} : (c, j) ∈ cacheSlots n m ↔ c < n ∧ j < m := by
  unfold cacheSlots
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, he⟩
    have hi : i < n * m := List.mem_range.1 hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; rw [Nat.mul_zero] at hi; omega)
    exact ⟨(Nat.div_lt_iff_lt_mul hm).2 hi, Nat.mod_lt _ hm⟩
  · rintro ⟨hc, hj⟩
    refine ⟨c * m + j, List.mem_range.2 ?_, ?_⟩
    · have : (c + 1) * m ≤ n * m := Nat.mul_le_mul_right m hc
      rw [Nat.succ_mul] at this; omega
    · have hm : 0 < m := by omega
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hj, Nat.zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem cacheSlots_length (n m : Nat) : (cacheSlots n m).length = n * m := by
  simp [cacheSlots]

/-! ## The share (global) -/

section shares
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [GoGlobalContext]
variable [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF] [π : NetProtoGS] [ρ : RemoteGS]

/-- **The cache workload's orchestrator share** at the endpoints `addrs`, the writer machines `ns` and `nops`
operations per client (see the file header). -/
def cacheShare (addrs ns : List GoString) (nops : w64) : IProp GF :=
  iprop(∃ (Γ : DistView) (γkm : client.KMNames) (γ : PendHNames),
    ⌜Γ.auth = false ∧ γkm.kv = Γ.kv ∧ receiptBound GF ≤ 2 ^ 63⌝ ∗ membersAt (Gg := Gg) addrs Γ ∗
    monoListLbOwn γkm.ch ([[]] : List (List mvcc.Change)) ∗ mapCtx (Gg := Gg) (I := VIn cacheG) ∗
    pendCtxH (Gg := Gg) γkm γ ∗ pendLibH (Gg := Gg) γ tSeq.init ∗
    slotsCtx (Gg := Gg) γ (cacheSlots (2 * ns.length) (sint.nat nops)) ∗
    ([∗list] k ∈ cacheSlots (2 * ns.length) (sint.nat nops), slotTok (Gg := Gg) γ k.1 k.2) ∗
    [∗list] a ∈ ns, remoteAddr (Gg := Gg) (kvRG (GF := GF) cacheG (kvSysT (Gg := Gg) γkm.kv (cacheT γkm.ch)) kvEop) a ∗
      budUnits (Gg := Gg) a (sint.nat nops * readTries))

end shares

end etcd_dist_client
end EtcdGrove
end Perennial
