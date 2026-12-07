/-
Lean-first (no Rocq counterpart).

# The server's start KV state (split out of `Boot.lean`, 2026-12-06, kvscw-tw18)

As linkv's `Boot.lean` did: a new member's KV state is the KV model of its bootstrap log, conf changes
only, which change no KV state (`linkv.kvRaftOf_boot`). Heap-free and independent of txnwork's library
invariant (`Inv.lean`), so the drivers that need only this (k8s's `etcd3`, `cache`, `watch`) do not
import the invariant. (`linkv.kvRaftOf_boot` was `linkv/Boot.lean`'s until linkv was retired,
2026-10-22, `notes/decisions.md` D34.)
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBuild

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

namespace linkv

section pure
variable [GooseExts]

/-- A bootstrap log's entries change no KV state: they are conf changes. -/
theorem kvRaftOf_boot (c₀ : w64) (ch : apply.Chain) (log₀ : mvcc.Log)
    (ccOk : w32 → List w8 → Prop) (ps : List w64) (bootLog : List EntryM)
    (hb : srvBootLogOk ps bootLog) : kvRaftOf c₀ ch log₀ (bootEntries bootLog) = log₀ := by
  obtain ⟨-, -, he⟩ := hb
  unfold kvRaftOf kvRaftSt bootEntries
  rw [List.foldl_map]
  suffices h : ∀ (l : List EntryM), (∀ e ∈ l, e.Type' = W32 1) →
      l.foldl (fun s e => kvEntrySt c₀ ch s (EntryModel.ofM e)) (log₀, []) = (log₀, []) by
    rw [h]
    intro e hm
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
    exact (he k _ (List.getElem?_eq_getElem hk)).2.2.1
  intro l
  induction l with
  | nil => intro _; rfl
  | cons e l ih =>
    intro hl
    rw [List.foldl_cons]
    have ht : e.Type' = W32 1 := hl e (List.mem_cons_self ..)
    have : kvEntrySt c₀ ch (log₀, []) (EntryModel.ofM e) = (log₀, []) := by
      unfold kvEntrySt kvEntry kvTable
      simp only [EntryModel.ofM, ht]
      rfl
    rw [this]
    exact ih (fun e' h' => hl e' (List.mem_cons_of_mem _ h'))

end pure

end linkv

end EtcdGrove
end Perennial
