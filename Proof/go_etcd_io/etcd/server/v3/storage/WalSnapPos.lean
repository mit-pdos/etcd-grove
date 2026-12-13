/- Lean-first (no Rocq counterpart).

**Every snapshot record of the WAL's history is above index 0** (`SnapPos`; I-W; ledger 2026-12-12, "SnapPos in the raft
durability invariant's history row" and "SnapPos carried at rest by `walFilesFactsC`"). The server never saves a
snapshot record at index 0 (fork pin `8b012706e4ed`): a received snapshot is not empty (`raft.go:267`,
`!raft.IsEmptySnap`), the apply thread's own is past the snapshot index (`server.go:2169`, `storage.go:246-247`), and the
catch-up's record is at `ci ≥ 1` (`bootstrap.go:785`, `:826`). `wal.Create`'s index-0 record is a header record, not an
operation of the history (`hdrDs`, `WalEncRecs.lean:71`). With it, a WAL whose history wrote a record is not one that
`Unsaved` calls unsaved (`unsaved.go:36-94`).

Prefix-closed, so a crash, which keeps a prefix of the history, keeps it.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.WalLinkPure

@[expose] public section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.raft.v3

section snapPos
variable [GooseExts]

/-- **Every snapshot record of the history `Hs` is above index 0** (I-W; see the module's docstring). -/
def SnapPos (Hs : WalHist) : Prop :=
  ∀ (m : SnapshotMetadataM) (al : Bool), WalOpG.snap m al ∈ Hs → 0 < uint.nat m.Index'

theorem SnapPos_nil : SnapPos [] := by
  intro m al h; simp at h

theorem SnapPos_append {A B : WalHist} : SnapPos (A ++ B) ↔ SnapPos A ∧ SnapPos B := by
  unfold SnapPos
  constructor
  · intro h
    exact ⟨fun m al hm => h m al (List.mem_append_left _ hm), fun m al hm => h m al (List.mem_append_right _ hm)⟩
  · intro ⟨hA, hB⟩ m al hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hA m al hm
    · exact hB m al hm

/-- A prefix keeps it (a crash keeps a prefix of the history). -/
theorem SnapPos_prefix {A B : WalHist} (h : A <+: B) (hB : SnapPos B) : SnapPos A := by
  obtain ⟨C, rfl⟩ := h
  exact (SnapPos_append.1 hB).1

theorem SnapPos_take {Hs : WalHist} (n : Nat) (h : SnapPos Hs) : SnapPos (Hs.take n) :=
  SnapPos_prefix (List.take_prefix n Hs) h

theorem SnapPos_drop {Hs : WalHist} (n : Nat) (h : SnapPos Hs) : SnapPos (Hs.drop n) := by
  have := h
  rw [← List.take_append_drop n Hs] at this
  exact (SnapPos_append.1 this).2

/-- A `Save` appends no snapshot record. -/
theorem SnapPos_snoc_save {Hs : WalHist} (h : HardStateM) (es : List EntryM) (hp : SnapPos Hs) :
    SnapPos (Hs ++ [WalOpG.save h es]) := by
  refine SnapPos_append.2 ⟨hp, ?_⟩
  intro m al hm; simp at hm

/-- A drop record is not a snapshot record. -/
theorem SnapPos_snoc_drop {Hs : WalHist} (h : HardStateM) (hp : SnapPos Hs) :
    SnapPos (Hs ++ [WalOpG.drop h]) := by
  refine SnapPos_append.2 ⟨hp, ?_⟩
  intro m al hm; simp at hm

/-- A snapshot record above index 0. -/
theorem SnapPos_snoc_snap {Hs : WalHist} (m : SnapshotMetadataM) (al : Bool) (hm : 0 < uint.nat m.Index')
    (hp : SnapPos Hs) : SnapPos (Hs ++ [WalOpG.snap m al]) := by
  refine SnapPos_append.2 ⟨hp, ?_⟩
  intro m' al' hm'
  simp only [List.mem_singleton, WalOpG.snap.injEq] at hm'
  obtain ⟨rfl, -⟩ := hm'
  exact hm

/-- The restart's drop record keeps it. -/
theorem SnapPos_restartHist {Hs : WalHist} (h : SnapPos Hs) : SnapPos (walRestartHist Hs) := by
  unfold walRestartHist
  split
  · exact SnapPos_snoc_drop _ h
  · exact h

/-- And the history before the drop record has it when the restart's does (its prefix). -/
theorem SnapPos_of_restartHist {Hs : WalHist} (h : SnapPos (walRestartHist Hs)) : SnapPos Hs := by
  unfold walRestartHist at h
  split at h
  · exact (SnapPos_append.1 h).1
  · exact h

/-- Mapping the entries changes no snapshot record. -/
theorem SnapPos_mapE (f : EntryM → EntryM) {Hs : WalHist} : SnapPos (Hs.map (walOpMapE f)) ↔ SnapPos Hs := by
  unfold SnapPos
  constructor
  · intro h m al hm
    exact h m al (List.mem_map.2 ⟨_, hm, rfl⟩)
  · intro h m al hm
    obtain ⟨o, ho, he⟩ := List.mem_map.1 hm
    cases o with
    | save _ _ => simp [walOpMapE] at he
    | drop _ => simp [walOpMapE] at he
    | snap m' al' =>
      simp only [walOpMapE, WalOpG.snap.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact h _ _ ho

end snapPos

end EtcdGrove
end Perennial
