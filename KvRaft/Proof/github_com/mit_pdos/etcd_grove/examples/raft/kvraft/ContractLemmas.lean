/-
Lean-first (no Rocq counterpart).

# The contract mode's first write of a split `Ready` (#64, `examples/raft/kvraft/nodecontract.go`)

`entriesHS M prevCommit` is `entriesHardState(m, prevCommit)`'s result on the image `M`: `M`'s term and
vote, and the commit `prevCommit` raised to `M`'s snapshot index and log start and capped at `M`'s own
commit (`entriesCommit`: `min (max prevCommit (max snapIdx prev)) M.hs.Commit'`, in the code's order).
`persistEntries` writes the image with that hard state, `imgSetHardState M (entriesHS M prevCommit)`
(`entriesImg`). What `persist`'s proof needs of the image written, for it:

* `entriesImg_ok`: it is a file `openStorage` accepts (`KdFileOk`), if `M` is;
* `entriesImg_holds`: it holds every durable state `M` holds (the term and vote unchanged, the commit
  lowered but still at or above the log's start and the stored snapshot's index, which raft's
  `StorageHolds` allows since #64);
* `entriesImg_commit_le`: its commit is at most `M`'s (`kdDmuInv`'s file-commit bound).
-/
module

public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kvraft

open go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- `entriesHardState`'s commit on the image `M` (see the file header): `prevCommit`, raised to the
snapshot's index, then to the log's start, then capped at `M`'s commit. -/
def entriesCommit (M : StorFile) (prevCommit : w64) : w64 :=
  let c1 := if uint.Z prevCommit < uint.Z M.snap.Metadata'.Index' then M.snap.Metadata'.Index'
    else prevCommit
  let c2 := if uint.Z c1 < uint.Z M.prev then M.prev else c1
  if uint.Z M.hs.Commit' < uint.Z c2 then M.hs.Commit' else c2

/-- **`entriesHardState(m, prevCommit)`'s hard state** on the image `M`: `M`'s term and vote, and
`entriesCommit`. -/
def entriesHS (M : StorFile) (prevCommit : w64) : HardStateM :=
  HardStateM.mk M.hs.Term' M.hs.Vote' (entriesCommit M prevCommit)

/-- The image `persistEntries` writes. -/
abbrev entriesImg (M : StorFile) (prevCommit : w64) : StorFile :=
  imgSetHardState M (entriesHS M prevCommit)

/-- The commit is at most `M`'s, and at least the log's start and anything below `M`'s commit that
`prevCommit` was raised to. -/
theorem entriesCommit_bounds (M : StorFile) (pc : w64) :
    uint.Z (entriesCommit M pc) ≤ uint.Z M.hs.Commit' ∧
    (uint.Z M.prev ≤ uint.Z M.hs.Commit' → uint.Z M.prev ≤ uint.Z (entriesCommit M pc)) ∧
    (uint.Z M.snap.Metadata'.Index' ≤ uint.Z M.hs.Commit' →
      uint.Z M.snap.Metadata'.Index' ≤ uint.Z (entriesCommit M pc)) := by
  simp only [entriesCommit]
  generalize hc1 : (if uint.Z pc < uint.Z M.snap.Metadata'.Index' then M.snap.Metadata'.Index'
    else pc) = c1
  have h1 : uint.Z M.snap.Metadata'.Index' ≤ uint.Z c1 := by subst hc1; split <;> omega
  generalize hc2 : (if uint.Z c1 < uint.Z M.prev then M.prev else c1) = c2
  have h2 : uint.Z c1 ≤ uint.Z c2 ∧ uint.Z M.prev ≤ uint.Z c2 := by subst hc2; split <;> omega
  split <;> refine ⟨?_, ?_, ?_⟩ <;> intros <;> omega

theorem entriesImg_commit_le (M : StorFile) (pc : w64) :
    uint.nat (entriesImg M pc).hs.Commit' ≤ uint.nat M.hs.Commit' := by
  have := (entriesCommit_bounds M pc).1
  simp only [entriesImg, imgSetHardState, entriesHS]
  word

theorem entriesImg_ok (M : StorFile) (pc : w64) (Hok : KdFileOk M) :
    KdFileOk (entriesImg M pc) := by
  obtain ⟨Hw, Hp61, Hlen, Hidx, Hps, Hsl, Hpc, Hcl, Htie⟩ := Hok
  obtain ⟨Hc1, Hc2, -⟩ := entriesCommit_bounds M pc
  have Hc2 := Hc2 Hpc
  refine ⟨Hw, Hp61, Hlen, Hidx, Hps, Hsl, ?_, ?_, Htie⟩
  · simp only [entriesImg, imgSetHardState, entriesHS]; exact Hc2
  · simp only [entriesImg, imgSetHardState, entriesHS]; word

theorem entriesImg_holds (M : StorFile) (pc : w64) (S : RaftState)
    (Hh : StorageHolds S (kdContents (some M))) :
    StorageHolds S (kdContents (some (entriesImg M pc))) := by
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := Hh
  obtain ⟨Hc1, Hc2, Hc3⟩ := entriesCommit_bounds M pc
  simp only [kdContents, entriesImg, imgSetHardState, entriesHS, StorContents.b,
    StorContents.commit] at H1 H2 H3 H4 H5 H6 H7 H8 H9 ⊢
  have Hc2 := Hc2 (by word)
  have Hb' : uint.nat M.prev ≤ uint.nat (entriesCommit M pc) := by word
  have Hc' : uint.nat (entriesCommit M pc) ≤ uint.nat S.commit := by word
  refine ⟨H1, H2, H3, H4, H5, Hb', Hc', ?_, H9⟩
  intro sv hsv
  by_cases h0 : M.snap.Metadata'.Index' = W64 0
  · simp [h0] at hsv
  · simp only [h0, ↓reduceIte, Option.some.injEq] at hsv
    subst hsv
    obtain ⟨Hb, Hs⟩ := H8 M.snap (by rw [ite_eq_right h0])
    have Hs' := Hc3 (by word)
    simp only [StorContents.b, StorContents.commit]
    exact ⟨Hb, by word⟩

end pure

end kvraft
end EtcdGrove
end Perennial
