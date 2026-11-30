/- Lean-first (no Rocq counterpart).

# `RecordSnapshotDrop`'s pure facts (R3-38; `WAL__RecordSnapshotDrop.lean`)

As `SnapPure.lean` for `SaveSnapshot`: `RecordSnapshotDrop` commits `drop hs` on the handle
(`walTail_append`), encodes the `SnapDropType` record and syncs. `WalHS.split_drop` (the quiescent handle's
stream split and CRC after the encode), `drop_guard` (the encode's guard); the index facts are unchanged
(`walLastIdx_drop`, `walMaxSnapIdx_drop`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.HandleAppend

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open WalEnc

section pure
variable [GooseExts]

theorem snapDropType_ne_crcType : snapDropType ≠ crcType := by decide

/-- The drop record the encoder writes after the chain's CRC `c`. -/
def dropRec (Mr : WalMarshal) (c : w32) (hs : HardStateM) : WalRec :=
  ⟨snapDropType, hash.crc32.crc32c c (Mr.encDrop hs), Mr.encDrop hs⟩

theorem tailRecs_drop (Mr : WalMarshal) (h : WalHS) (hs : HardStateM)
    (hc : ∀ b ∈ h.cuts, b ≤ h.H.length) (hr : h.rest = 0) :
    tailRecs Mr (h.H ++ [WalOpG.drop hs]) h.md h.cuts =
      tailRecs Mr h.H h.md h.cuts ++ [dropRec Mr (h.crc Mr) hs] := by
  rw [tailRecs_snoc Mr h.H h.md h.cuts _ hc]
  have : h.crc Mr = chainEnd walCodec 0#32 (allRecs Mr h.H h.md h.cuts) := by
    unfold WalHS.crc; rw [hr, Nat.sub_zero, List.take_length]
  rw [this]
  rfl

theorem allRecs_drop (Mr : WalMarshal) (h : WalHS) (hs : HardStateM)
    (hc : ∀ b ∈ h.cuts, b ≤ h.H.length) (hr : h.rest = 0) :
    allRecs Mr (h.H ++ [WalOpG.drop hs]) h.md h.cuts =
      allRecs Mr h.H h.md h.cuts ++ [dropRec Mr (h.crc Mr) hs] := by
  rw [allRecs_snoc Mr h.H h.md h.cuts _ hc]
  have : h.crc Mr = chainEnd walCodec 0#32 (allRecs Mr h.H h.md h.cuts) := by
    unfold WalHS.crc; rw [hr, Nat.sub_zero, List.take_length]
  rw [this]
  rfl

/-- **The quiescent handle after the drop record's encode** (see the file header). -/
theorem WalHS.split_drop (Mr : WalMarshal) (h : WalHS) (hs : HardStateM)
    (hc : ∀ b ∈ h.cuts, b ≤ h.H.length) (hsp : h.Split Mr) (hr : h.rest = 0)
    (out' pend' : List w8) (sz' : Nat) (snapi' enti' : w64)
    (he : out' ++ pend' = h.out ++ h.pend ++ frame (walRecEnc (dropRec Mr (h.crc Mr) hs))) :
    WalHS.Split Mr { h with H := h.H ++ [WalOpG.drop hs], out := out', pend := pend', sz := sz', snapi := snapi', enti := enti' } ∧
    WalHS.crc Mr { h with H := h.H ++ [WalOpG.drop hs], out := out', pend := pend', sz := sz', snapi := snapi', enti := enti' } = hash.crc32.crc32c (h.crc Mr) (Mr.encDrop hs) := by
  have hE : h.encRecs Mr = tailRecs Mr h.H h.md h.cuts := by
    unfold WalHS.encRecs; rw [hr, Nat.sub_zero, List.take_length]
  have hE' : WalHS.encRecs Mr { h with H := h.H ++ [WalOpG.drop hs], out := out', pend := pend', sz := sz', snapi := snapi', enti := enti' } =
      tailRecs Mr h.H h.md h.cuts ++ [dropRec Mr (h.crc Mr) hs] := by
    unfold WalHS.encRecs; simp only; rw [hr, Nat.sub_zero, List.take_length, tailRecs_drop Mr h hs hc hr]
  obtain ⟨h1, h2, -⟩ := hsp
  rw [hE] at h1 h2
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hE', recFrames_append]
    simp only
    rw [List.take_append_of_le_length h2, List.append_assoc, he]
    have : recFrames walCodec [dropRec Mr (h.crc Mr) hs] = frame (walRecEnc (dropRec Mr (h.crc Mr) hs)) := by
      simp [recFrames, frames]; rfl
    rw [this]
    conv => rhs; rw [← h1]
    simp only [List.append_assoc]
  · rw [hE', recFrames_append, List.length_append]; simp only; omega
  · simp only; rw [hr]; exact Nat.zero_le _
  · have this0 : chainEnd walCodec 0#32 (allRecs Mr h.H h.md h.cuts) = h.crc Mr := by
      unfold WalHS.crc; rw [hr, Nat.sub_zero, List.take_length]
    have key : WalHS.crc Mr { h with H := h.H ++ [WalOpG.drop hs], out := out', pend := pend', sz := sz', snapi := snapi', enti := enti' } = chainEnd walCodec 0#32 (allRecs Mr (h.H ++ [WalOpG.drop hs]) h.md h.cuts) := by
      unfold WalHS.crc; simp only; rw [hr, Nat.sub_zero, List.take_length]
    rw [key, allRecs_drop Mr h hs hc hr, chainEnd_append, this0]
    show crcNext walCodec (h.crc Mr) (dropRec Mr (h.crc Mr) hs) = _
    unfold crcNext
    rw [if_pos (show (dropRec Mr (h.crc Mr) hs).typ ≠ crcType from snapDropType_ne_crcType)]
    rfl

/-- **The encode's guard**: everything the encoder holds, then the drop record's frame, is the new tail's
stream past `o0`. -/
theorem drop_guard (Mr : WalMarshal) (h : WalHS) (hs : HardStateM)
    (hc : ∀ b ∈ h.cuts, b ≤ h.H.length) (hsp : h.Split Mr) (hr : h.rest = 0) :
    h.out ++ h.pend ++ frame (walRecEnc (dropRec Mr (h.crc Mr) hs)) =
      (tailStream Mr (h.H ++ [WalOpG.drop hs]) h.md h.cuts).drop h.o0 := by
  have hE : h.encRecs Mr = tailRecs Mr h.H h.md h.cuts := by
    unfold WalHS.encRecs; rw [hr, Nat.sub_zero, List.take_length]
  obtain ⟨h1, h2, -⟩ := hsp
  rw [hE] at h1 h2
  rw [tailStream_recs, tailRecs_drop Mr h hs hc hr, recFrames_append, List.drop_append_of_le_length h2]
  have : recFrames walCodec [dropRec Mr (h.crc Mr) hs] = frame (walRecEnc (dropRec Mr (h.crc Mr) hs)) := by
    simp [recFrames, frames]; rfl
  rw [this]
  have hl : ((recFrames walCodec (tailRecs Mr h.H h.md h.cuts)).take h.o0).length = h.o0 := by
    rw [List.length_take]; omega
  conv => rhs; rw [← h1]
  rw [List.append_assoc, List.append_assoc, List.drop_left' hl, List.append_assoc]

/-- **A drop record leaves the index facts** (`RecordSnapshotDrop` changes neither `w.enti` nor `w.snapi`). -/
theorem walLastIdx_drop (H : WalHist) (hs : HardStateM) :
    walLastIdx (H ++ [WalOpG.drop hs]) = walLastIdx H := by
  simp only [walLastIdx, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem walMaxSnapIdx_drop (H : WalHist) (hs : HardStateM) :
    walMaxSnapIdx (H ++ [WalOpG.drop hs]) = walMaxSnapIdx H := by
  simp [walMaxSnapIdx, List.foldl_append]

/-- **A drop record's operation has no maximal index.** -/
theorem dropOp_noMax (hs : HardStateM) : ¬ walHasMaxIdx [(WalOpG.drop hs : WalOpG WalEnt).toM] := by
  rintro ⟨o, ho, hm⟩
  simp only [List.mem_singleton] at ho
  subst ho
  exact hm

theorem walLastHS_drop (H : WalHist) (hs : HardStateM) : walLastHS (H ++ [WalOpG.drop hs]) = walLastHS H := by
  simp [walLastHS, List.foldl_append]

end pure

end WalFs
end EtcdGrove
end Perennial

end
