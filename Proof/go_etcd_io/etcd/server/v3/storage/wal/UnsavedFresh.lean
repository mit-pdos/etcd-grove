/- Lean-first (no Rocq counterpart).

# A fresh WAL as `wal.Unsaved` reads it (pure; hNS H7, N1's option (c) pieces)

The pure facts `Unsaved`'s `(true, nil)` on a WAL `Create` wrote and no `Save` touched rests on
(`notes/n3/h7-specs.md` §N1, proof plan; ledger "hNS H7 N1 rev. 6"): with an empty history (`d.H = []`)
the layout has no cut (`fresh_cuts_nil`: every cut is a position past the history's start, `cutPos`), so
one segment, sequence 0 (`fresh_one_seg`, `fresh_seq0`), which `isValidSeq` accepts (`walSeqOk_single`);
with its tail zeroed (`TailZeros`, F-Z, what the clean token gives at the pin: `walTailsRes_cleanLook`) and
exact, its stream written (`TailIdle`'s first two parts), its image is `Create`'s three records, then zeros (`fresh_img`), which the reader reads as those
three records then the end, `io.EOF`, or, when the zeros are fewer than a length word, a short length word,
`io.ErrUnexpectedEOF` (`fresh_decode`); and those records are ones `Unsaved` accepts (`fresh_unsAcc`).

Not here: the first segment's name index (`Unsaved` also returns `false` on a nonzero index): `WalAbsD`'s
`nameBound` bounds it only from below, so nothing in the invariant says `Create`'s `0` (see the report of
this piece).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.UnsavedDefs
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.isValidSeq

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Fs WalEnc

section pure
variable [GooseExts]

/-- **`isValidSeq` accepts one name.** -/
theorem walSeqOk_single (s : w64) : walSeqOk 0 [s] = true := by
  simp [walSeqOk]

/-- An empty history as written is empty. -/
theorem histM_nil {d : WalDur} (hH : d.H = []) : histM d = [] := by
  have h : (histM d).length = 0 := by simp [histM, histN_length, hH]
  exact List.length_eq_zero_iff.1 h

/-- **An empty history has no cut.** -/
theorem fresh_cuts_nil {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (hab : WalAbsD C Mr d lay ents) (hH : d.H = []) : lay.cuts = [] := by
  cases hc : lay.cuts with
  | nil => rfl
  | cons b bs =>
    exfalso
    have hb : b ∈ lay.cuts := by rw [hc]; exact List.mem_cons_self ..
    have h1 := hab.cutPos b hb
    have h2 := cut_le_length (hab.cuts.1 b hb)
    rw [histM_nil hH] at h2
    simp only [List.length_nil] at h2
    omega

/-- **An empty history has one segment, the first** (sequence 0: nothing purged). -/
theorem fresh_one_seg {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (hab : WalAbsD C Mr d lay ents) (hH : d.H = []) : lay.first = 0 ∧ ∃ g, lay.segs = [g] := by
  have h3 := hab.cuts.2.2
  rw [fresh_cuts_nil hab hH] at h3
  have hne := hab.nonempty
  cases hs : lay.segs with
  | nil => exact absurd hs hne
  | cons g gs =>
    rw [hs] at h3
    simp only [List.length_cons, List.length_nil] at h3
    have hgs : gs.length = 0 := by omega
    exact ⟨by omega, g, by rw [List.length_eq_zero_iff.1 hgs]⟩

/-- **The one segment is named with sequence 0.** -/
theorem fresh_seq0 {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (hab : WalAbsD C Mr d lay ents) (hH : d.H = []) :
    ∃ g ix, lay.segs = [g] ∧ g.name = walFileName 0 ix := by
  obtain ⟨h0, g, hg⟩ := fresh_one_seg hab hH
  obtain ⟨ix, hix⟩ := hab.seqName 0 g (by rw [hg]; rfl)
  rw [h0] at hix
  exact ⟨g, ix, hg, hix⟩

/-- The one segment's stream is `Create`'s three records' frames. -/
theorem fresh_stream {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (hab : WalAbsD C Mr d lay ents) (hH : d.H = []) :
    segStream C Mr d lay.cuts lay.cuts.length = streamOf C Mr d.metadata [] := by
  rw [fresh_cuts_nil hab hH]
  simp [segStream, segRecs, histM_nil hH, segsOf, segsDs, segHdrDs, chainSegs, streamOf, recsOf]

/-- **The one segment's image: `Create`'s three records' frames, then zeros** (its tail idle and zeroed). -/
theorem fresh_img {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (hab : WalAbsD C Mr d lay ents) (hex : TailExact lay)
    (hwr : lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length) (hz : TailZeros lay) (hH : d.H = []) :
    ∃ g n, lay.segs = [g] ∧ segImg g = streamOf C Mr d.metadata [] ++ List.replicate n (0#8) := by
  obtain ⟨-, g, hg⟩ := fresh_one_seg hab hH
  have hl : lay.segs.getLast? = some g := by rw [hg]; rfl
  have hTL := hab.lastEx hex g hl
  have himg := tailLast_img hTL hwr
  have hz0 : lay.z0 ≤ lay.wr := hTL.2.2.2.2.2.1
  rw [fresh_stream hab hH] at himg hwr
  have hdrop := drop_eq_replicate_of_zeros (old := lay.old) (z := (streamOf C Mr d.metadata []).length)
    (fun b hb hlb => hz b (by omega) hlb)
  exact ⟨g, _, hg, by rw [himg, hdrop]⟩

/-- **The reader on `Create`'s three records' frames then `n` zeros**: the three records, then the end
(`io.EOF`), or a short length word (`io.ErrUnexpectedEOF`) when `0 < n < 8`. -/
theorem fresh_decode_img {C : WalCodec} (hC : C.Ok) (Mr : WalMarshal) (md : List w8) (n : Nat)
    (hfit : RecsFit C (recsOf C Mr md [])) :
    (walDecodeFiles C [streamOf C Mr md [] ++ List.replicate n (0#8)] 0#32).recs = recsOf C Mr md [] ∧
    ((walDecodeFiles C [streamOf C Mr md [] ++ List.replicate n (0#8)] 0#32).stop = .eof ∨
      (walDecodeFiles C [streamOf C Mr md [] ++ List.replicate n (0#8)] 0#32).stop = .shortLen) := by
  have e : walDecodeFiles C [streamOf C Mr md [] ++ List.replicate n (0#8)] 0#32 =
      walDecode C (streamOf C Mr md [] ++ List.replicate n (0#8)) := rfl
  rw [e]
  by_cases hn : n = 0 ∨ 8 ≤ n
  · obtain ⟨h1, h2⟩ := walDecode_streamOf hC Mr md [] hfit hn
    exact ⟨h1, .inl h2⟩
  · have h := walDecodeFrom_frames hC (last := true)
      (bs := streamOf C Mr md [] ++ List.replicate n (0#8)) (recsOf C Mr md []) (off := 0) (c := 0#32)
      (rest := List.replicate n (0#8)) hfit (chainOk_recsOf hC Mr md []) (by rw [List.drop_zero]; rfl)
    have hbs : (streamOf C Mr md [] ++ List.replicate n (0#8)).drop
        (0 + (recFrames C (recsOf C Mr md [])).length) = List.replicate n (0#8) := by
      rw [Nat.zero_add]; unfold streamOf; exact List.drop_left' rfl
    have hst : decStep C true (streamOf C Mr md [] ++ List.replicate n (0#8))
        (0 + (recFrames C (recsOf C Mr md [])).length) (chainEnd C 0#32 (recsOf C Mr md [])) =
        .stop .shortLen := by
      unfold decStep
      simp only [hbs, List.length_replicate]
      rw [if_neg (by omega), if_pos (by omega)]
    unfold walDecode
    rw [h, walDecodeFrom_unfold, hst]
    simp

/-- **The reader on a fresh WAL** (empty history, tail idle and zeroed): `Create`'s three records, then
the end (`io.EOF`) or a short length word (`io.ErrUnexpectedEOF`). -/
theorem fresh_decode {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (hab : WalAbsD C Mr d lay ents) (hex : TailExact lay)
    (hwr : lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length) (hz : TailZeros lay) (hH : d.H = []) :
    (walDecodeFiles C (lay.segs.map segImg) 0#32).recs = recsOf C Mr d.metadata [] ∧
    ((walDecodeFiles C (lay.segs.map segImg) 0#32).stop = .eof ∨
      (walDecodeFiles C (lay.segs.map segImg) 0#32).stop = .shortLen) := by
  obtain ⟨g, n, hg, himg⟩ := fresh_img hab hex hwr hz hH
  have hfit : RecsFit C (recsOf C Mr d.metadata []) := by
    have h := hab.fit
    rw [fresh_cuts_nil hab hH, histM_nil hH] at h
    simpa [segsOf, recsOfSegs_single] using h
  rw [hg, List.map_singleton, himg]
  exact fresh_decode_img hC Mr d.metadata n hfit

/-- **`Unsaved` accepts `Create`'s three records**: no state record, the snapshot record at index 0. -/
theorem fresh_unsAcc {C : WalCodec} {Mr : WalMarshal} {U : WalUnmarshal} (hU : U.Ok Mr) (md : List w8) :
    UnsAcc U ((recsOf C Mr md []).map (fun r => (r.typ, r.data))) := by
  unfold recsOf
  rw [chainRecs_map]
  intro td htd
  simp only [hdrDs, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_nil_iff, or_false] at htd
  rcases htd with rfl | rfl | rfl
  · refine ⟨⟨by simp [crcType, metadataType, stateType, snapshotType, snapDropType], by simp [crcType, metadataType, stateType, snapshotType, snapDropType]⟩, fun h => absurd h (by simp [crcType, metadataType, stateType, snapshotType, snapDropType])⟩
  · refine ⟨⟨by simp [crcType, metadataType, stateType, snapshotType, snapDropType], by simp [crcType, metadataType, stateType, snapshotType, snapDropType]⟩, fun h => absurd h (by simp [crcType, metadataType, stateType, snapshotType, snapDropType])⟩
  · refine ⟨⟨by simp [crcType, metadataType, stateType, snapshotType, snapDropType], by simp [crcType, metadataType, stateType, snapshotType, snapDropType]⟩, fun _ p hp => ?_⟩
    rw [hU.snap0] at hp
    cases hp
    rfl

end pure

end WalFs
end EtcdGrove
end Perennial

end
