/- Lean-first (no Rocq counterpart).

# A fresh WAL as `wal.Unsaved` reads it (pure; hNS H7, N1's option (c) pieces)

The pure facts `Unsaved`'s `(true, nil)` on a WAL `Create` wrote and no `Save` touched rests on
(`notes/n3/h7-specs.md` §N1, proof plan; ledger "hNS H7 N1 rev. 6"): with a history that wrote nothing (`walNzH d.H = []`: empty, or `Save`s of nothing)
the layout has no cut (`fresh_cuts_nil`: every cut is a position past the history's start, `cutPos`), so
one segment, sequence 0 (`fresh_one_seg`, `fresh_seq0`), which `isValidSeq` accepts (`walSeqOk_single`);
with its tail zeroed (`TailZeros`, F-Z, what the clean token gives at the pin: `walTailsRes_cleanLook`) and
exact, its stream written (`TailIdle`'s first two parts), its image is `Create`'s three records, then zeros (`fresh_img`), which the reader reads as those
three records then the end, `io.EOF`, or, when the zeros are fewer than a length word, a short length word,
`io.ErrUnexpectedEOF` (`fresh_decode`); and those records are ones `Unsaved` accepts (`fresh_unsAcc`).

The first segment's name index (`Unsaved` also returns `false` on a nonzero index) is `WalAbsD.nameZero`'s
(Gap 1); the decode loop's facts (no failed `Unmarshal`, the records' types) are `UnsavedFreshDec`'s.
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

/-- An operation that writes no record (a `Save` of no entries and an empty state, wal.go:1501-1504). -/
def ZeroOp (o : WalOp) : Prop := ∃ h, o = .save h [] ∧ hsEmptyP h

theorem normFrom_zero : ∀ (p : HardStateM) (L : WalHist), (∀ o ∈ L, ZeroOp o) → normFrom p L = L
  | _, [], _ => rfl
  | p, o :: L, hL => by
    obtain ⟨h, rfl, -⟩ := hL o List.mem_cons_self
    simp only [normFrom, normOp, ne_eq, not_true_eq_false, false_and, ite_false]
    rw [normFrom_zero _ L (fun o' ho' => hL o' (List.mem_cons_of_mem _ ho'))]

/-- **A history of operations that wrote nothing is, as written, operations that write nothing** (ledger
2026-12-11, "wal.Unsaved.spec's (true, nil) guarantee at a history of Saves that wrote nothing"). -/
theorem histM_zero {d : WalDur} (hH : walNzH d.H = []) : ∀ o ∈ histM d, ZeroOp o := by
  have hall : ∀ o ∈ d.H, walZeroB o = true := by
    intro o ho
    have := List.filter_eq_nil_iff.1 hH o ho
    simpa using this
  have hm : ∀ o ∈ d.H.map WalOpG.toM, ZeroOp o := by
    intro o ho
    obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
    have hz := hall o' ho'
    cases o' with
    | save h es =>
      simp only [walZeroB, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hz
      obtain ⟨rfl, hz⟩ := hz
      exact ⟨h, rfl, hz⟩
    | snap m al => simp [walZeroB] at hz
    | drop h => simp [walZeroB] at hz
  unfold histM histN normH
  rw [normFrom_zero _ _ hm]
  exact hm

theorem opDs_zero (Mr : WalMarshal) {o : WalOp} (h : ZeroOp o) : opDs Mr o = [] := by
  obtain ⟨hs, rfl, hz⟩ := h
  simp [opDs, hz]

theorem flatMap_opDs_zero (Mr : WalMarshal) {L : WalHist} (h : ∀ o ∈ L, ZeroOp o) : L.flatMap (opDs Mr) = [] := by
  rw [List.flatMap_eq_nil_iff]
  exact fun o ho => opDs_zero Mr (h o ho)

/-- **`Create`'s records, after operations that wrote nothing**: `Create`'s three. -/
theorem recsOf_zero (C : WalCodec) (Mr : WalMarshal) (md : List w8) {L : WalHist} (h : ∀ o ∈ L, ZeroOp o) :
    recsOf C Mr md L = recsOf C Mr md [] := by
  simp [recsOf, flatMap_opDs_zero Mr h]

/-- **An empty history has no cut** (nor a history that wrote nothing: a cut follows a record). -/
theorem fresh_cuts_nil {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (hab : WalAbsD C Mr d lay ents) (hH : walNzH d.H = []) : lay.cuts = [] := by
  cases hc : lay.cuts with
  | nil => rfl
  | cons b bs =>
    exfalso
    have hb : b ∈ lay.cuts := by rw [hc]; exact List.mem_cons_self ..
    have h1 := hab.cutPos b hb
    have h2 := hab.cuts.1 b hb
    rcases h2 with h0 | ⟨h, es, he, hne⟩ | ⟨m, al, he⟩
    · omega
    · obtain ⟨h', ho, hz⟩ := histM_zero hH _ (List.mem_of_getElem? he)
      cases ho
      exact hne ⟨hz, rfl⟩
    · obtain ⟨h', ho, -⟩ := histM_zero hH _ (List.mem_of_getElem? he)
      cases ho

/-- The segments of a history that wrote nothing: itself. -/
theorem fresh_segsOf {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (hab : WalAbsD C Mr d lay ents) (hH : walNzH d.H = []) : segsOf (histM d) lay.cuts = [histM d] := by
  rw [fresh_cuts_nil hab hH]; simp [segsOf]

/-- The records of a history that wrote nothing, segmented: `Create`'s three. -/
theorem fresh_recsOfSegs {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (hab : WalAbsD C Mr d lay ents) (hH : walNzH d.H = []) :
    recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts) = recsOf C Mr d.metadata [] := by
  rw [fresh_segsOf hab hH, recsOfSegs_single, recsOf_zero C Mr _ (histM_zero hH)]

/-- **An empty history has one segment, the first** (sequence 0: nothing purged). -/
theorem fresh_one_seg {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (hab : WalAbsD C Mr d lay ents) (hH : walNzH d.H = []) : lay.first = 0 ∧ ∃ g, lay.segs = [g] := by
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
    (hab : WalAbsD C Mr d lay ents) (hH : walNzH d.H = []) :
    ∃ g ix, lay.segs = [g] ∧ g.name = walFileName 0 ix := by
  obtain ⟨h0, g, hg⟩ := fresh_one_seg hab hH
  obtain ⟨ix, hix⟩ := hab.seqName 0 g (by rw [hg]; rfl)
  rw [h0] at hix
  exact ⟨g, ix, hg, hix⟩

/-- The one segment's stream is `Create`'s three records' frames. -/
theorem fresh_stream {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (hab : WalAbsD C Mr d lay ents) (hH : walNzH d.H = []) :
    segStream C Mr d lay.cuts lay.cuts.length = streamOf C Mr d.metadata [] := by
  have e2 := fresh_segsOf hab hH
  have e := fresh_recsOfSegs hab hH
  rw [e2, recsOfSegs_single] at e
  rw [fresh_cuts_nil hab hH] at e2 ⊢
  simp only [segStream, segRecs, e2, List.length_nil, streamOf]
  rw [← e]
  simp [recsOf, segsDs, segHdrDs, chainSegs]

/-- **The one segment's image: `Create`'s three records' frames, then zeros** (its tail idle and zeroed). -/
theorem fresh_img {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (hab : WalAbsD C Mr d lay ents) (hex : TailExact lay)
    (hwr : lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length) (hz : TailZeros lay) (hH : walNzH d.H = []) :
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
    (hwr : lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length) (hz : TailZeros lay) (hH : walNzH d.H = []) :
    (walDecodeFiles C (lay.segs.map segImg) 0#32).recs = recsOf C Mr d.metadata [] ∧
    ((walDecodeFiles C (lay.segs.map segImg) 0#32).stop = .eof ∨
      (walDecodeFiles C (lay.segs.map segImg) 0#32).stop = .shortLen) := by
  obtain ⟨g, n, hg, himg⟩ := fresh_img hab hex hwr hz hH
  have hfit : RecsFit C (recsOf C Mr d.metadata []) := by
    have h := hab.fit
    rw [fresh_recsOfSegs hab hH] at h
    exact h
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
