module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllEnd
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TailTorn
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Inv

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Fs WalEnc go_etcd_io.raft.v3

section step2
variable [GooseExts]

/-! # Scratch (herr F16 R-a step 2, NOT applied): `TailBad` beside `TailTorn` in `tornIn`, `ReadAll`'s R1 there

The hard step: on a tail whose last segment's reader (after the history's frames, at the chain's CRC) ends at a
bad stop (neither `io.EOF` nor `io.ErrUnexpectedEOF`: `.crcErr false`, `.badRec false`, `.crcRec`), the reader over
the named segments from any `kk` on ends at that same stop (`walReadFiles_stop_end`), so `ReadAll`, which succeeds
only at `io.EOF` (write mode, wal.go:783), fails there (`readAll_pre_of_bad`: the analogue of `readAll_pre_of_ne0`).
-/

/-- **A bad stop**: neither the end (`io.EOF`) nor an `io.ErrUnexpectedEOF` stop (`errors.Is` false on both). -/
def BadStop (s : WalStop) : Prop := s ≠ .eof ∧ s.unexpectedEOF = false

/-- **The last segment's tail ends at a bad stop** (step 2's `TailBad`, `TailTorn`'s analogue): nothing appended
this generation (`z0` at the history's frames' end), and the reader of `old` from `z0` at the chain's CRC ends at a
bad stop. -/
def TailBad (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (lay : WalLay) : Prop :=
  lay.z0 = (segStream C Mr d lay.cuts lay.cuts.length).length ∧
  BadStop (walDecodeFrom C true lay.old lay.z0
    (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))).stop

/-- **The tail's handle ends at a bad stop** (`TornHandle`'s analogue): the last segment's bytes read from `z0`. -/
def BadHandle (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (lay : WalLay) : Prop :=
  ∀ g, lay.segs.getLast? = some g →
    BadStop (walDecodeFrom C true (g.bs.map (·.1)) lay.z0
      (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))).stop

/-- **Step 2's `tornIn`** (the registry's `true`): the incarnation's reader fails, at a `Type`-0 record or at a bad
stop. -/
def tornIn2 (C : WalCodec) (Mr : WalMarshal) (s : AbsDiskState) (Ls : GMap GoString WalLay) (dir : GoString) :
    Prop :=
  ∃ d lay, s.wal !! dir = some d ∧ Ls !! dir = some lay ∧
    ((TailTorn C Mr d lay ∧ TornHandle C Mr d lay) ∨ (TailBad C Mr d lay ∧ BadHandle C Mr d lay))

/-- **A bad stop depends only on the bytes from `off` on** (`tornAt_congr`'s analogue: what keeps `BadHandle`
across the window's sync and a write past `z0`, as `TornHandle`). -/
theorem badStop_congr {C : WalCodec} {img img' : List w8} {off : Nat} {c : w32}
    (hd : img'.drop off = img.drop off) (hl : off ≤ img.length) (hl' : off ≤ img'.length)
    (h : BadStop (walDecodeFrom C true img off c).stop) : BadStop (walDecodeFrom C true img' off c).stop := by
  have hlen : img'.length = img.length := by
    have h1 := congrArg List.length hd
    simp only [List.length_drop] at h1; omega
  have hq : ∀ q, off ≤ q → img'.drop q = img.drop q := fun q hq => by
    have e1 : img'.drop q = (img'.drop off).drop (q - off) := by
      rw [List.drop_drop]; congr 1; omega
    have e2 : img.drop q = (img.drop off).drop (q - off) := by
      rw [List.drop_drop]; congr 1; omega
    rw [e1, e2, hd]
  rw [walDecodeFrom_congr_ge C true off c hlen hq]
  exact h

/-- **The reader loop keeps its stop along a reach**: after `n` records, what is left ends where the whole does. -/
theorem reach_rdRest_stop {C : WalCodec} {fs : List (List w8)} {off : Nat} {c : w32} {gs : List (List w8)}
    {off2 : Nat} {c2 : w32} {n : Nat} (h : Reach C fs off c gs off2 c2 n) :
    (rdRest C fs off c).stop = (rdRest C gs off2 c2).stop := by
  induction h with
  | refl => rfl
  | step hd hok _ ih => rw [rdRest_ok hd hok]; exact ih

theorem walReadFiles_running_end' {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {d : WalDur} {lay : WalLay}
    {ents : Ents} (hab : WalAbsD C Mr d lay ents) (hex : TailExact lay)
    (hwr : lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length) (kk : Nat)
    (hkk : kk < lay.segs.length) :
    ∃ es : List EntryM,
      (es ≠ [] → lay.z0 = (segStream C Mr d lay.cuts lay.cuts.length).length) ∧
      ∃ Y : List WalRec, (∀ y ∈ Y.head?, y.typ = 0#64) ∧
      (walDecodeFiles C ((lay.segs.drop kk).map segImg) 0#32).recs =
        (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)).drop
          (recsOfSegs C Mr d.metadata ((segsOf (histM d) lay.cuts).take (lay.first + kk))).length ++
        chainRecs C (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))
          (pendDs Mr es) ++ Y ∧
      (Y = [] →
      (walDecodeFiles C ((lay.segs.drop kk).map segImg) 0#32).off = lay.wr +
        (recFrames C (chainRecs C (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))
          (pendDs Mr es))).length ∧
      (walDecodeFiles C ((lay.segs.drop kk).map segImg) 0#32).crc =
        crcAfter C (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts))) (pendDs Mr es)) ∧
      (Y = [] → ∀ g, lay.segs.getLast? = some g → ¬ TornAt C (segImg g) lay.wr
        (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))) ∧
      ∀ g, lay.segs.getLast? = some g → Reach C ((lay.segs.drop kk).map segImg) 0 0#32 [segImg g] lay.wr
        (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))
        ((recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)).drop
          (recsOfSegs C Mr d.metadata ((segsOf (histM d) lay.cuts).take (lay.first + kk))).length).length := by
  have hne : lay.segs ≠ [] := hab.nonempty
  obtain ⟨-, -, hfl⟩ := hab.cuts
  generalize hSs : segsOf (histM d) lay.cuts = Ss
  have hSsl : Ss.length = lay.cuts.length + 1 := by rw [← hSs]; simp [segsOf]
  have hSne : Ss ≠ [] := by intro h; rw [h] at hSsl; simp at hSsl
  have hsplit : Ss = Ss.dropLast ++ [Ss.getLast hSne] := (List.dropLast_concat_getLast _).symm
  generalize hA : Ss.dropLast = A at hsplit
  generalize hSl : Ss.getLast hSne = Sl at hsplit
  have hAl : A.length = lay.cuts.length := by rw [← hA, List.length_dropLast, hSsl]; simp
  have hrecs : segRecs C Mr d lay.cuts =
      chainSegs C 0#32 (segsDs Mr d.metadata true [] A) ++ [lastRecs C Mr d.metadata A Sl] := by
    unfold segRecs; rw [hSs, hsplit, chainSegs_snocR]
  have hlenA : (chainSegs C 0#32 (segsDs Mr d.metadata true [] A)).length = A.length := by
    rw [length_chainSegs, length_segsDs]
  have hstreamL : segStream C Mr d lay.cuts lay.cuts.length = recFrames C (lastRecs C Mr d.metadata A Sl) := by
    unfold segStream; rw [hrecs, ← hAl, ← hlenA, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp
  have hstream : ∀ i (hi : i < A.length), segStream C Mr d lay.cuts i =
      recFrames C ((chainSegs C 0#32 (segsDs Mr d.metadata true [] A))[i]'(by omega)) := by
    intro i hi
    unfold segStream
    rw [hrecs, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hsegs : lay.segs = lay.segs.dropLast ++ [lay.segs.getLast hne] := (List.dropLast_concat_getLast _).symm
  generalize hgL : lay.segs.getLast hne = gL at hsegs
  have hgL' : lay.segs.getLast? = some gL := by rw [List.getLast?_eq_getLast hne, hgL]
  have hTL := hab.lastEx hex gL hgL'
  have himg := tailLast_img hTL hwr
  have hfiles : (lay.segs.drop kk).map segImg =
      ((chainSegs C 0#32 (segsDs Mr d.metadata true [] A)).drop (lay.first + kk)).map (recFrames C) ++
        [segImg gL] := by
    have hdl : lay.segs.dropLast.length + 1 = lay.segs.length := by
      rw [List.length_dropLast]; have := List.length_pos_iff.2 hne; omega
    conv => lhs; rw [hsegs]
    rw [List.drop_append_of_le_length (by omega), List.map_append, List.map_singleton]
    congr 1
    apply List.ext_getElem
    · simp only [List.length_map, List.length_drop, hlenA, hAl]; omega
    · intro j h1 h2
      simp only [List.length_map, List.length_drop] at h1
      simp only [List.getElem_map, List.getElem_drop]
      have hj : kk + j + 1 < lay.segs.length := by omega
      have hg : lay.segs[kk + j]? = some (lay.segs.dropLast[kk + j]'(by omega)) := by
        rw [List.getElem_dropLast]; exact List.getElem?_eq_getElem _
      have hint := hab.intact (kk + j) _ hj hg
      rw [segImg, hint, List.map_map]
      have e : (Prod.fst ∘ durB) = (id : w8 → w8) := rfl
      rw [e, List.map_id, hstream (lay.first + (kk + j)) (by omega)]
      congr 2; omega
  rw [hfiles]
  have hfit : RecsFit C (recsOfSegs C Mr d.metadata (A ++ [Sl])) := by
    rw [← hsplit, ← hSs]; exact hab.fit
  have hpendS := hab.tailStop -- `PendStopW`, read as `PendStopT` (`PendStopW.toT`)
  rw [hSs, hsplit] at hpendS
  rw [hsplit, List.take_append_of_le_length (by omega)]
  obtain ⟨-, -, h3, h4, -, h6, h7, h8⟩ := hTL
  generalize hS : segStream C Mr d lay.cuts lay.cuts.length = S at *
  generalize hc : chainEnd C 0#32 (recsOfSegs C Mr d.metadata (A ++ [Sl])) = c at *
  have hchE : ∀ es : List EntryM, ChainOk C c (chainRecs C c (pendDs Mr es)) := fun es =>
    chainOk_chainRecs hC _ _ (by intro q hq h; simp [pendDs] at hq; obtain ⟨e, -, rfl⟩ := hq; cases h)
  obtain ⟨es, hes, hfE, hpX, hendX⟩ : ∃ es : List EntryM, (es ≠ [] → lay.z0 = S.length) ∧
      RecsFit C (chainRecs C c (pendDs Mr es)) ∧
      recFrames C (lastRecs C Mr d.metadata A Sl ++ chainRecs C c (pendDs Mr es)) <+: segImg gL ∧
      StopAt C true (segImg gL)
        (recFrames C (lastRecs C Mr d.metadata A Sl ++ chainRecs C c (pendDs Mr es))).length
        (chainEnd C c (chainRecs C c (pendDs Mr es))) := by
    by_cases hz : lay.z0 < S.length
    · refine ⟨[], fun h => absurd rfl h, fun _ h => by simp [pendDs, chainRecs] at h, ?_, ?_⟩
      · simp only [pendDs, List.map_nil, chainRecs, List.append_nil]
        rw [himg, ← hstreamL]; exact List.prefix_append _ _
      · apply StopAt.of_ne
        intro r len c'
        simp only [pendDs, List.map_nil, chainRecs, List.append_nil]
        rw [← hstreamL]
        apply decStep_zeros_any C true (z := lay.old.length - S.length)
        rw [himg, List.drop_left]
        apply List.ext_getElem
        · simp
        · intro b hb1 hb2
          simp only [List.getElem_drop, List.getElem_replicate]
          have := h8 hz (S.length + b) (by omega) (by simp at hb1; omega)
          rwa [getD_of_lt _ _ _ (by simp at hb1; omega)] at this
    · have hz0 : lay.z0 = S.length := by omega
      have hold : segImg gL = lay.old := by
        rw [himg]
        have : S = lay.old.take S.length := by rw [← hz0, ← h7, hz0, List.take_length]
        conv => lhs; arg 1; rw [this]
        exact List.take_append_drop _ _
      obtain ⟨es, hfE, hpE, hrE⟩ := (hpendS hz0).toT
      have hSo : S = lay.old.take lay.z0 := by rw [hz0, ← hold, himg, List.take_left' rfl]
      refine ⟨es, fun _ => hz0, hfE, ?_, ?_⟩
      · rw [hold, recFrames_append, ← hstreamL]
        obtain ⟨t, ht⟩ := hpE
        refine ⟨t, ?_⟩
        rw [List.append_assoc, ht, hSo, List.take_append_drop]
      · rw [hold, recFrames_append, List.length_append, ← hstreamL, chainEnd_chainRecs, ← hz0]
        exact hrE
  subst hc
  have hE := walDecodeFiles_running_end hC Mr d.metadata A Sl (lay.first + kk) (by omega) (segImg gL) _
    hfit hfE (hchE es) hpX hendX
  obtain ⟨Z, hZd, hZ0, hrecs, hoc, hR⟩ := hE
  refine ⟨es, hes, Z, hZ0, hrecs, fun hZ => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [(hoc hZ).1, recFrames_append, List.length_append, ← hstreamL, hwr]
  · rw [(hoc hZ).2, chainEnd_chainRecs]
  · -- W1 Type bytes §15.4: the last file read from `wr`: the pending run, then `Z`
    intro hZ g hg
    rw [hgL'] at hg; cases hg
    rintro ⟨y, hy, h0⟩
    obtain ⟨t, ht⟩ := hpX
    have hrest : (segImg gL).drop lay.wr = recFrames C (chainRecs C (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (A ++ [Sl]))) (pendDs Mr es)) ++ t := by
      rw [← ht, recFrames_append, List.append_assoc, hwr, hstreamL, List.drop_left]
    rw [walDecodeFrom_pend hC hfE hrest] at hy
    rw [recFrames_append, List.length_append, ← hstreamL, ← hwr, chainEnd_chainRecs, hZ] at hZd
    rw [← hZd, List.append_nil] at hy
    have htk := typOk_chainRecs C _ (pendDs Mr es) (dsTyp_pendDs Mr es) y hy
    simp only [TypOk, h0] at htk
    simp at htk
  · intro g hg
    rw [hgL'] at hg; cases hg
    have h := hR
    rw [← hstreamL, ← hwr] at h
    exact h

/-- **The reader over the named segments ends where the last segment's reader from `wr` does** (step 2's
multi-file stop): `walReadFiles_running_end'`'s reach to the last file at `wr`, kept by `reach_rdRest_stop`. -/
theorem walReadFiles_stop_end {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {d : WalDur} {lay : WalLay}
    {ents : Ents} (hab : WalAbsD C Mr d lay ents) (hex : TailExact lay)
    (hwr : lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length) (kk : Nat)
    (hkk : kk < lay.segs.length) (g : SegG) (hg : lay.segs.getLast? = some g) :
    (walDecodeFiles C ((lay.segs.drop kk).map segImg) 0#32).stop =
      (walDecodeFrom C true (segImg g) lay.wr
        (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))).stop := by
  obtain ⟨-, -, -, -, -, -, -, hR⟩ := walReadFiles_running_end' hC hab hex hwr kk hkk
  rw [← rdRest_start, reach_rdRest_stop (hR g hg)]
  rfl

/-- **A read that ended at `io.EOF` is not of a bad tail** (`readAll_pre_of_ne0`'s analogue, step 2's R1): `ReadAll`
succeeds only at `io.EOF` (`rdLoopP_stop`, with the decoder deterministic, `readerRun_det`), and at a `TailBad`
layout the read ends at the handle's bad stop (`walReadFiles_stop_end`, `z0 = wr`). So the client's premise holds. -/
theorem readAll_pre_of_bad {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    {kk : Nat} {P : Prop}
    (hab : WalAbsD C Mr d lay ents) (hex : TailExact lay)
    (hwr : lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length) (hkk : kk < lay.segs.length)
    (heof : (walDecodeFiles C ((lay.segs.drop kk).map segImg) 0#32).stop = .eof)
    (hsn : P ∨ (TailBad C Mr d lay ∧ BadHandle C Mr d lay)) : P := by
  rcases hsn with h | ⟨htb, hbh⟩
  · exact h
  exfalso
  obtain ⟨g, hg⟩ : ∃ g, lay.segs.getLast? = some g := by
    cases h : lay.segs.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 h) hab.nonempty
    | some g => exact ⟨g, rfl⟩
  have hs := walReadFiles_stop_end hC hab hex hwr kk hkk g hg
  have hb := hbh g hg
  rw [htb.1, ← hwr] at hb
  rw [heof] at hs
  exact hb.1 (by rw [← hs]; rfl)

end step2

end WalFs
end EtcdGrove
end Perennial
