/- Lean-first (no Rocq counterpart).

# `wal.Unsaved` on a blank WAL at any incarnation (F12 (D1), 2026-12-10)

`Unsaved.spec`'s clause without the clean token (approved text (1), coordinator-E #84 7583458782): a WAL whose
history is empty answers `(true, nil)` unless its tail is recorded torn (`walTornI`), recorded hard (`walDecStopI`),
or the file system failed. The proof splits on the pinned layout: `TailTorn` and `TailHard ∧ ¬ TailTorn` give the
witnesses at the pin (`walTailsRes_tornIns`, `walTailsRes_hardIns`); otherwise (`UnsSoft`) the reader reads
`Create`'s records, then a run of entry records (a `Save` a crash interrupted), then stops at the end or at a stop
`errors.Is` takes for `io.ErrUnexpectedEOF` (`unsaved_soft_read`, from `walReadFiles_running_end`'s last-file
conjunct and `soft_of_tailLast`): `Unsaved`'s loop accepts all of it and answers `(true, nil)`.

* `rdRest_goFail`: a failed `proto.Unmarshal` is the reader's own stop there (`RecFail`'s `decRec … = none`).
* `vse_exit_streamsS`: the loop's exit with the reader's stop and `decUeS` on it (GoFail included).
* `unsaved_clause`: the clause from the pin's two disjuncts.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.UnsavedFreshDec
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllEnd

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Fs WalEnc

section pure
variable [GooseExts]

/-- **A soft blank WAL**: empty history, the tail neither torn nor hard. -/
abbrev UnsSoft (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (lay : WalLay) : Prop :=
  d.H = [] ∧ ¬ TailTorn C Mr d lay ∧ ¬ TailHard C Mr d lay

/-- **A failed `proto.Unmarshal` is the reader's stop there** (`RecFail`: the codec's decoder fails on the same
bytes, so `decRecStep` stops with the same `badRec`). -/
theorem rdRest_goFail {C : WalCodec} {fs : List (List w8)} {off : Nat} {c : w32} {s : WalStop}
    {fs' : List (List w8)} {off' : Nat} {c' : w32} (h : GoFail C fs off c s fs' off' c') :
    (rdRest C fs off c).recs = [] ∧ (rdRest C fs off c).stop = s := by
  induction h with
  | @here f fs off c s hf =>
    obtain ⟨data, rb, hd, -, hn, rfl⟩ := hf
    obtain ⟨pad, hs⟩ := decRecStep_decFrame (C := C) (last := fs.isEmpty) (c := c) hd
    rw [rdRest_cons, decStep_eq, hs, hn]
    simp
  | next he _ ih =>
    rw [rdRest_next (by simp) he]
    exact ih

/-- **Zeros read soft**: no record (so no `Type`-0 one), and the end or a short length word. -/
theorem zeros_soft (C : WalCodec) {bs : List w8} {off z : Nat} {c : w32}
    (hbs : bs.drop off = List.replicate z (0#8)) : ¬ TornAt C bs off c ∧ ¬ HardRd C bs off c := by
  have hn : ¬ TornAt C bs off c := by
    rintro ⟨y, hy, -⟩
    rw [walDecodeFrom_zeros_recs C hbs] at hy
    simp at hy
  refine ⟨hn, fun ⟨_, hs, hu⟩ => ?_⟩
  by_cases hz : z = 0 ∨ 8 ≤ z
  · rw [walDecodeFrom_zeros C hz hbs] at hs
    exact hs rfl
  · have hst : decStep C true bs off c = .stop .shortLen := by
      unfold decStep
      simp only [hbs, List.length_replicate]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [walDecodeFrom_unfold, hst] at hu
    simp [WalStop.unexpectedEOF] at hu

/-- **An idle tail neither torn nor hard reads soft from the write position** (`hardRd_of_tailLast`'s converse):
past `wr` the last file holds `old`'s values; `z0` is the streams' end (then `old` read from `z0` is soft), or
before it (then `old` is zeros past `z0`). -/
theorem soft_of_tailLast {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {g : SegG}
    (hT : TailLast C Mr d lay g) (hS : lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length)
    (hnt : ¬ TailTorn C Mr d lay) (hnh : ¬ TailHard C Mr d lay) :
    ¬ TornAt C (segImg g) lay.wr (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts))) ∧
    ¬ HardRd C (segImg g) lay.wr (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts))) := by
  have hdv := drop_vals_of_tailLast hT
  obtain ⟨-, -, hlen, hwo, -, hz0w, -, hzer⟩ := hT
  have hlen' : lay.wr ≤ (g.bs.map (·.1)).length := by rw [List.length_map]; omega
  by_cases hz : lay.z0 = (segStream C Mr d lay.cuts lay.cuts.length).length
  · have hw : lay.wr = lay.z0 := by rw [hz, hS]
    refine ⟨fun ht => hnt ⟨hz, ?_⟩, fun hh => hnh ⟨hz, Or.inr ?_⟩⟩
    · rw [← hw]; exact tornAt_congr hdv.symm hlen' hwo ht
    · have h' := hardRd_congr hdv.symm hlen' hwo hh
      rw [← hw]; exact ⟨h'.2.1, h'.2.2⟩
  · have hlt : lay.z0 < (segStream C Mr d lay.cuts lay.cuts.length).length := by omega
    have hd0 : lay.old.drop lay.wr = List.replicate (lay.old.length - lay.wr) (0#8) :=
      drop_eq_replicate_of_zeros (fun b hb hlb => hzer hlt b (by omega) hlb)
    have hd : (segImg g).drop lay.wr = List.replicate (lay.old.length - lay.wr) (0#8) := by
      unfold segImg; rw [hdv, hd0]
    exact zeros_soft C hd

/-- **What a soft blank WAL reads** (F12 (D1)): `Create`'s records, then entry records, then the end or a stop
`errors.Is` takes for `io.ErrUnexpectedEOF`. -/
theorem unsaved_soft_read {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (hab : WalAbsD C Mr d lay ents) (hex : TailExact lay)
    (hwr : lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length) (hs : UnsSoft C Mr d lay) :
    ∃ Y : List WalRec, (∀ y ∈ Y, y.typ = entryType) ∧
      (walDecodeFiles C (lay.segs.map segImg) 0#32).recs = recsOf C Mr d.metadata [] ++ Y ∧
      ((walDecodeFiles C (lay.segs.map segImg) 0#32).stop = .eof ∨
        (walDecodeFiles C (lay.segs.map segImg) 0#32).stop.unexpectedEOF = true) := by
  obtain ⟨hH, hnt, hnh⟩ := hs
  obtain ⟨h0, g, hg⟩ := fresh_one_seg hab hH
  have hkk : 0 < lay.segs.length := by rw [hg]; simp
  obtain ⟨es, -, Y, hY0, hrec, -, -, -, -, hlast⟩ := walReadFiles_running_end hC hab hex hwr 0 hkk
  have hgl : lay.segs.getLast? = some g := by rw [hg]; rfl
  obtain ⟨hlr, hls⟩ := hlast g hgl
  obtain ⟨hnT, hnH⟩ := soft_of_tailLast (hab.lastEx hex g hgl) hwr hnt hnh
  have hY : Y = [] := by
    cases Y with
    | nil => rfl
    | cons y Y' =>
      exfalso; apply hnT
      exact ⟨y, by rw [hlr]; simp, hY0 y rfl⟩
  subst hY
  have hX : recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts) = recsOf C Mr d.metadata [] := by
    rw [fresh_cuts_nil hab hH, histM_nil hH]; simp [segsOf, recsOfSegs_single]
  rw [List.drop_zero, Nat.add_zero, h0, List.take_zero] at hrec
  have hz : (recsOfSegs C Mr d.metadata []).length = 0 := by simp [recsOfSegs, segsDs, chainRecs]
  rw [hz, List.drop_zero, hX, List.append_nil] at hrec
  rw [List.drop_zero] at hls
  refine ⟨chainRecs C (chainEnd C 0#32 (recsOf C Mr d.metadata [])) (pendDs Mr es), ?_, hrec, ?_⟩
  · intro y hy
    have hm : (y.typ, y.data) ∈ pendDs Mr es := by
      rw [← chainRecs_map C _ (pendDs Mr es)]; exact List.mem_map_of_mem hy
    simp only [pendDs, List.mem_map] at hm
    obtain ⟨e, -, he⟩ := hm
    exact (congrArg Prod.fst he).symm
  · rw [← hls]
    by_cases he : (walDecodeFrom C true (segImg g) lay.wr
        (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))).stop = .eof
    · exact .inl he
    · right
      cases hu : (walDecodeFrom C true (segImg g) lay.wr
          (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))).stop.unexpectedEOF
      · exact absurd ⟨hnT, he, hu⟩ hnH
      · rfl

/-- **The record after `acc` in a read `X ++ Y`**: in `X` while `acc` is shorter than `X`, else in `Y`. -/
theorem mem_of_append_cons {α : Type _} {X Y acc rest : List α} {r : α} (h : acc ++ r :: rest = X ++ Y) :
    (acc.length < X.length → r ∈ X) ∧ (X.length ≤ acc.length → r ∈ Y) := by
  rcases List.append_eq_append_iff.1 h with ⟨a', hX, hr⟩ | ⟨c', hacc, hY⟩
  · subst hX
    cases a' with
    | nil =>
      simp only [List.nil_append] at hr
      refine ⟨fun hl => by simp only [List.append_nil] at hl; omega, fun _ => by rw [← hr]; simp⟩
    | cons a t =>
      simp only [List.cons_append, List.cons.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      refine ⟨fun _ => by simp, fun hl => by simp only [List.length_append, List.length_cons] at hl; omega⟩
  · subst hacc hY
    refine ⟨fun hl => by simp only [List.length_append] at hl; omega, fun _ => by simp⟩

end pure

section exitS
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [W : WalGS GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [bufio_sem : _root_.Perennial.bufio.Assumptions]

open Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- **The loop's exit with the reader's stop** (F12 (D1); `vse_exit_streamsF` without its premise): the reader
read exactly the records handled, the error is its stop's (`stopErr`, with `decUeS` on it), a failed `Unmarshal`
included (`rdRest_goFail`); or an I/O error. -/
theorem vse_exit_streamsS {C : WalCodec} (hC : C.Ok) (d rp : Loc) (IoE : GoInterface → Prop)
    (eof ueof : GoInterface) (fs fsD : List (DecFile GF)) (kD off : Nat) (c : w32) (e : GoInterface)
    (R0 : DecOut) (acc : List WalRec) (hL : VsLoop C R0 acc (fsD.map (·.bs)) off c)
    (hLO : LaterOk C (fsD.map (·.bs))) (hkD : fsD = fs.drop kD) (he : e ≠ GoInterface.nil) :
    decPostB C d rp IoE eof ueof fsD off c e ∗ ([∗list] F ∈ fs.take kD, ∃ q, F.S q) ⊢
      ([∗list] F ∈ fs, ∃ q, F.S q) ∗
        ((⌜R0.recs = acc ∧ stopErr eof ueof R0.stop e⌝ ∗ decUeS ueof R0.stop e) ∨ (⌜IoE e⌝ ∗ notUeof e)) := by
  iintro ⟨Hpb, Hleft⟩
  unfold decPostB
  icases Hpb with (⟨%k, Hk, Hm⟩ | ⟨%hio, #Hn, -, %k, %off', %c', Hk, Hdec⟩ |
    ⟨%k, %s, %off', %c', ⟨%hgf, %hse⟩, #HuS, -, Hdec⟩)
  · generalize hgd : goDecode C (fsD.map (·.bs)) off c = gd
    rcases gd with ⟨r, fs', off', c'⟩ | ⟨sx, fs', off', c'⟩
    · icases Hm with ⟨%hst, -, -⟩
      exact absurd hst.1 he
    · icases Hm with ⟨%hst, #HuS, -, Hdec⟩
      have hs : R0.stop = sx := by rw [hL.stop, (rdRest_stop hgd).2.1]
      isplitl [Hleft Hk Hdec]
      · iapply vse_streams d IoE eof fs fsD kD k off' c' _ hkD
        iframe
      ileft
      rw [hs]
      iframe HuS
      ipureintro
      exact ⟨vsLoop_stop hL hgd, hst.1⟩
  · isplitl [Hleft Hk Hdec]
    · iapply vse_streams d IoE eof fs fsD kD k off' c' false hkD
      iframe
    iright
    iframe Hn
    ipureintro; exact hio
  · have htk := goFail_take hC hLO hgf
    ihave Hk : ([∗list] F ∈ fsD.take k, ∃ q, F.S q) $$ []
    · rw [htk]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
    isplitl [Hleft Hk Hdec]
    · iapply vse_streams d IoE eof fs fsD kD k off' c' false hkD
      iframe
    ileft
    obtain ⟨hr, hs⟩ := rdRest_goFail hgf
    have hs' : R0.stop = s := by rw [hL.stop, hs]
    rw [hs']
    iframe HuS
    ipureintro
    exact ⟨by rw [hL.recs, hr, List.append_nil], hse⟩

end exitS

section clause
variable [GooseExts] {GF : BundledGFunctors} [W : WalGS GF]

open Iris.BI Iris.ProofMode

/-- **`Unsaved.spec`'s F12 (D1) clause from the pin's disjuncts** (`walTailsRes_tornIns`, `walTailsRes_hardIns`):
given that, on a blank WAL (`hD`, from the premise) neither torn nor hard, the answer is `(true, nil)` or the file
system failed (`F`). -/
theorem unsaved_clause (dir : GoString) (ic : Nat) (Tt Th : Prop) (b : Bool) (err : GoInterface)
    (o : Option WalDur) (F hD : Prop)
    (hfresh : (∃ dc : WalDur, o = some dc ∧ dc.H = [] ∧ dc.cut = 0 ∧ dc.pur = 0) → hD)
    (h : hD → ¬ Tt → ¬ Th → (b = false ∨ err ≠ GoInterface.nil) → F) :
    ⊢ (⌜¬ Tt⌝ ∨ walTornI (W := W) dir ic) -∗ (⌜¬ Th ∨ Tt⌝ ∨ walDecStopI (W := W) dir ic) -∗
      (⌜¬ ((b = false ∨ err ≠ GoInterface.nil) ∧
          ∃ d : WalDur, o = some d ∧ d.H = [] ∧ d.cut = 0 ∧ d.pur = 0)⌝ ∨
        walTornI (W := W) dir ic ∨ walDecStopI (W := W) dir ic ∨ ⌜F⌝ : IProp GF) := by
  iintro Ht Hh
  icases Ht with (%hnt | Ht)
  · icases Hh with (%hh | Hh)
    · have hnh : ¬ Th := fun h1 => hh.elim (fun h2 => h2 h1) hnt
      by_cases hA : (b = false ∨ err ≠ GoInterface.nil) ∧
          ∃ d : WalDur, o = some d ∧ d.H = [] ∧ d.cut = 0 ∧ d.pur = 0
      · iright; iright; iright; ipureintro; exact h (hfresh hA.2) hnt hnh hA.1
      · ileft; ipureintro; exact hA
    · iright; iright; ileft; iexact Hh
  · iright; ileft; iexact Ht

end clause

end WalFs
end EtcdGrove
end Perennial

end
