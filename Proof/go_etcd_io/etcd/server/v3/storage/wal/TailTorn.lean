/- Lean-first (no Rocq counterpart).

# A torn `Type` byte: the pure facts (W1T, stage 0; `notes/axiom-review/w1-typebytes-design.md`)

Pure. When W1 stops claiming a frame's bytes 8-9 (the record's `Type` field), a crash may leave a frame
whose type byte (byte 9) came back zero, with its CRC and `Data` intact: the reader accepts it as a record
of type 0 (`StopAt`). This file states that case on the last segment (`TailTorn`), splits the torn-`Save`
tail into it or today's "pending run, then nothing" (`pendStopT_dichotomy`), and shows `ReadAll`'s fold
fails on any record list holding a type-0 record (`readAllFoldP_typ0`).

`PendStopT` is `PendStop`'s weakened form (its last conjunct `StopAt`, item 1 of `w1-restate.md` §25);
until stage 2 makes it `PendStop` itself, `PendStop.toT` and `pendStop_not_tornAt` relate the two; the
invariant's `tailStop` is `PendStopW` (stage 3), so a layout may be torn (`TailTorn`, `TornOk`).

Why the last segment's tail is the only place to look (design Q5): every segment but the last holds
exactly its stream, durable (`WalAbsD.intact`, all synced: `lastSynced`); the last one's bytes below `z0`
are its stream (`TailLast`/`WinLast`: `S.take z0 = old.take z0`); and every record of the history has one
of the six types (`typOk_recsOfSegs`, so `histRec_typ_ne_zero`). A frame of the history that survived a
crash unsynced has its intended type too: accepted with a nonzero type, byte 8 is the tag (zero is
refused, `dec_zero`) and byte 9 is not zero (`dec_typ0`); so a torn type is never inside the history's
frames, only after them, at or past `z0`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Abs
public import Proof.go_etcd_io.etcd.server.v3.storage.WalEncFoldPend

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Fs WalEnc

section torn
variable [GooseExts]

/-- **`PendStop` with a torn tail allowed** (`StopAt` for its last conjunct): a run of entry records at
`off`, then nothing, or a record of type 0. -/
def PendStopT (C : WalCodec) (Mr : WalMarshal) (img : List w8) (off : Nat) (c : w32) : Prop :=
  ∃ es : List EntryM, RecsFit C (chainRecs C c (pendDs Mr es)) ∧
    recFrames C (chainRecs C c (pendDs Mr es)) <+: img.drop off ∧
    StopAt C true img (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
      (crcAfter C c (pendDs Mr es))

theorem PendStop.toT {C : WalCodec} {Mr : WalMarshal} {img : List w8} {off : Nat} {c : w32}
    (h : PendStop C Mr img off c) : PendStopT C Mr img off c := by
  obtain ⟨es, hf, hp, hs⟩ := h
  exact ⟨es, hf, hp, StopAt.of_ne hs⟩

/-- **The reader from `off` at chain value `c` accepts a record of type 0.** -/
def TornAt (C : WalCodec) (img : List w8) (off : Nat) (c : w32) : Prop :=
  ∃ y ∈ (walDecodeFrom C true img off c).recs, y.typ = 0#64

/-- **The last segment's tail meets a `Type`-0 record** (the crash tore a frame's `Type` byte to 0):
nothing appended this generation, and the reader of the last file, after the history's frames (at the
chain's CRC), accepts a record of type 0 (after the torn `Save`'s pending entry records, `PendStopT`).
Everything it reads is fixed for the generation until it writes the last segment. -/
def TailTorn (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (lay : WalLay) : Prop :=
  lay.z0 = (segStream C Mr d lay.cuts lay.cuts.length).length ∧
  TornAt C lay.old lay.z0 (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))

theorem pendDs_chainOk {C : WalCodec} (hC : C.Ok) (Mr : WalMarshal) (c : w32) (es : List EntryM) :
    ChainOk C c (chainRecs C c (pendDs Mr es)) :=
  chainOk_chainRecs hC _ _ (by intro q hq h; simp [pendDs] at hq; obtain ⟨e, -, rfl⟩ := hq; cases h)

/-- **The reader on a pending run's frames returns the run, then what it reads after them.** -/
theorem walDecodeFrom_pend {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {img : List w8} {off : Nat}
    {c : w32} {es : List EntryM} (hfit : RecsFit C (chainRecs C c (pendDs Mr es)))
    {rest : List w8} (hrest : img.drop off = recFrames C (chainRecs C c (pendDs Mr es)) ++ rest) :
    (walDecodeFrom C true img off c).recs = chainRecs C c (pendDs Mr es) ++
      (walDecodeFrom C true img (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
        (crcAfter C c (pendDs Mr es))).recs := by
  rw [walDecodeFrom_frames hC _ hfit (pendDs_chainOk hC Mr c es) hrest]
  simp only [chainEnd_chainRecs]

/-- **A record accepted after a torn tail's pending run is a `Type`-0 record the reader reads.** -/
theorem tornAt_of_pend {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {img : List w8} {off : Nat} {c : w32}
    {es : List EntryM} (hfit : RecsFit C (chainRecs C c (pendDs Mr es)))
    (hpre : recFrames C (chainRecs C c (pendDs Mr es)) <+: img.drop off)
    (hstop : StopAt C true img (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
      (crcAfter C c (pendDs Mr es)))
    {r : WalRec} {len : Nat} {c' : w32}
    (ha : decStep C true img (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
      (crcAfter C c (pendDs Mr es)) = .accept r len c') :
    TornAt C img off c := by
  obtain ⟨rest, hrest⟩ := hpre
  refine ⟨r, ?_, hstop r len c' ha⟩
  rw [walDecodeFrom_pend hC hfit hrest.symm, walDecodeFrom_unfold, ha]
  simp

/-- **The dichotomy**: a torn-`Save` tail is torn (a type-0 record accepted) or today's
(`PendStop`: the pending run, then nothing). -/
theorem pendStopT_dichotomy {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {img : List w8} {off : Nat}
    {c : w32} (h : PendStopT C Mr img off c) : TornAt C img off c ∨ PendStop C Mr img off c := by
  obtain ⟨es, hfit, ⟨rest, hrest⟩, hstop⟩ := h
  by_cases ha : ∃ r len c', decStep C true img
      (off + (recFrames C (chainRecs C c (pendDs Mr es))).length) (crcAfter C c (pendDs Mr es)) =
      .accept r len c'
  · left
    obtain ⟨r, len, c', ha⟩ := ha
    refine ⟨r, ?_, hstop r len c' ha⟩
    rw [walDecodeFrom_pend hC hfit hrest.symm, walDecodeFrom_unfold, ha]
    simp
  · right
    exact ⟨es, hfit, ⟨rest, hrest⟩, fun r len c' h => ha ⟨r, len, c', h⟩⟩

theorem PendStopW.toT {C : WalCodec} {Mr : WalMarshal} {img : List w8} {off : Nat} {c : w32}
    {T : WalRec → Prop} (h : PendStopW C Mr img off c T) : PendStopT C Mr img off c := by
  obtain ⟨es, hf, hp, hs, -⟩ := h
  exact ⟨es, hf, hp, hs⟩

/-- **The dichotomy, for `tailStop`'s stage-3 form.** -/
theorem pendStopW_dichotomy {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {img : List w8} {off : Nat}
    {c : w32} {T : WalRec → Prop} (h : PendStopW C Mr img off c T) : TornAt C img off c ∨ PendStop C Mr img off c :=
  pendStopT_dichotomy hC h.toT

/-- **Not torn, `tailStop`'s stage-3 form is today's `PendStop`.** -/
theorem PendStopW.strong {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {img : List w8} {off : Nat}
    {c : w32} {T : WalRec → Prop} (h : PendStopW C Mr img off c T) (hn : ¬ TornAt C img off c) : PendStop C Mr img off c :=
  (pendStopW_dichotomy hC h).resolve_left hn

/-- **Today's tail is not torn**: after the pending run the reader accepts nothing, and the run's
records are entries. -/
theorem pendStop_not_tornAt {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {img : List w8} {off : Nat}
    {c : w32} (h : PendStop C Mr img off c) : ¬ TornAt C img off c := by
  obtain ⟨es, hfit, ⟨rest, hrest⟩, hstop⟩ := h
  rintro ⟨y, hy, h0⟩
  rw [walDecodeFrom_pend hC hfit hrest.symm, walDecodeFrom_unfold] at hy
  have hstop' := hstop
  split at hy
  · simp only [List.append_nil] at hy
    have ht := typOk_chainRecs C c (pendDs Mr es) (dsTyp_pendDs Mr es) y hy
    simp only [TypOk, h0] at ht
    simp at ht
  · rename_i r len c' heq
    exact absurd heq (hstop' r len c')

/-- **Zeros (any number of them) read as no record**: the end, or `shortLen` for fewer than 8. -/
theorem walDecodeFrom_zeros_recs (C : WalCodec) {last : Bool} {bs : List w8} {off z : Nat} {c : w32}
    (hbs : bs.drop off = List.replicate z (0#8)) : (walDecodeFrom C last bs off c).recs = [] := by
  by_cases hz : z = 0 ∨ 8 ≤ z
  · rw [walDecodeFrom_zeros C hz hbs]
  · have hs : decStep C last bs off c = .stop .shortLen := by
      unfold decStep
      simp only [hbs, List.length_replicate]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [walDecodeFrom_unfold, hs]

/-- **A zeroed tail is not torn** (F-Z, `TailZeros`: past `z0` the old image is zeros, so the reader
accepts nothing there; design §9.5). -/
theorem tailZeros_not_tornAt (C : WalCodec) {lay : WalLay} (h : TailZeros lay) (c : w32) :
    ¬ TornAt C lay.old lay.z0 c := by
  rintro ⟨y, hy, -⟩
  have hbs : lay.old.drop lay.z0 = List.replicate (lay.old.length - lay.z0) (0#8) := by
    apply List.ext_getElem (by simp)
    intro n h1 h2
    have := h (lay.z0 + n) (by omega) (by simp at h1; omega)
    simp only [List.getElem_drop, List.getElem_replicate]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show lay.z0 + n < lay.old.length by simp at h1; omega)] using this
  rw [walDecodeFrom_zeros_recs C hbs] at hy
  simp at hy

theorem tailZeros_not_tailTorn (C : WalCodec) (Mr : WalMarshal) {d : WalDur} {lay : WalLay}
    (h : TailZeros lay) : ¬ TailTorn C Mr d lay :=
  fun ⟨_, ht⟩ => tailZeros_not_tornAt C h _ ht

/-- **The reader of the last segment, after the history's frames, ends at a hard stop** (an error `Decode` returns
that is not `io.ErrUnexpectedEOF`) **or meets a `Type`-0 record** (F12 (D1), 2026-12-10; ledger, "the WAL reader's
soft-stop hole"): nothing appended this generation (`z0` is the end of the segments' streams), and from `z0` at the
chain's CRC the reader of the crash bytes `lay.old` accepts a type-0 record (`TornAt`) or stops other than at the end
with a stop `errors.Is` does not take for `io.ErrUnexpectedEOF`. A function of the generation's crash bytes, fixed until
it writes the last segment (as `TailTorn`). -/
def TailHard (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (lay : WalLay) : Prop :=
  lay.z0 = (segStream C Mr d lay.cuts lay.cuts.length).length ∧
  let c0 := chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts))
  (TornAt C lay.old lay.z0 c0 ∨
   ((walDecodeFrom C true lay.old lay.z0 c0).stop ≠ .eof ∧
    (walDecodeFrom C true lay.old lay.z0 c0).stop.unexpectedEOF = false))

/-- **The reader from `off` at chain value `c` ends at a hard stop and accepts no `Type`-0 record** (F12 (D1)): the
handle form of `TailHard ∧ ¬ TailTorn` (`HardHandle`), refuted by what `Repair` and `ReadAll` read before they write. -/
def HardRd (C : WalCodec) (img : List w8) (off : Nat) (c : w32) : Prop :=
  ¬ TornAt C img off c ∧ (walDecodeFrom C true img off c).stop ≠ .eof ∧
    (walDecodeFrom C true img off c).stop.unexpectedEOF = false

/-- **The reader's stop from `(off, c)` is soft** (F12 (D1)): the end, or a stop `errors.Is` takes for
`io.ErrUnexpectedEOF`. -/
def RepSoft (C : WalCodec) (bs : List w8) (off : Nat) (c : w32) : Prop :=
  (walDecodeFrom C true bs off c).stop = .eof ∨ (walDecodeFrom C true bs off c).stop.unexpectedEOF = true

/-- **No hard stop past frames whose end reads soft.** -/
theorem not_hardRd_of_frames {C : WalCodec} (hC : C.Ok) {img : List w8} {off : Nat} {c : w32}
    {rs : List WalRec} {rest : List w8} (hfit : RecsFit C rs) (hch : ChainOk C c rs)
    (hrest : img.drop off = recFrames C rs ++ rest)
    (hs : RepSoft C img (off + (recFrames C rs).length) (chainEnd C c rs)) : ¬ HardRd C img off c := by
  rintro ⟨-, h1, h2⟩
  rw [walDecodeFrom_frames hC rs hfit hch hrest] at h1 h2
  simp only at h1 h2
  unfold RepSoft at hs
  rcases hs with h | h
  · exact h1 h
  · rw [h] at h2; exact Bool.noConfusion h2

theorem TailTorn.toHard {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay}
    (h : TailTorn C Mr d lay) : TailHard C Mr d lay :=
  ⟨h.1, Or.inl h.2⟩

/-- **A zeroed tail is not hard** (F-Z: past `z0` the reader meets zeros, the end or a short length word, a soft
stop). -/
theorem tailZeros_not_tailHard (C : WalCodec) (Mr : WalMarshal) {d : WalDur} {lay : WalLay}
    (h : TailZeros lay) : ¬ TailHard C Mr d lay := by
  rintro ⟨-, ht | ⟨hs, hu⟩⟩
  · exact tailZeros_not_tornAt C h _ ht
  · have hbs : lay.old.drop lay.z0 = List.replicate (lay.old.length - lay.z0) (0#8) := by
      apply List.ext_getElem (by simp)
      intro n h1 h2
      have := h (lay.z0 + n) (by omega) (by simp at h1; omega)
      simp only [List.getElem_drop, List.getElem_replicate]
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show lay.z0 + n < lay.old.length by simp at h1; omega)] using this
    generalize hz : lay.old.length - lay.z0 = z at hbs
    by_cases hz' : z = 0 ∨ 8 ≤ z
    · rw [walDecodeFrom_zeros C hz' hbs] at hs
      exact hs rfl
    · have hst : decStep C true lay.old lay.z0
          (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts))) = .stop .shortLen := by
        unfold decStep
        simp only [hbs, List.length_replicate]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [walDecodeFrom_unfold, hst] at hu
      simp [WalStop.unexpectedEOF] at hu

/-- **No record of the history has type 0** (design Q5: a torn type is never among the history's
frames). -/
theorem histRec_typ_ne_zero (C : WalCodec) (Mr : WalMarshal) (md : List w8) (Ss : List WalHist) :
    ∀ r ∈ recsOfSegs C Mr md Ss, r.typ ≠ 0#64 := by
  intro r hr h0
  have ht := typOk_recsOfSegs C Mr md Ss r hr
  simp only [TypOk, h0] at ht
  simp at ht

/-- A monadic fold over `Except` that meets an element on which every step fails fails. -/
theorem foldlM_except_error {α β ε : Type _} (f : β → α → Except ε β) (P : α → Prop)
    (hP : ∀ b a, P a → ∃ e, f b a = .error e) :
    ∀ (l : List α) (b : β), (∃ a ∈ l, P a) → ∃ e, l.foldlM f b = .error e := by
  intro l
  induction l with
  | nil => intro b ⟨a, ha, _⟩; cases ha
  | cons a l ih =>
    intro b ⟨x, hx, hPx⟩
    simp only [List.foldlM_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨e, he⟩ := hP b x hPx
      exact ⟨e, by rw [he]; rfl⟩
    · cases hf : f b a with
      | error e => exact ⟨e, rfl⟩
      | ok b' => exact ih b' ⟨x, hx, hPx⟩

/-- `ReadAll`'s step fails on a record of type 0 (`default`: "unexpected block type", wal.go:756). -/
theorem raStepP_typ0 (U : WalUnmarshal) (s : w64 × w64) (sp : RAState × List EntryM) (d : List w8) :
    ∃ e, raStepP U s sp (0#64, d) = .error e := by
  have hne : ¬ ((0#64, d).1 = entryType) := by simp [entryType]
  unfold raStepP
  rw [ite_eq_right hne]
  cases flushP s sp.1 sp.2 with
  | error x => exact ⟨x, rfl⟩
  | ok st1 =>
    refine ⟨.unexpectedType, ?_⟩
    simp only
    unfold raStep
    simp [entryType, stateType, metadataType, crcType, snapshotType, snapDropType]

/-- **`ReadAll` fails on records holding one of type 0** (design §2.5: the torn branch of `ReadAll` is
its error arm). -/
theorem readAllFoldP_typ0 (U : WalUnmarshal) (s : w64 × w64) (write : Bool) (recs : List WalRec)
    (stop : WalStop) (h : ∃ y ∈ recs, y.typ = 0#64) :
    ∃ e, readAllFoldP U s write recs stop = .error e := by
  obtain ⟨y, hy, h0⟩ := h
  obtain ⟨e, he⟩ := foldlM_except_error (raStepP U s) (fun p => p.1 = 0#64)
    (fun sp p hp => by obtain ⟨t, dd⟩ := p; simp only at hp; subst hp; exact raStepP_typ0 U s sp dd)
    (recs.map (fun r => (r.typ, r.data))) (raInit, [])
    ⟨(y.typ, y.data), List.mem_map.mpr ⟨y, hy, rfl⟩, h0⟩
  exact ⟨e, by unfold readAllFoldP; rw [he]; rfl⟩

/-- **`TornAt` reads the image from `off` on only.** -/
theorem tornAt_congr {C : WalCodec} {img img' : List w8} {off : Nat} {c : w32}
    (hd : img'.drop off = img.drop off) (hl : off ≤ img.length) (hl' : off ≤ img'.length)
    (h : TornAt C img off c) : TornAt C img' off c := by
  have hlen : img'.length = img.length := by
    have h1 := congrArg List.length hd
    simp only [List.length_drop] at h1; omega
  have hq : ∀ q, off ≤ q → img'.drop q = img.drop q := fun q hq => by
    have e1 : img'.drop q = (img'.drop off).drop (q - off) := by
      rw [List.drop_drop]; congr 1; omega
    have e2 : img.drop q = (img.drop off).drop (q - off) := by
      rw [List.drop_drop]; congr 1; omega
    rw [e1, e2, hd]
  unfold TornAt
  rw [walDecodeFrom_congr_ge C true off c hlen hq]
  exact h

/-! ### The reader on a truncated image (W1 Type bytes §15.3, `Repair`'s truncate) -/

/-- **An accepted step's frame length is the frame header's** (`8 + recBytes + padBytes`). -/
theorem decStep_accept_len {C : WalCodec} {last : Bool} {bs : List w8} {off : Nat} {c : w32}
    {r : WalRec} {len : Nat} {c' : w32} (h : decStep C last bs off c = .accept r len c') :
    len = 8 + (decodeFrameSize (leToU64 ((bs.drop off).take 8))).1 +
      (decodeFrameSize (leToU64 ((bs.drop off).take 8))).2 := by
  unfold decStep at h
  simp only at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · split at h <;> cases h; rfl
  · split at h; · cases h
    cases h; rfl

/-- **An accepted step within a prefix is accepted on the prefix** (`decStep_append`'s converse). -/
theorem decStep_of_append {C : WalCodec} {last : Bool} {img zs : List w8} {off : Nat} {c : w32}
    {r : WalRec} {len : Nat} {c' : w32} (h : decStep C last (img ++ zs) off c = .accept r len c')
    (hle : off + len ≤ img.length) : decStep C last img off c = .accept r len c' := by
  have hb := decStep_rec_bound h
  have hlen := decStep_accept_len h
  have hr : (img ++ zs).drop off = img.drop off ++ zs := List.drop_append_of_le_length (by omega)
  have hl : (img.drop off).length = img.length - off := List.length_drop
  have ht8 : (img.drop off ++ zs).take 8 = (img.drop off).take 8 :=
    List.take_append_of_le_length (by omega)
  rw [hr, ht8] at hlen
  have hd8 : (img.drop off ++ zs).drop 8 = (img.drop off).drop 8 ++ zs :=
    List.drop_append_of_le_length (by omega)
  have hd : ((img.drop off ++ zs).drop 8).take
        ((decodeFrameSize (leToU64 ((img.drop off).take 8))).1 +
         (decodeFrameSize (leToU64 ((img.drop off).take 8))).2) =
      ((img.drop off).drop 8).take
        ((decodeFrameSize (leToU64 ((img.drop off).take 8))).1 +
         (decodeFrameSize (leToU64 ((img.drop off).take 8))).2) := by
    rw [hd8]; exact List.take_append_of_le_length (by simp only [List.length_drop]; omega)
  unfold decStep at h ⊢
  simp only at h ⊢
  rw [hr, ht8] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i h3
  split at h; · cases h
  split at h; · cases h
  rw [if_neg (by omega), if_neg (by omega), if_neg h3, if_neg (by omega), if_neg (by omega), ← hd]
  exact h

/-- **The reader's end offset is at or past its start.** -/
theorem walDecodeFrom_off_ge (C : WalCodec) (last : Bool) (bs : List w8) (off : Nat) (c : w32) :
    off ≤ (walDecodeFrom C last bs off c).off := by
  rw [walDecodeFrom_unfold]
  split
  · exact Nat.le_refl _
  · rename_i r len c' h
    have hb := decStep_rec_bound h
    have := walDecodeFrom_off_ge C last bs (off + len) c'
    simp only; omega
termination_by bs.length - off
decreasing_by have := decStep_rec_bound ‹_›; omega

/-- **Truncating the image at or past the reader's end keeps its records** (`Repair`'s truncate at
`lastOffset`: `tornOk_repair`). -/
theorem walDecodeFrom_take_stop (C : WalCodec) (last : Bool) (img : List w8) (off : Nat) (c : w32)
    {t : Nat} (ht : (walDecodeFrom C last img off c).off ≤ t) :
    (walDecodeFrom C last (img.take t) off c).recs = (walDecodeFrom C last img off c).recs := by
  have hsplit : img = img.take t ++ img.drop t := (List.take_append_drop t img).symm
  rw [walDecodeFrom_unfold C last img] at ht ⊢
  cases hs : decStep C last img off c with
  | stop s =>
    -- `img` stops at `off`: the prefix accepts nothing there either
    simp only
    rw [walDecodeFrom_unfold]
    cases ha : decStep C last (img.take t) off c with
    | stop s' => rfl
    | accept r len c' =>
      exfalso
      have := decStep_append (img.drop t) ha
      rw [← hsplit, hs] at this
      cases this
  | accept r len c' =>
    rw [hs] at ht
    simp only at ht ⊢
    have hb := decStep_rec_bound hs
    have hge := walDecodeFrom_off_ge C last img (off + len) c'
    have ha' : decStep C last (img.take t) off c = .accept r len c' := by
      apply decStep_of_append (zs := img.drop t) (by rw [← hsplit]; exact hs)
      simp only [List.length_take]; omega
    rw [walDecodeFrom_unfold C last (img.take t), ha']
    simp only
    rw [walDecodeFrom_take_stop C last img (off + len) c' ht]
termination_by img.length - off
decreasing_by have := decStep_rec_bound ‹_›; omega

/-- **The reader of a prefix of the image reads a prefix of its records** (every record accepted in the prefix is
accepted in the image, `decStep_append`). -/
theorem walDecodeFrom_take_recs (C : WalCodec) (last : Bool) (img : List w8) (off : Nat) (c : w32) (t : Nat) :
    ∃ ys, (walDecodeFrom C last img off c).recs = (walDecodeFrom C last (img.take t) off c).recs ++ ys := by
  have hsplit : img = img.take t ++ img.drop t := (List.take_append_drop t img).symm
  rw [walDecodeFrom_unfold C last (img.take t)]
  cases ha : decStep C last (img.take t) off c with
  | stop s => exact ⟨_, rfl⟩
  | accept r len c' =>
    have hb := decStep_rec_bound ha
    have hs : decStep C last img off c = .accept r len c' := by
      have := decStep_append (img.drop t) ha
      rwa [← hsplit] at this
    obtain ⟨ys, hys⟩ := walDecodeFrom_take_recs C last img (off + len) c' t
    refine ⟨ys, ?_⟩
    rw [walDecodeFrom_unfold C last img, hs]
    simp only [hys, List.cons_append]
termination_by (img.take t).length - off
decreasing_by have := decStep_rec_bound ha; omega

/-- **A tear in a prefix of the image is a tear in the image.** -/
theorem TornAt.of_take {C : WalCodec} {img : List w8} {off : Nat} {c : w32} {t : Nat}
    (h : TornAt C (img.take t) off c) : TornAt C img off c := by
  obtain ⟨y, hy, h0⟩ := h
  obtain ⟨ys, hys⟩ := walDecodeFrom_take_recs C true img off c t
  exact ⟨y, by rw [hys]; exact List.mem_append_left _ hy, h0⟩

/-- **The reader's path** from `(o, c)` to `(o', c')`: a run of records the reader accepts (`Repair`'s
decoder past a torn head, design §24.2: a failed `Unmarshal` may stop it at any point of it). -/
inductive RepPath (C : WalCodec) (bs : List w8) : Nat → w32 → Nat → w32 → Prop where
  | refl (o : Nat) (c : w32) : RepPath C bs o c o c
  | step {o : Nat} {c : w32} {r : WalRec} {len : Nat} {c1 : w32} {o' : Nat} {c' : w32} :
      decStep C true bs o c = .accept r len c1 → RepPath C bs (o + len) c1 o' c' → RepPath C bs o c o' c'

theorem RepPath.snoc {C : WalCodec} {bs : List w8} {o o' : Nat} {c c' c1 : w32} {r : WalRec} {len : Nat}
    (h : RepPath C bs o c o' c') (ha : decStep C true bs o' c' = .accept r len c1) :
    RepPath C bs o c (o' + len) c1 := by
  induction h with
  | refl o c => exact .step ha (.refl _ _)
  | step hs _ ih => exact .step hs (ih ha)

theorem RepPath.le {C : WalCodec} {bs : List w8} {o o' : Nat} {c c' : w32} (h : RepPath C bs o c o' c') :
    o ≤ o' ∧ (o ≤ bs.length → o' ≤ bs.length) := by
  induction h with
  | refl => exact ⟨Nat.le_refl _, id⟩
  | step hs _ ih =>
    have hb := decStep_rec_bound hs
    exact ⟨by omega, fun _ => ih.2 hb.2⟩

/-- At the end of the image the reader accepts nothing. -/
theorem decStep_end_ne (C : WalCodec) (last : Bool) {bs : List w8} {o : Nat} {c : w32} (ho : bs.length ≤ o)
    (r : WalRec) (len : Nat) (c' : w32) : decStep C last bs o c ≠ .accept r len c' := by
  intro h; have := decStep_rec_bound h; omega

/-- **Truncating the image at a point of the reader's path**: the reader of the prefix reads the path's
records and stops at its end; they are a prefix of the image's records (design §24.2 (3)). -/
theorem walDecodeFrom_take_path {C : WalCodec} {bs : List w8} {o o' : Nat} {c c' : w32}
    (h : RepPath C bs o c o' c') (ho : o ≤ bs.length) :
    ∃ ys, (walDecodeFrom C true bs o c).recs = (walDecodeFrom C true (bs.take o') o c).recs ++ ys := by
  have hle := h.le
  have ho' := hle.2 ho
  induction h with
  | refl o c =>
    refine ⟨(walDecodeFrom C true bs o c).recs, ?_⟩
    rw [walDecodeFrom_unfold C true (bs.take o)]
    cases ha : decStep C true (bs.take o) o c with
    | stop s => rfl
    | accept r len c1 => exact absurd ha (decStep_end_ne C true (by simp only [List.length_take]; omega) r len c1)
  | @step o c r len c1 o' c' hs hp ih =>
    have hb := decStep_rec_bound hs
    have hp' := hp.le
    obtain ⟨ys, hys⟩ := ih hb.2 hp' ho'
    have ha' : decStep C true (bs.take o') o c = .accept r len c1 := by
      apply decStep_of_append (zs := bs.drop o') (by rw [List.take_append_drop]; exact hs)
      simp only [List.length_take]; omega
    refine ⟨ys, ?_⟩
    rw [walDecodeFrom_unfold C true bs, hs, walDecodeFrom_unfold C true (bs.take o'), ha']
    simp only [hys, List.cons_append]

/-- **`StopAt` survives truncating the image.** -/
theorem StopAt.take {C : WalCodec} {bs : List w8} {o : Nat} {c : w32} (h : StopAt C true bs o c) (t : Nat) :
    StopAt C true (bs.take t) o c := by
  intro r len c' ha
  have := decStep_append (bs.drop t) ha
  rw [List.take_append_drop] at this
  exact h r len c' this

/-- **`HeadAt` survives truncating the image**: a record accepted on the prefix is accepted on the image,
and its frame, the torn head's, lies within the prefix. -/
theorem HeadAt.take {C : WalCodec} {bs : List w8} {o : Nat} {c : w32} (h : HeadAt C bs o c) (t : Nat) :
    HeadAt C (bs.take t) o c := by
  intro r len c' ha
  have hb := decStep_rec_bound ha
  have ha' := decStep_append (bs.drop t) ha
  rw [List.take_append_drop] at ha'
  obtain ⟨y, h1, h2, h3, rest, hbs⟩ := h r len c' ha'
  refine ⟨y, h1, h2, h3, ?_⟩
  have hl := decStep_accept_len ha'
  have hfit : ((C.encRec y).set 1 0#8).length < 2 ^ 56 := by rw [List.length_set]; exact h3
  have htake : (bs.drop o).take 8 = u64Le (encodeFrameSize ((C.encRec y).set 1 0#8).length).1 := by
    rw [← hbs]; simp only [frame, List.append_assoc]
    exact List.take_left' (u64Le_length _)
  rw [htake, u64Le_to_word, decodeFrameSize_encode _ hfit] at hl
  simp only [List.length_take] at hb
  rw [List.drop_take, List.prefix_take_iff]
  refine ⟨⟨rest, hbs⟩, ?_⟩
  rw [frame_length]; omega

/-- **`Typ89` survives truncating the image at a point of the reader's path**: the prefix's reader
takes the path's frames (each byte the image's or 0) and stops at its end (all zero there). -/
theorem Typ89.take_path {C : WalCodec} {bs : List w8} {o o' : Nat} {c c' : w32}
    (h : RepPath C bs o c o' c') (ho : o ≤ bs.length) (h89 : Typ89 C bs o c) :
    Typ89 C (bs.take o') o c := by
  have hle := h.le
  have ho' := hle.2 ho
  have hv : ∀ i, (bs.take o').getD i 0 = bs.getD i 0 ∨ (bs.take o').getD i 0 = 0#8 := fun i => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
    split <;> simp
  induction h with
  | refl o c =>
    have hd : ∀ r len c1, decStep C true (bs.take o) o c ≠ .accept r len c1 :=
      decStep_end_ne C true (by simp only [List.length_take]; omega)
    cases hs : decStep C true (bs.take o) o c with
    | accept r len c1 => exact absurd hs (hd r len c1)
    | stop s =>
      refine Typ89.of_stop hs (.inl fun j _ => ?_)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
      rw [if_neg (by omega)]; rfl
  | @step o c r len c1 o' c' hs hp ih =>
    have hb := decStep_rec_bound hs
    have hp' := hp.le
    have ha' : decStep C true (bs.take o') o c = .accept r len c1 := by
      apply decStep_of_append (zs := bs.drop o') (by rw [List.take_append_drop]; exact hs)
      simp only [List.length_take]; omega
    exact Typ89.cons ha' (Typ89At.mono (fun j _ => hv (o + j)) h89.head)
      (ih hb.2 (h89.next hs) hp' ho' hv)

/-- **`PendStopW` on a prefix ending on the reader's path** past the run's end (`Repair`'s truncate). -/
theorem PendStopW.take_path {C : WalCodec} {Mr : WalMarshal} {T : WalRec → Prop} {bs : List w8}
    {off : Nat} {c : w32} {es : List EntryM} (hfit : RecsFit C (chainRecs C c (pendDs Mr es)))
    (hpre : recFrames C (chainRecs C c (pendDs Mr es)) <+: bs.drop off)
    (hstop : StopAt C true bs (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
      (crcAfter C c (pendDs Mr es)))
    (hrest : RestEnc C Mr bs (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
      (crcAfter C c (pendDs Mr es)) T)
    (hhead : HeadAt C bs (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
      (crcAfter C c (pendDs Mr es)))
    (h89 : Typ89 C bs (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
      (crcAfter C c (pendDs Mr es)))
    {tg : Nat} {c' : w32}
    (hp : RepPath C bs (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
      (crcAfter C c (pendDs Mr es)) tg c')
    (hle : off ≤ bs.length) : PendStopW C Mr (bs.take tg) off c T := by
  obtain ⟨t, ht⟩ := hpre
  have hfe : off + (recFrames C (chainRecs C c (pendDs Mr es))).length ≤ bs.length := by
    have := congrArg List.length ht; simp only [List.length_append, List.length_drop] at this; omega
  have htg := hp.le
  refine ⟨es, hfit, ?_, StopAt.take hstop tg, ?_, HeadAt.take hhead tg,
    Typ89.take_path hp (by omega) h89⟩
  · refine ⟨t.take (tg - off - (recFrames C (chainRecs C c (pendDs Mr es))).length), ?_⟩
    rw [List.drop_take, ← ht]
    have e : tg - off = (recFrames C (chainRecs C c (pendDs Mr es))).length +
        (tg - off - (recFrames C (chainRecs C c (pendDs Mr es))).length) := by omega
    rw [e, List.take_length_add_append, Nat.add_sub_cancel_left]
  · intro y hy
    obtain ⟨ys, hys⟩ := walDecodeFrom_take_path hp hfe
    exact hrest y (by rw [hys]; exact List.mem_append_left _ hy)

/-- `ReadAll`'s loop step fails on a record of type 0 (`default`, wal.go:756). -/
theorem raStep_typ0 (U : WalUnmarshal) (s : w64 × w64) (st : RAState) (d : List w8) :
    ∃ e, raStep U s st (0#64, d) = .error e := by
  refine ⟨.unexpectedType, ?_⟩
  unfold raStep
  simp [entryType, stateType, metadataType, crcType, snapshotType, snapDropType]

/-- **A successful run of `ReadAll`'s loop met no record of type 0.** -/
theorem foldlM_raStep_typ_ne {U : WalUnmarshal} {s : w64 × w64} {recs : List WalRec} {b st : RAState}
    (h : (recs.map (fun r => (r.typ, r.data))).foldlM (raStep U s) b = .ok st) :
    ∀ r ∈ recs, r.typ ≠ 0#64 := by
  intro y hy h0
  obtain ⟨e, he⟩ := foldlM_except_error (raStep U s) (fun p => p.1 = 0#64)
    (fun sp p hp => by obtain ⟨t, dd⟩ := p; simp only at hp; subst hp; exact raStep_typ0 U s sp dd)
    (recs.map (fun r => (r.typ, r.data))) b ⟨(y.typ, y.data), List.mem_map.mpr ⟨y, hy, rfl⟩, h0⟩
  rw [h] at he; cases he

/-- **An exact tail's values from the write position on are `old`'s** (`TailLast`'s `ByteOk`: the bytes
at and past `wr` are not written, not synced; `|bs| = |old|`). -/
theorem drop_vals_of_tailLast {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {g : SegG}
    (hT : TailLast C Mr d lay g) : (g.bs.map (·.1)).drop lay.wr = lay.old.drop lay.wr := by
  obtain ⟨hso, -, hlen, -, hB, -⟩ := hT
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    simp only [List.length_drop, List.length_map] at h1
    simp only [List.getElem_drop, List.getElem_map]
    have hx : g.bs[lay.wr + i]? = some (g.bs[lay.wr + i]'(by omega)) := List.getElem?_eq_getElem _
    have h := hB _ _ hx
    rw [decide_eq_false (show ¬ (lay.wr + i < lay.wr) by omega),
      decide_eq_false (show ¬ (lay.wr + i < lay.so) by omega)] at h
    rw [h.val_unw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl

/-- **A torn layout's last file is torn at the write position** (`TailLast`: its values from `wr` on
are `old`'s; `TailTorn`'s `z0` is the stream's end, `wr`). -/
theorem tornAt_of_tailLast {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {g : SegG}
    (hT : TailLast C Mr d lay g) (hS : lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length)
    (ht : TailTorn C Mr d lay) :
    TornAt C (g.bs.map (·.1)) lay.wr
      (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts))) := by
  obtain ⟨hz0, htn⟩ := ht
  have hdv := drop_vals_of_tailLast hT
  obtain ⟨-, -, hlen, hwo, -⟩ := hT
  rw [hz0, ← hS] at htn
  exact tornAt_congr hdv (by omega) (by simp; omega) htn

/-- **`HardRd` reads the image from `off` on only** (F12 (D1)). -/
theorem hardRd_congr {C : WalCodec} {img img' : List w8} {off : Nat} {c : w32}
    (hd : img'.drop off = img.drop off) (hl : off ≤ img.length) (hl' : off ≤ img'.length)
    (h : HardRd C img off c) : HardRd C img' off c := by
  have hlen : img'.length = img.length := by
    have h1 := congrArg List.length hd
    simp only [List.length_drop] at h1; omega
  have hq : ∀ q, off ≤ q → img'.drop q = img.drop q := fun q hq => by
    have e1 : img'.drop q = (img'.drop off).drop (q - off) := by
      rw [List.drop_drop]; congr 1; omega
    have e2 : img.drop q = (img.drop off).drop (q - off) := by
      rw [List.drop_drop]; congr 1; omega
    rw [e1, e2, hd]
  have e := walDecodeFrom_congr_ge C true off c hlen hq
  refine ⟨fun ht => h.1 (tornAt_congr hd.symm hl' hl ht), ?_, ?_⟩
  · rw [e]; exact h.2.1
  · rw [e]; exact h.2.2

/-- **A hard, not torn, idle tail reads hard from its last segment's values** (F12 (D1); `tornAt_of_tailLast`'s
twin). -/
theorem hardRd_of_tailLast {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {g : SegG}
    (hT : TailLast C Mr d lay g) (hS : lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length)
    (hh : TailHard C Mr d lay) (hnt : ¬ TailTorn C Mr d lay) :
    HardRd C (g.bs.map (·.1)) lay.wr
      (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts))) := by
  obtain ⟨hz0, hk⟩ := hh
  have hr : HardRd C lay.old lay.z0
      (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts))) := by
    rcases hk with ht | hs
    · exact absurd ⟨hz0, ht⟩ hnt
    · exact ⟨fun ht => hnt ⟨hz0, ht⟩, hs.1, hs.2⟩
  have hdv := drop_vals_of_tailLast hT
  obtain ⟨-, -, hlen, hwo, -⟩ := hT
  rw [hz0, ← hS] at hr
  exact hardRd_congr hdv (by omega) (by simp; omega) hr

end torn

end WalFs
end EtcdGrove
end Perennial
