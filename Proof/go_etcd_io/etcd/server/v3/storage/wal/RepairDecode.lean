/- Lean-first (no Rocq counterpart).

# What `Repair`'s reader reads from the last segment (pure; law L2 of `wal.Repair`, W7 of `notes/wal-fsext-plan.md`)

`Repair` (S/repair.go:30-106) reads the WAL's last segment alone, with a fresh decoder (offset 0, CRC 0),
in the readers' loop (`Decode`, then on a CRC record `LastCRC`, `Validate` against a nonzero CRC and
`UpdateCRC`: `ReaderRun`'s steps), and on `io.ErrUnexpectedEOF` truncates the segment at `LastOffset()`,
the offset of the frame the failing `Decode` started at. The truncation removes no record of the
history when every stop is at the end of the segment's frames: law L2.

* `RepairFile C bs rs`: the file `bs` starts with the frames of `rs`, a CRC chain from 0, and the
  reader accepts nothing at their end at the chain's CRC.
* `RepairAt C bs rs off c`: the loop invariant, the decoder at the end of a prefix of `rs` at the chain's
  CRC after it, or, past a torn (`Type`-0) head, on the reader's path (`RepPath`) from the frames' end.
* `repairAt_ok`, `repairAt_stop`, `repairAt_fail`: a record step keeps the invariant (the file not
  dropped); a stop (`goDecode`'s `.stop`) and a failed `proto.Unmarshal` (`GoFail`) happen only at the
  end of the frames, or past a torn head on the reader's path (`RepairEnd`: a failed `Unmarshal` may
  come anywhere a frame's data is no record's encoding, design §24.2).
* `walRepairFile`: the last segment of a WAL with no resize window on its tail and its stream all
  written (`TailIdle`'s `TailExact` and `wr = |stream|`) is a `RepairFile` whose frames end at `wr`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllFiles
public import Proof.go_etcd_io.etcd.server.v3.storage.WalEncDecoder
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TailCrashPend

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Fs WalEnc go_etcd_io.raft.v3

set_option autoImplicit false

section repair
variable [GooseExts]

/-- **What `Repair`'s reader reads** (see the file header). -/
structure RepairFile (C : WalCodec) (bs : List w8) (rs : List WalRec) : Prop where
  fit : RecsFit C rs
  chain : ChainOk C 0#32 rs
  pre : recFrames C rs <+: bs
  typ : ∀ y ∈ rs, y.typ ≠ 0#64
  stop : StopAt C true bs (recFrames C rs).length (chainEnd C 0#32 rs)
  /-- a record the reader accepts at the frames' end is a torn head (design §27.3 item 2) -/
  head : HeadAt C bs (recFrames C rs).length (chainEnd C 0#32 rs)

/-- **The reader accepts a record at the end of a `RepairFile`'s frames** (of type 0, by `RepairFile.stop`: a
torn `Type` byte, design §12; `walRepairFile`: the layout's `TailTorn`). -/
def RepairTorn (C : WalCodec) (bs : List w8) (rs : List WalRec) : Prop :=
  ∃ r len c', decStep C true bs (recFrames C rs).length (chainEnd C 0#32 rs) = .accept r len c'

/-- **The loop invariant** (see the file header): the decoder at the end of a prefix of `rs` at the chain's CRC
after it, or, past a torn head, on the reader's path from the frames' end (design §24.2). -/
def RepairAt (C : WalCodec) (bs : List w8) (rs : List WalRec) (off : Nat) (c : w32) : Prop :=
  (∃ xs ys, rs = xs ++ ys ∧ off = (recFrames C xs).length ∧ c = chainEnd C 0#32 xs) ∨
    (RepairTorn C bs rs ∧ RepPath C bs (recFrames C rs).length (chainEnd C 0#32 rs) off c)

/-- **Where `Repair` may truncate** (a stop or a failed `Unmarshal`): at the end of the frames when they are
not torn, or, past a torn head, at a point of the reader's path past the head, so that the truncated file is
still torn (design §24.2, §27.3 item 2). -/
def RepairEnd (C : WalCodec) (bs : List w8) (rs : List WalRec) (off : Nat) (c : w32) : Prop :=
  (off = (recFrames C rs).length ∧ ¬ RepairTorn C bs rs) ∨
    (RepairTorn C bs rs ∧ RepPath C bs (recFrames C rs).length (chainEnd C 0#32 rs) off c ∧
      TornAt C (bs.take off) (recFrames C rs).length (chainEnd C 0#32 rs))

/-- **Where `Repair` truncates, with the stop's kind** (F12 (D1)): `RepairEnd`, and when the frames are not torn,
the decoder at the chain's CRC after them, its reader's stop soft (`Repair` truncates only when
`errors.Is(err, io.ErrUnexpectedEOF)` answers `true`, which a hard stop's error does not). -/
def RepairEndS (C : WalCodec) (bs : List w8) (rs : List WalRec) (off : Nat) (c : w32) : Prop :=
  RepairEnd C bs rs off c ∧ (¬ RepairTorn C bs rs → c = chainEnd C 0#32 rs ∧ RepSoft C bs off c)

theorem repairAt_start (C : WalCodec) (bs : List w8) (rs : List WalRec) : RepairAt C bs rs 0 0#32 :=
  .inl ⟨[], rs, rfl, rfl, rfl⟩

/-- `goDecode` on one file. -/
theorem goDecode_one (C : WalCodec) (bs : List w8) (off : Nat) (c : w32) :
    goDecode C [bs] off c =
      match decRecStep C true bs off c with
      | .eof => .stop .eof [] off c
      | .stop s c' => .stop s [bs] off c'
      | .accept r len c' => .ok r [bs] (off + len) c' := by
  simp only [goDecode, List.isEmpty_nil]
  cases decRecStep C true bs off c <;> rfl

/-- The file past the frames of a prefix `xs` of `rs`: the frames of the rest, then more. -/
theorem repairFile_drop {C : WalCodec} {bs : List w8} {rs xs ys : List WalRec}
    (hf : RepairFile C bs rs) (hrs : rs = xs ++ ys) :
    ∃ t, bs.drop (recFrames C xs).length = recFrames C ys ++ t := by
  obtain ⟨t, ht⟩ := hf.pre
  refine ⟨t, ?_⟩
  rw [← ht, hrs, recFrames_append, List.append_assoc]
  exact List.drop_left' rfl

/-- The reader's step accepting the decoder's record (not a CRC record it rejects). -/
theorem decStep_of_recStep {C : WalCodec} {bs : List w8} {off : Nat} {c c1 : w32} {r : WalRec}
    {len : Nat} (hs : decRecStep C true bs off c = .accept r len c1)
    (hok : ¬ (r.typ = crcType ∧ crcRecBad c1 r)) :
    decStep C true bs off c = .accept r len (rdCrc c1 r) := by
  rw [decStep_eq, hs]
  by_cases ht : r.typ = crcType
  · have hc := decRecStep_crc hs ht
    subst hc
    simp only [ht, ite_true, rdCrc]
    rw [ite_eq_right (fun hb => absurd hb (fun hb => hok ⟨ht, hb⟩))]
  · simp only [ht, ite_false, rdCrc]

/-- At a prefix whose rest is not empty, the reader accepts the next record. -/
theorem repairAt_next {C : WalCodec} (hC : C.Ok) {bs : List w8} {rs xs : List WalRec} {y : WalRec}
    {ys : List WalRec} (hf : RepairFile C bs rs) (hrs : rs = xs ++ y :: ys) :
    decStep C true bs (recFrames C xs).length (chainEnd C 0#32 xs) =
      .accept y (frame (C.encRec y)).length (crcNext C (chainEnd C 0#32 xs) y) := by
  obtain ⟨t, ht⟩ := repairFile_drop hf hrs
  rw [recFrames_cons, List.append_assoc] at ht
  have hch := hf.chain
  rw [hrs, chainOk_append] at hch
  exact decStep_frame hC true (hf.fit y (by rw [hrs]; simp)) ht hch.2.1

/-- **A record step keeps the invariant** (the file not dropped). -/
theorem repairAt_ok {C : WalCodec} (hC : C.Ok) {bs : List w8} {rs : List WalRec} {off off1 : Nat}
    {c c1 : w32} {r : WalRec} {fs1 : List (List w8)} (hf : RepairFile C bs rs)
    (ha : RepairAt C bs rs off c) (h : goDecode C [bs] off c = .ok r fs1 off1 c1)
    (hok : ¬ (r.typ = crcType ∧ crcRecBad c1 r)) :
    fs1 = [bs] ∧ RepairAt C bs rs off1 (rdCrc c1 r) := by
  rw [goDecode_one] at h
  split at h
  · cases h
  · cases h
  · rename_i r0 len c0 hs
    injection h with h1 h2 h3 h4
    subst r0 fs1 off1 c0
    have hdec := decStep_of_recStep hs hok
    rcases ha with ⟨xs, ys, hrs, hoff, hc⟩ | ⟨ht, hp⟩
    rotate_left
    · exact ⟨rfl, .inr ⟨ht, hp.snoc hdec⟩⟩
    subst hoff hc
    cases ys with
    | nil =>
      rw [List.append_nil] at hrs; subst hrs
      exact ⟨rfl, .inr ⟨⟨_, _, _, hdec⟩, (RepPath.refl _ _).snoc hdec⟩⟩
    | cons y ys =>
      rw [repairAt_next hC hf hrs] at hdec
      injection hdec with e1 e2 e3
      subst e1 e2
      refine ⟨rfl, .inl ⟨xs ++ [y], ys, by rw [hrs]; simp, ?_, ?_⟩⟩
      · rw [recFrames_append, List.length_append, recFrames_cons, recFrames_nil, List.append_nil]
      · rw [← e3, chainEnd_append]; rfl

/-- **On the torn path past the frames' end, the truncated file is torn** (its first record is the head,
of type 0 by `RepairFile.stop`). -/
theorem repairFile_tornAt_path {C : WalCodec} {bs : List w8} {rs : List WalRec} {off : Nat} {c : w32}
    (hf : RepairFile C bs rs) (hp : RepPath C bs (recFrames C rs).length (chainEnd C 0#32 rs) off c)
    (hlt : (recFrames C rs).length < off) :
    TornAt C (bs.take off) (recFrames C rs).length (chainEnd C 0#32 rs) := by
  have hfe := hf.pre.length_le
  obtain ⟨ys, hys⟩ := walDecodeFrom_take_path hp hfe
  cases hp with
  | refl => omega
  | @step _ _ r len c1 _ _ hs hp' =>
    have hb := decStep_rec_bound hs
    have hl := hp'.le
    have ha' : decStep C true (bs.take off) (recFrames C rs).length (chainEnd C 0#32 rs) = .accept r len c1 := by
      apply decStep_of_append (zs := bs.drop off) (by rw [List.take_append_drop]; exact hs)
      simp only [List.length_take]; have := hl.2 (by omega); omega
    refine ⟨r, ?_, hf.stop r len c1 hs⟩
    rw [walDecodeFrom_unfold, ha']
    exact List.mem_cons_self ..

/-- **No stop and no failure at a torn frames' end**: the reader accepts the head (`RepairTorn`), and
`proto.Unmarshal` decodes it (`RepairFile.head`, `TornHead.not_recFail`). -/
theorem repairTorn_not_stop {C : WalCodec} {bs : List w8} {rs : List WalRec} {s : WalStop}
    {fs' : List (List w8)} {off' : Nat} {c' : w32} (ht : RepairTorn C bs rs) :
    goDecode C [bs] (recFrames C rs).length (chainEnd C 0#32 rs) ≠ .stop s fs' off' c' := by
  obtain ⟨r, len, c1, ha⟩ := ht
  intro h
  rw [goDecode_one] at h
  rw [decStep_eq] at ha
  split at h
  · rename_i hs; rw [hs] at ha; cases ha
  · rename_i s0 c0 hs; rw [hs] at ha; cases ha
  · cases h

/-- **`RepairEnd` from the loop invariant at a torn frames' end, off its start** (the two cases of
`repairAt_stop`/`repairAt_fail` that reach the torn path). -/
theorem repairEnd_of_path {C : WalCodec} {bs : List w8} {rs : List WalRec} {off : Nat} {c : w32}
    (hf : RepairFile C bs rs) (ht : RepairTorn C bs rs)
    (hp : RepPath C bs (recFrames C rs).length (chainEnd C 0#32 rs) off c)
    (hne : ¬ (off = (recFrames C rs).length ∧ c = chainEnd C 0#32 rs)) : RepairEnd C bs rs off c := by
  refine .inr ⟨ht, hp, repairFile_tornAt_path hf hp ?_⟩
  cases hp with
  | refl => exact absurd ⟨rfl, rfl⟩ hne
  | step hs hp' => have := decStep_rec_bound hs; have := hp'.le; omega

/-- **A stop happens only at the end of the frames.** -/
theorem repairAt_stop {C : WalCodec} (hC : C.Ok) {bs : List w8} {rs : List WalRec} {off off' : Nat}
    {c c' : w32} {s : WalStop} {fs' : List (List w8)} (hf : RepairFile C bs rs)
    (ha : RepairAt C bs rs off c) (h : goDecode C [bs] off c = .stop s fs' off' c') :
    RepairEnd C bs rs off c ∧ (¬ RepairTorn C bs rs → c = chainEnd C 0#32 rs) := by
  rcases ha with ⟨xs, ys, hrs, hoff, hc⟩ | ⟨ht, hp⟩
  rotate_left
  · by_cases hst : off = (recFrames C rs).length ∧ c = chainEnd C 0#32 rs
    · obtain ⟨rfl, rfl⟩ := hst; exact absurd h (repairTorn_not_stop ht)
    · exact ⟨repairEnd_of_path hf ht hp hst, fun hn => absurd ht hn⟩
  subst hoff hc
  cases ys with
  | nil =>
    rw [List.append_nil] at hrs
    subst hrs
    by_cases ht : RepairTorn C bs rs
    · exact absurd h (repairTorn_not_stop ht)
    · exact ⟨.inl ⟨rfl, ht⟩, fun _ => rfl⟩
  | cons y ys =>
    have hdec := repairAt_next hC hf hrs
    rw [goDecode_one] at h
    rw [decStep_eq] at hdec
    split at h
    · rename_i hs; rw [hs] at hdec; cases hdec
    · rename_i s0 c0 hs; rw [hs] at hdec; cases hdec
    · cases h

/-- The frame `decodeRecord` hands to `proto.Unmarshal` at a frame the encoder wrote is the record's
encoding (with its padding). -/
theorem decFrame_ofFrame {C : WalCodec} (hC : C.Ok) {bs : List w8} {off : Nat} {r : WalRec}
    {rest : List w8} (hfit : (C.encRec r).length < 2 ^ 56)
    (hbs : bs.drop off = frame (C.encRec r) ++ rest) :
    ∃ data, decFrame bs off = some (data, (C.encRec r).length) ∧
      data.take (C.encRec r).length = C.encRec r := by
  have hn0 : (C.encRec r).length ≠ 0 := by
    intro h; exact hC.enc_ne r (List.length_eq_zero_iff.mp h)
  have hlen : (bs.drop off).length = 8 + (C.encRec r).length + framePad (C.encRec r).length +
      rest.length := by
    rw [hbs, List.length_append, frame_length]
  have hbsl := List.length_drop (l := bs) (i := off)
  have htake : (bs.drop off).take 8 = u64Le (encodeFrameSize (C.encRec r).length).1 := by
    rw [hbs]; simp only [frame, List.append_assoc]
    exact List.take_left' (u64Le_length _)
  have hdrop : (bs.drop off).drop 8 = C.encRec r ++ List.replicate (framePad (C.encRec r).length) (0#8)
      ++ rest := by
    rw [hbs]; simp only [frame, List.append_assoc]
    exact List.drop_left' (u64Le_length _)
  have hdata : ((bs.drop off).drop 8).take ((C.encRec r).length + framePad (C.encRec r).length) =
      C.encRec r ++ List.replicate (framePad (C.encRec r).length) (0#8) := by
    rw [hdrop]; exact List.take_left' (by simp)
  have hfs := decodeFrameSize_encode _ hfit
  have hne := encodeFrameSize_ne_zero _ hfit hn0
  refine ⟨C.encRec r ++ List.replicate (framePad (C.encRec r).length) (0#8), ?_, List.take_left' rfl⟩
  unfold decFrame
  simp only [htake, u64Le_to_word, hfs, hdata]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hne, ite_eq_right (by omega),
    ite_eq_right (by omega)]

/-- **`proto.Unmarshal` does not fail at a torn head**: its bytes are an encoding (`enc_typ0`). -/
theorem TornHead.not_recFail {C : WalCodec} (hC : C.Ok) {bs : List w8} {off : Nat} {last : Bool}
    {s : WalStop} (h : TornHead C bs off) : ¬ RecFail C last bs off s := by
  obtain ⟨y, ht, hn, hfit, rest, hbs⟩ := h
  replace hbs := hbs.symm
  have he := hC.enc_typ0 y ht hn
  rw [he] at hbs
  have hfit' : (C.encRec { y with typ := 0#64 }).length < 2 ^ 56 := by
    rw [← he, List.length_set]; exact hfit
  obtain ⟨data, hd, hdt⟩ := decFrame_ofFrame hC hfit' hbs
  rintro ⟨data', rb, hd', hu, -⟩
  rw [hd] at hd'
  cases hd'
  exact hu _ hdt

/-- **The reader accepts a torn head as its record of `Type` 0** (`dec_typ0`). -/
theorem TornHead.accept_typ {C : WalCodec} (hC : C.Ok) {bs : List w8} {off : Nat} {c : w32}
    (h : TornHead C bs off) {r : WalRec} {len : Nat} {c' : w32}
    (ha : decStep C true bs off c = .accept r len c') : r.typ = 0#64 := by
  obtain ⟨y, ht, hn, hfit, rest, hbs⟩ := h
  replace hbs := hbs.symm
  have hfit' : ((C.encRec y).set 1 0#8).length < 2 ^ 56 := by rw [List.length_set]; exact hfit
  have hn0 : ((C.encRec y).set 1 0#8).length ≠ 0 := by
    rw [List.length_set]; intro h0; exact hC.enc_ne y (List.length_eq_zero_iff.mp h0)
  have hd := decStep_frame_dec hfit' hn0 hbs r len c' ha
  rw [hC.dec_typ0 y ht hfit] at hd
  cases hd
  rfl

/-- **A failed `proto.Unmarshal` happens only at the end of the frames** (the frames before it are
the encoder's, which `Unmarshal` decodes). -/
theorem repairAt_fail {C : WalCodec} (hC : C.Ok) {bs : List w8} {rs : List WalRec} {off off' : Nat}
    {c c' : w32} {s : WalStop} {fs' : List (List w8)} (hf : RepairFile C bs rs)
    (ha : RepairAt C bs rs off c) (h : GoFail C [bs] off c s fs' off' c') :
    RepairEnd C bs rs off c ∧ (¬ RepairTorn C bs rs → c = chainEnd C 0#32 rs) := by
  have hhead : RepairTorn C bs rs → ¬ GoFail C [bs] (recFrames C rs).length (chainEnd C 0#32 rs) s fs' off' c' := by
    rintro ⟨r, len, c1, ha⟩ hg
    cases hg with
    | here hfail => exact TornHead.not_recFail hC (hf.head r len c1 ha) hfail
  rcases ha with ⟨xs, ys, hrs, hoff, hc⟩ | ⟨ht, hp⟩
  rotate_left
  · by_cases hst : off = (recFrames C rs).length ∧ c = chainEnd C 0#32 rs
    · obtain ⟨rfl, rfl⟩ := hst; exact absurd h (hhead ht)
    · exact ⟨repairEnd_of_path hf ht hp hst, fun hn => absurd ht hn⟩
  subst hoff hc
  cases ys with
  | nil =>
    rw [List.append_nil] at hrs
    subst hrs
    by_cases ht : RepairTorn C bs rs
    · exact absurd h (hhead ht)
    · exact ⟨.inl ⟨rfl, ht⟩, fun _ => rfl⟩
  | cons y ys =>
    cases h with
    | here hfail =>
      obtain ⟨data, rb, hd, hu, -⟩ := hfail
      obtain ⟨t, ht⟩ := repairFile_drop hf hrs
      rw [recFrames_cons, List.append_assoc] at ht
      obtain ⟨data', hd', htk⟩ := decFrame_ofFrame hC (hf.fit y (by rw [hrs]; simp)) ht
      rw [hd'] at hd
      injection hd with hd; injection hd with e1 e2
      subst e1 e2
      exact absurd htk (hu y)

/-- **A stop of `Decode` on one file is the reader's stop** (`decStep` stops where `decRecStep` does). -/
theorem walDecodeFrom_stop_of_goDecode {C : WalCodec} {bs : List w8} {off off' : Nat} {c c' : w32}
    {s : WalStop} {fs' : List (List w8)} (h : goDecode C [bs] off c = .stop s fs' off' c') :
    (walDecodeFrom C true bs off c).stop = s := by
  rw [goDecode_one] at h
  rw [walDecodeFrom_unfold, decStep_eq]
  split at h
  · rename_i hs; cases h; rw [hs]
  · rename_i s0 c0 hs; cases h; rw [hs]
  · cases h

/-- **A failed `proto.Unmarshal` on one file is the reader's stop** (the codec's decoder fails on the same bytes,
`RecFail`, F12 (D1)). -/
theorem walDecodeFrom_stop_of_goFail {C : WalCodec} {bs : List w8} {off off' : Nat} {c c' : w32}
    {s : WalStop} {fs' : List (List w8)} (h : GoFail C [bs] off c s fs' off' c') :
    (walDecodeFrom C true bs off c).stop = s := by
  cases h with
  | here hf =>
    obtain ⟨data, rb, hd, -, hn, rfl⟩ := hf
    obtain ⟨pad, hs⟩ := decRecStep_decFrame (C := C) (last := true) (c := c) hd
    rw [walDecodeFrom_unfold, decStep_eq, hs, hn]
    rfl

/-- **At the end of the image the reader stops at `.eof`.** -/
theorem walDecodeFrom_end_stop (C : WalCodec) (last : Bool) {bs : List w8} {o : Nat} (c : w32)
    (ho : bs.length ≤ o) : (walDecodeFrom C last bs o c).stop = .eof := by
  have h : decStep C last bs o c = .stop .eof := by
    unfold decStep
    rw [if_pos (by simp; omega)]
  rw [walDecodeFrom_unfold, h]

/-- **`Repair`'s truncate target is on the reader's path from the frames' end.** -/
theorem RepairEnd.path {C : WalCodec} {bs : List w8} {rs : List WalRec} {off : Nat} {c : w32}
    (h : RepairEnd C bs rs off c) : ∃ c', RepPath C bs (recFrames C rs).length (chainEnd C 0#32 rs) off c' := by
  rcases h with ⟨h, -⟩ | ⟨-, hp, -⟩
  · subst h; exact ⟨_, .refl _ _⟩
  · exact ⟨c, hp⟩

/-- **`Repair`'s truncate target is between the frames' end and the file's.** -/
theorem RepairEnd.le {C : WalCodec} {bs : List w8} {rs : List WalRec} {off : Nat} {c : w32}
    (hf : RepairFile C bs rs) (h : RepairEnd C bs rs off c) :
    (recFrames C rs).length ≤ off ∧ off ≤ bs.length := by
  obtain ⟨c', hp⟩ := h.path
  have := hp.le
  exact ⟨this.1, this.2 hf.pre.length_le⟩

/-- **The reader's path past its start covers a nonzero byte** (an accepted frame's length word). -/
theorem RepPath.nz {C : WalCodec} {bs : List w8} {o o' : Nat} {c c' : w32} (h : RepPath C bs o c o' c') :
    o' = o ∨ ∃ b, o ≤ b ∧ b < o' ∧ bs.getD b 0 ≠ 0 := by
  cases h with
  | refl => exact .inl rfl
  | step hs hp =>
    right
    have hb := decStep_rec_bound hs
    have hl := hp.le.1
    apply Classical.byContradiction
    intro hno
    apply decStep_zeroWord C true (fun j hj => ?_) _ _ _ hs
    apply Classical.byContradiction
    intro hj'
    exact hno ⟨o + j, by omega, by omega, hj'⟩

/-- **A nonzero byte before `Repair`'s truncate target** past `o0` (`TailMetaRP`'s second clause). -/
theorem RepairEnd.nz {C : WalCodec} {bs : List w8} {rs : List WalRec} {off o0 : Nat} {c : w32}
    (h : RepairEnd C bs rs off c)
    (hnz : (recFrames C rs).length = o0 ∨ ∃ b, o0 ≤ b ∧ b < (recFrames C rs).length ∧ bs.getD b 0 ≠ 0) :
    off = o0 ∨ ∃ b, o0 ≤ b ∧ b < off ∧ bs.getD b 0 ≠ 0 := by
  obtain ⟨c', hp⟩ := h.path
  have hl := hp.le.1
  rcases hp.nz with e | ⟨b, h1, h2, h3⟩
  · rcases hnz with e' | ⟨b, h1', h2', h3'⟩
    · exact .inl (by omega)
    · exact .inr ⟨b, h1', by omega, h3'⟩
  · rcases hnz with e' | ⟨b', h1', h2', h3'⟩
    · exact .inr ⟨b, by omega, h2, h3⟩
    · exact .inr ⟨b', h1', by omega, h3'⟩

/-! ## The last segment of an idle WAL -/

/-- A chain from any CRC whose first record is a CRC record is a chain from 0, with the same end. -/
theorem chainOk_crcHead {C : WalCodec} {c : w32} {r : WalRec} {rs : List WalRec}
    (h : ChainOk C c (r :: rs)) (ht : r.typ = crcType) :
    ChainOk C 0#32 (r :: rs) ∧ chainEnd C 0#32 (r :: rs) = chainEnd C c (r :: rs) := by
  have e : crcNext C 0#32 r = crcNext C c r := by simp [crcNext, ht]
  refine ⟨⟨by simp [CrcOk, ht], ?_⟩, ?_⟩
  · rw [e]; exact h.2
  · simp only [chainEnd, e]

/-- The last segment's records start with a CRC record. -/
theorem lastRecs_head (C : WalCodec) (M : WalMarshal) (md : List w8) (A : List WalHist) (Sl : WalHist) :
    ∃ r rs, lastRecs C M md A Sl = r :: rs ∧ r.typ = crcType := by
  unfold lastRecs segHdrDs
  split <;> simp [hdrDs, cutHdrDs, chainRecs]

/-- **A nonempty run of frames has a nonzero byte in its first length word** (`decStep_frame`,
`decStep_zeroWord`). -/
theorem frames_nz {C : WalCodec} (hC : C.Ok) {img : List w8} {off : Nat} {P : List WalRec} {c : w32}
    (hfit : RecsFit C P) (hch : ChainOk C c P) (hpre : recFrames C P <+: img.drop off) :
    P = [] ∨ ∃ j, j < 8 ∧ j < (recFrames C P).length ∧ img.getD (off + j) 0 ≠ 0 := by
  rcases P with _ | ⟨r, rs⟩
  · exact .inl rfl
  right
  obtain ⟨t, ht⟩ := hpre
  rw [recFrames_cons] at ht
  have hacc := decStep_frame hC true (bs := img) (off := off) (rest := recFrames C rs ++ t)
    (hfit r (List.mem_cons_self ..)) (by rw [← ht, List.append_assoc]) hch.1
  have hl : 8 ≤ (recFrames C (r :: rs)).length := by rw [recFrames_cons, List.length_append, frame_length]; omega
  apply Classical.byContradiction
  intro hno
  apply decStep_zeroWord C true (bs := img) (off := off) (c := c) _ _ _ _ hacc
  intro j hj
  apply Classical.byContradiction
  intro h'
  exact hno ⟨j, hj, by omega, h'⟩

/-- **No `Type`-0 record past a pending run at whose end the reader accepts nothing.** -/
theorem not_tornAt_pend {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {img : List w8} {off : Nat} {c : w32}
    {es : List EntryM} (hfit : RecsFit C (chainRecs C c (pendDs Mr es)))
    (hpre : recFrames C (chainRecs C c (pendDs Mr es)) <+: img.drop off)
    (hno : ∀ r len c', decStep C true img (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
      (crcAfter C c (pendDs Mr es)) ≠ .accept r len c') :
    ¬ TornAt C img off c := by
  rintro ⟨y, hy, h0⟩
  obtain ⟨rest, hrest⟩ := hpre
  rw [walDecodeFrom_pend hC hfit hrest.symm] at hy
  rcases List.mem_append.1 hy with hy | hy
  · have ht := typOk_chainRecs C c _ (dsTyp_pendDs Mr es) y hy
    simp only [TypOk, h0] at ht
    simp at ht
  · rw [walDecodeFrom_unfold] at hy
    split at hy
    · simp at hy
    · rename_i r len c' h; exact hno r len c' h

/-- **A `Type`-0 record after a pending run, in the bytes below `tg`, is one from the run's start.** -/
theorem tornAt_take_pend {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {img : List w8} {off : Nat} {c : w32}
    {es : List EntryM} (hfit : RecsFit C (chainRecs C c (pendDs Mr es)))
    (hpre : recFrames C (chainRecs C c (pendDs Mr es)) <+: img.drop off) {tg : Nat}
    (htg : off + (recFrames C (chainRecs C c (pendDs Mr es))).length ≤ tg)
    (h : TornAt C (img.take tg) (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
      (crcAfter C c (pendDs Mr es))) :
    TornAt C (img.take tg) off c := by
  obtain ⟨t, ht⟩ := hpre
  obtain ⟨y, hy, h0⟩ := h
  refine ⟨y, ?_, h0⟩
  have e2 : (img.take tg).drop off = recFrames C (chainRecs C c (pendDs Mr es)) ++
      t.take (tg - off - (recFrames C (chainRecs C c (pendDs Mr es))).length) := by
    rw [List.drop_take, ← ht]
    have e : tg - off = (recFrames C (chainRecs C c (pendDs Mr es))).length +
        (tg - off - (recFrames C (chainRecs C c (pendDs Mr es))).length) := by omega
    rw [e, List.take_length_add_append, Nat.add_sub_cancel_left]
  rw [walDecodeFrom_pend hC hfit e2]
  exact List.mem_append_right _ hy

/-- **The last segment of a WAL with no resize window on its tail and its stream all written is a
`RepairFile`**, its frames ending at `wr` (see the file header). -/
theorem walRepairFile {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {d : WalDur} {lay : WalLay}
    {ents : Ents} (hab : WalAbsD C Mr d lay ents) (hex : TailExact lay)
    (hwr : lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length) (gL : SegG)
    (hgL' : lay.segs.getLast? = some gL) :
    ∃ rs es, RepairFile C (segImg gL) rs ∧ (RepairTorn C (segImg gL) rs → TailTorn C Mr d lay) ∧
      (recFrames C rs).length = lay.wr + (recFrames C (chainRecs C
        (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts))) (pendDs Mr es))).length ∧
      (es ≠ [] → lay.z0 = lay.wr) ∧
      (∀ tg c', RepPath C (segImg gL) (recFrames C rs).length (chainEnd C 0#32 rs) tg c' →
        PendStopW C Mr ((segImg gL).take tg) lay.wr
          (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts))) (walTgt lay.tgt)) ∧
      (∀ tg c', RepairEnd C (segImg gL) rs tg c' →
        TornAt C (segImg gL) lay.wr (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts))) →
        TornAt C ((segImg gL).take tg) lay.wr
          (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))) ∧
      (∀ tg c', RepairEndS C (segImg gL) rs tg c' →
        ¬ HardRd C (segImg gL) lay.wr
          (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts))) ∧
        ¬ HardRd C ((segImg gL).take tg) lay.wr
          (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))) ∧
      ((recFrames C rs).length = lay.wr ∨
        ∃ b, lay.wr ≤ b ∧ b < (recFrames C rs).length ∧ (segImg gL).getD b 0 ≠ 0) := by
  -- The history's segments.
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
  have hstreamL : segStream C Mr d lay.cuts lay.cuts.length =
      recFrames C (lastRecs C Mr d.metadata A Sl) := by
    unfold segStream; rw [hrecs, ← hAl, ← hlenA, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega)]
    simp
  have hTL := hab.lastEx hex gL hgL'
  have himg := tailLast_img hTL hwr
  -- The records: their fit and chain.
  have hrecsAll : recsOfSegs C Mr d.metadata Ss =
      recsOfSegs C Mr d.metadata A ++ lastRecs C Mr d.metadata A Sl := by
    rw [hsplit, recsOfSegs_snocR]
  have hfit : RecsFit C (lastRecs C Mr d.metadata A Sl) := by
    intro r hr; apply hab.fit; rw [hSs, hrecsAll]; exact List.mem_append_right _ hr
  have hds : ∀ p ∈ segHdrDs Mr d.metadata (if A = [] then true else false) A.flatten ++
      Sl.flatMap (opDs Mr), p.1 = crcType → p.2 = [] := by
    intro p hp
    apply segsDs_crcOk Mr d.metadata true [] (A ++ [Sl])
    rw [segsDs_append, List.flatten_append]
    apply List.mem_append_right
    simp only [segsDs, List.flatten_cons, List.flatten_nil, List.append_nil, List.nil_append]
    exact hp
  have hch0 : ChainOk C (crcAfter C 0#32 (segsDs Mr d.metadata true [] A).flatten)
      (lastRecs C Mr d.metadata A Sl) := chainOk_chainRecs hC _ _ hds
  obtain ⟨r0, rs0, hrs0, ht0⟩ := lastRecs_head C Mr d.metadata A Sl
  rw [hrs0] at hch0
  obtain ⟨hch, hend⟩ := chainOk_crcHead hch0 ht0
  rw [← hrs0] at hch hend
  have hcE : chainEnd C 0#32 (lastRecs C Mr d.metadata A Sl) =
      chainEnd C 0#32 (recsOfSegs C Mr d.metadata Ss) := by
    rw [hend, chainEnd_lastRecs, hsplit]
  have hpendS := hab.tailStop
  rw [hSs] at hpendS
  generalize hc : chainEnd C 0#32 (recsOfSegs C Mr d.metadata Ss) = c at *
  obtain ⟨-, -, h3, h4, -, h6, h7, h8⟩ := hTL
  generalize hS : segStream C Mr d lay.cuts lay.cuts.length = S at *
  have hchE : ∀ es : List EntryM, ChainOk C c (chainRecs C c (pendDs Mr es)) := fun es =>
    chainOk_chainRecs hC _ _ (by intro q hq h; simp [pendDs] at hq; obtain ⟨e, -, rfl⟩ := hq; cases h)
  obtain ⟨es, hes, hfE, hpX, hendX, htornX, hRX, hHX, h89X⟩ : ∃ es : List EntryM, (es ≠ [] → lay.z0 = S.length) ∧
      RecsFit C (chainRecs C c (pendDs Mr es)) ∧
      recFrames C (lastRecs C Mr d.metadata A Sl ++ chainRecs C c (pendDs Mr es)) <+: segImg gL ∧
      StopAt C true (segImg gL)
        (recFrames C (lastRecs C Mr d.metadata A Sl ++ chainRecs C c (pendDs Mr es))).length
        (chainEnd C c (chainRecs C c (pendDs Mr es))) ∧
      (∀ r len c', decStep C true (segImg gL)
        (recFrames C (lastRecs C Mr d.metadata A Sl ++ chainRecs C c (pendDs Mr es))).length
        (chainEnd C c (chainRecs C c (pendDs Mr es))) = .accept r len c' →
        TornAt C lay.old lay.z0 c ∧ lay.z0 = S.length) ∧
      RestEnc C Mr (segImg gL)
        (recFrames C (lastRecs C Mr d.metadata A Sl ++ chainRecs C c (pendDs Mr es))).length
        (chainEnd C c (chainRecs C c (pendDs Mr es))) (walTgt lay.tgt) ∧
      HeadAt C (segImg gL)
        (recFrames C (lastRecs C Mr d.metadata A Sl ++ chainRecs C c (pendDs Mr es))).length
        (chainEnd C c (chainRecs C c (pendDs Mr es))) ∧
      Typ89 C (segImg gL)
        (recFrames C (lastRecs C Mr d.metadata A Sl ++ chainRecs C c (pendDs Mr es))).length
        (chainEnd C c (chainRecs C c (pendDs Mr es))) := by
    by_cases hz : lay.z0 < S.length
    · refine ⟨[], fun h => absurd rfl h, fun _ h => by simp [pendDs, chainRecs] at h, ?_, ?_⟩
      · simp only [pendDs, List.map_nil, chainRecs, List.append_nil]
        rw [himg, ← hstreamL]; exact List.prefix_append _ _
      · have hdz : (segImg gL).drop
            (recFrames C (lastRecs C Mr d.metadata A Sl ++ chainRecs C c (pendDs Mr []))).length =
            List.replicate (lay.old.length - S.length) (0#8) := by
          simp only [pendDs, List.map_nil, chainRecs, List.append_nil]
          rw [← hstreamL]
          rw [himg, List.drop_left]
          apply List.ext_getElem
          · simp
          · intro b hb1 hb2
            simp only [List.getElem_drop, List.getElem_replicate]
            have := h8 hz (S.length + b) (by omega) (by simp at hb1; omega)
            rwa [getD_of_lt _ _ _ (by simp at hb1; omega)] at this
        have hne : ∀ r len c', decStep C true (segImg gL)
            (recFrames C (lastRecs C Mr d.metadata A Sl ++ chainRecs C c (pendDs Mr []))).length
            (chainEnd C c (chainRecs C c (pendDs Mr []))) ≠ .accept r len c' :=
          decStep_zeros_any C true hdz
        refine ⟨StopAt.of_ne hne, fun r len c' ha => absurd ha (hne r len c'), ?_, HeadAt.of_ne hne, ?_⟩
        rotate_left
        · cases hd : decStep C true (segImg gL)
              (recFrames C (lastRecs C Mr d.metadata A Sl ++ chainRecs C c (pendDs Mr []))).length
              (chainEnd C c (chainRecs C c (pendDs Mr []))) with
          | stop s => exact Typ89.of_stop hd (typ89At_zeros hdz)
          | accept r len c' => exact absurd hd (hne r len c')
        intro y hy
        rw [walDecodeFrom_unfold] at hy
        split at hy
        · simp at hy
        · rename_i r len c' h; exact absurd h (hne r len c')
    · have hz0 : lay.z0 = S.length := by omega
      have hold : segImg gL = lay.old := by
        rw [himg]
        have : S = lay.old.take S.length := by rw [← hz0, ← h7, hz0, List.take_length]
        conv => lhs; arg 1; rw [this]
        exact List.take_append_drop _ _
      obtain ⟨es, hfE, hpE, hrE, hRE, hHE, h89E⟩ := hpendS hz0
      have hSo : S = lay.old.take lay.z0 := by rw [hz0, ← hold, himg, List.take_left' rfl]
      refine ⟨es, fun _ => hz0, hfE, ?_, ?_⟩
      · rw [hold, recFrames_append, ← hstreamL]
        obtain ⟨t, ht⟩ := hpE
        refine ⟨t, ?_⟩
        rw [List.append_assoc, ht, hSo, List.take_append_drop]
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro r len c'
          rw [hold, recFrames_append, List.length_append, ← hstreamL, chainEnd_chainRecs, ← hz0]
          exact hrE r len c'
        · intro r len c' ha
          rw [hold, recFrames_append, List.length_append, ← hstreamL, chainEnd_chainRecs, ← hz0] at ha
          exact ⟨tornAt_of_pend hC hfE hpE hrE ha, hz0⟩
        · rw [hold, recFrames_append, List.length_append, ← hstreamL, chainEnd_chainRecs, ← hz0]
          exact hRE.mono (fun _ => walTgt_oldTgt)
        · rw [hold, recFrames_append, List.length_append, ← hstreamL, chainEnd_chainRecs, ← hz0]
          exact hHE
        · rw [hold, recFrames_append, List.length_append, ← hstreamL, chainEnd_chainRecs, ← hz0]
          exact h89E
  obtain ⟨t, ht⟩ := hpX
  rw [recFrames_append, ← hstreamL] at ht
  have eT : (segImg gL).take (recFrames C (lastRecs C Mr d.metadata A Sl ++ chainRecs C c (pendDs Mr es))).length =
      S ++ recFrames C (chainRecs C c (pendDs Mr es)) := by
    rw [recFrames_append, ← hstreamL, ← ht, List.take_left' rfl]
  have hpD : recFrames C (chainRecs C c (pendDs Mr es)) <+: (segImg gL).drop lay.wr := by
    rw [← ht, hwr, List.append_assoc, List.drop_left]; exact List.prefix_append _ _
  have hpX : recFrames C (lastRecs C Mr d.metadata A Sl ++ chainRecs C c (pendDs Mr es)) <+: segImg gL := by
    rw [recFrames_append, ← hstreamL, ← ht]; exact List.prefix_append _ _
  refine ⟨lastRecs C Mr d.metadata A Sl ++ chainRecs C c (pendDs Mr es), es, ⟨?_, ?_, hpX, ?_, ?_, ?_⟩, ?_, ?_,
    fun h => by rw [hes h, hwr], fun tg c' hp => ?_, fun tg c' hE hT => ?_, fun tg c' hES => ?_, ?_⟩
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact hfit r hr
    · exact hfE r hr
  · exact (chainOk_append C _ _ _).2 ⟨hch, by rw [hcE]; exact hchE es⟩
  · intro y hy h0
    rcases List.mem_append.1 hy with hy | hy
    · exact histRec_typ_ne_zero C Mr d.metadata Ss y (by rw [hrecsAll]; exact List.mem_append_right _ hy) h0
    · have ht := typOk_chainRecs C c _ (dsTyp_pendDs Mr es) y hy
      simp only [TypOk, h0] at ht
      simp at ht
  · intro r len c'
    rw [chainEnd_append, hcE]; exact hendX r len c'
  · intro r len c'
    rw [chainEnd_append, hcE]; exact hHX r len c'
  · rintro ⟨r, len, c', ha⟩
    rw [chainEnd_append, hcE] at ha
    obtain ⟨ht, hz⟩ := htornX r len c' ha
    unfold TailTorn
    rw [hS, hSs, hc]
    exact ⟨hz, ht⟩
  · rw [recFrames_append, List.length_append, hwr, ← hstreamL]
  · rw [chainEnd_append, hcE, chainEnd_chainRecs, recFrames_append, List.length_append, ← hstreamL,
      ← hwr] at hp
    have hst := hendX
    rw [recFrames_append, List.length_append, ← hstreamL, ← hwr, chainEnd_chainRecs] at hst
    have hre := hRX
    rw [recFrames_append, List.length_append, ← hstreamL, ← hwr, chainEnd_chainRecs] at hre
    have hle : lay.wr ≤ (segImg gL).length := by
      have := congrArg List.length ht; simp only [List.length_append] at this; omega
    have hhd := hHX
    rw [recFrames_append, List.length_append, ← hstreamL, ← hwr, chainEnd_chainRecs] at hhd
    have h89 := h89X
    rw [recFrames_append, List.length_append, ← hstreamL, ← hwr, chainEnd_chainRecs] at h89
    exact PendStopW.take_path hfE hpD hst hre hhd h89 hp hle
  · have hFr : (recFrames C (lastRecs C Mr d.metadata A Sl ++ chainRecs C c (pendDs Mr es))).length =
        lay.wr + (recFrames C (chainRecs C c (pendDs Mr es))).length := by
      rw [recFrames_append, List.length_append, ← hstreamL, hwr]
    have hcr : chainEnd C 0#32 (lastRecs C Mr d.metadata A Sl ++ chainRecs C c (pendDs Mr es)) =
        crcAfter C c (pendDs Mr es) := by
      rw [chainEnd_append, hcE, chainEnd_chainRecs]
    rcases hE with ⟨-, hnt⟩ | ⟨-, hpath, htA⟩
    · refine absurd hT (not_tornAt_pend hC hfE hpD (fun r len c' ha => hnt ?_))
      unfold RepairTorn
      rw [hFr, hcr]
      exact ⟨r, len, c', ha⟩
    · rw [hFr, hcr] at htA
      have hle := hpath.le
      rw [hFr] at hle
      exact tornAt_take_pend hC hfE hpD hle.1 htA
  · have hFr : (recFrames C (lastRecs C Mr d.metadata A Sl ++ chainRecs C c (pendDs Mr es))).length =
        lay.wr + (recFrames C (chainRecs C c (pendDs Mr es))).length := by
      rw [recFrames_append, List.length_append, ← hstreamL, hwr]
    have hcr : chainEnd C 0#32 (lastRecs C Mr d.metadata A Sl ++ chainRecs C c (pendDs Mr es)) =
        crcAfter C c (pendDs Mr es) := by
      rw [chainEnd_append, hcE, chainEnd_chainRecs]
    obtain ⟨hE, hS⟩ := hES
    rcases hE with ⟨htg, hnt⟩ | ⟨-, hpath, htA⟩
    · obtain ⟨hc', hsoft⟩ := hS hnt
      rw [hFr] at htg
      rw [hcr] at hc'
      subst htg hc'
      obtain ⟨rest, hrest⟩ := hpD
      have hce : chainEnd C c (chainRecs C c (pendDs Mr es)) = crcAfter C c (pendDs Mr es) :=
        chainEnd_chainRecs ..
      refine ⟨not_hardRd_of_frames hC hfE (hchE es) hrest.symm (by rw [hce]; exact hsoft), ?_⟩
      have htk : ((segImg gL).take (lay.wr + (recFrames C (chainRecs C c (pendDs Mr es))).length)).drop lay.wr =
          recFrames C (chainRecs C c (pendDs Mr es)) ++ [] := by
        rw [List.drop_take, ← hrest, Nat.add_sub_cancel_left, List.take_left' rfl, List.append_nil]
      refine not_hardRd_of_frames hC hfE (hchE es) htk (.inl (walDecodeFrom_end_stop C true _ ?_))
      simp only [List.length_take]; omega
    · rw [hFr, hcr] at htA
      have hle := hpath.le
      rw [hFr] at hle
      have hT := tornAt_take_pend hC hfE hpD hle.1 htA
      exact ⟨fun h => h.1 hT.of_take, fun h => h.1 hT⟩
  · rcases frames_nz hC hfE (hchE es) hpD with h | ⟨j, hj8, hjl, hne⟩
    · left; rw [recFrames_append, List.length_append, h, recFrames_nil, ← hstreamL, hwr]; simp
    · right
      exact ⟨lay.wr + j, by omega, by rw [recFrames_append, List.length_append, ← hstreamL]; omega, hne⟩

end repair

end WalFs
end EtcdGrove
end Perennial

end
