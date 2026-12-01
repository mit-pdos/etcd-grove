/- Lean-first (no Rocq counterpart).

# The crash of a tail whose frame at `wr` the reader rejects, under a truncate (L4; pure)

`Repair` truncates the last segment of an idle WAL at its write position `wr` (the stream's end) when the
decoder found a torn frame there (`io.ErrUnexpectedEOF`): the length word at `wr` is in general nonzero,
so `TailPend` (`TailCrashPend.lean`) does not hold, and a crash may leave the bytes past `wr` mixed of
the durable image's and the truncate's zeros (the W7-W12 log, eleventh session, L4's finding). The
argument (the coordinator's, the W7-W12 log, twelfth session): every candidate of a byte from `wr` on is
the durable one (stamp 0) or a resize's zero (its stamp among the file's resize stamps), nothing being
written past the stream (`WinShape`, the stream ending at `wr`). W1's exact form (`AsOfW`) accepts a
frame at `wr` only if

* every byte of its core is its value as of the last sync: then the core is the durable image's frame
  at `wr` (`RepOld`: the stamp-0 values from `wr` on are `old`'s, the segment no longer than `old`),
  which the reader rejects (`WalAbsD.tailStop`: nothing appended, `z0 = wr = |S|`; the decoder reads only
  the core and the length, `decStep_congr`); or
* every byte's candidate as of some change `n > 0` is positive-stamped: from `wr` on such a candidate
  is a resize's zero, so the frame's length word is zero, which the reader does not accept
  (`decStep_zeroWord`).

So the reader stops at `wr` in every crash image, whatever mix of the durable bytes and the zeros it keeps.
No decoder evidence from the program is needed: `tailStop` is the invariant's (a crash's `wr = z0 =
|S|`). The segment must stay no longer than `old` (`RepOld`): a growth's zeros past `old` could complete
a frame the durable image tears short.

* `RepOld` (now `Inv.lean`'s, the lent registry's channel): `wr = z0`, and from `wr` on each byte the segment may leave lies within `old` and reads `old`'s
  byte as of the last sync; every exact tail with `wr = z0` has it (`TailLast.repOld`); a truncate's first
  step (`RzCands`: zeros appended with stamps `> 0`) and its landing keep it (`repOld_rzSeg`,
  `repOld_rzLand`).
* `decStep_congr`: the reader's step depends on the core and the file's length only.
* `acceptsFrom_frames_sub`: a reader at the end of intended frames is on the path of the reader from
  their start.
* `crashTo_tailR`, `crashOkA_tailRep`: `crashTo_tailP`/`crashOkA_tailPend` with `RepOld` in place of
  `TailPend`, through W1.
* `tailCrashStep_rzStartR`, `rzStart_pureR`: the truncate's first step at `wr` from such a tail.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TruncSupPend
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TailCrash

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Fs WalEnc

/-! ## The reader -/

/-- **The reader's step depends on the core and the file's length only**: a file at least as long that
agrees on the core of an accepted frame accepts it too. -/
theorem decStep_congr {C : WalCodec} {last : Bool} {bs bs' : List w8} {off : Nat} {c : w32}
    {r : WalRec} {len : Nat} {c' : w32} (h : decStep C last bs off c = .accept r len c')
    (hl : bs.length ≤ bs'.length)
    (hv : ∀ b, off ≤ b → b < off + frameCore bs off → bs'.getD b 0 = bs.getD b 0) :
    decStep C last bs' off c = .accept r len c' := by
  have hcb := decStep_core_bound h
  have hrb := decStep_rec_bound h
  have ht : (bs'.drop off).take (frameCore bs off) = (bs.drop off).take (frameCore bs off) := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]; omega
    · intro i h1 h2
      simp only [List.length_take, List.length_drop] at h1 h2
      have := hv (off + i) (by omega) (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
      simp only [Option.getD_some] at this
      simp only [List.getElem_take, List.getElem_drop]
      exact this
  have hfc : 8 ≤ frameCore bs off := by unfold frameCore; omega
  have h8 : (bs'.drop off).take 8 = (bs.drop off).take 8 := by
    have e1 := congrArg (List.take 8) ht
    rwa [List.take_take, List.take_take, Nat.min_eq_left hfc] at e1
  have hdc : ((bs'.drop off).drop 8).take (frameCore bs off - 8) =
      ((bs.drop off).drop 8).take (frameCore bs off - 8) := by
    have e1 := congrArg (List.drop 8) ht
    rwa [List.drop_take, List.drop_take] at e1
  unfold frameCore at hdc
  rw [Nat.add_sub_cancel_left] at hdc
  unfold decStep at h ⊢
  simp only at h ⊢
  split at h; · cases h
  split at h; · cases h
  rename_i h1 h2
  rw [h8]
  split at h; · cases h
  rename_i h3
  split at h; · cases h
  rename_i h4
  split at h; · cases h
  rename_i h5
  have hd : (((bs'.drop off).drop 8).take ((decodeFrameSize (leToU64 ((bs.drop off).take 8))).1 +
        (decodeFrameSize (leToU64 ((bs.drop off).take 8))).2)).take
        (decodeFrameSize (leToU64 ((bs.drop off).take 8))).1 =
      (((bs.drop off).drop 8).take ((decodeFrameSize (leToU64 ((bs.drop off).take 8))).1 +
        (decodeFrameSize (leToU64 ((bs.drop off).take 8))).2)).take
        (decodeFrameSize (leToU64 ((bs.drop off).take 8))).1 := by
    rw [List.take_take, List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), hdc]
  have hl' : (bs.drop off).length ≤ (bs'.drop off).length := by
    simp only [List.length_drop]; omega
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h3,
    ite_eq_right (by omega), ite_eq_right (by omega), hd]
  split at h
  · cases h
  · rename_i r0 _
    by_cases ht : r0.typ ≠ crcType
    · rw [if_pos ht] at h ⊢
      by_cases hc : r0.crc = C.crc32c c r0.data
      · rw [if_pos hc] at h ⊢; exact h
      · rw [if_neg hc] at h; cases h
    · rw [if_neg ht] at h ⊢; exact h

/-- **A reader at the end of intended frames is on the path of the reader from their start** (the
frames of `R` from `off`, their CRCs a chain from `c0`). -/
theorem acceptsFrom_frames_sub {C : WalCodec} (hC : C.Ok) {last : Bool} {img : List w8} :
    ∀ (R : List WalRec) (off : Nat) (c0 : w32), RecsFit C R → ChainOk C c0 R →
      (∃ t, img.drop off = recFrames C R ++ t) →
      ∀ p ∈ acceptsFrom C last img (off + (recFrames C R).length) (chainEnd C c0 R),
        p ∈ acceptsFrom C last img off c0
  | [], off, c0, _, _, _, p, hp => by simpa [recFrames_nil, chainEnd] using hp
  | r :: rs, off, c0, hfit, hch, ⟨t, ht⟩, p, hp => by
    have hbs : img.drop off = frame (C.encRec r) ++ (recFrames C rs ++ t) := by
      rw [ht, recFrames_cons, List.append_assoc]
    have hd := decStep_frame hC last (hfit r (List.mem_cons_self ..)) hbs hch.1
    rw [acceptsFrom_accept hd]
    apply List.mem_cons_of_mem
    have ht' : img.drop (off + (frame (C.encRec r)).length) = recFrames C rs ++ t := by
      rw [← List.drop_drop, hbs, List.drop_left]
    refine acceptsFrom_frames_sub hC rs _ _ (fun x hx => hfit x (List.mem_cons_of_mem _ hx)) hch.2
      ⟨t, ht'⟩ p ?_
    rw [recFrames_cons, List.length_append, ← Nat.add_assoc] at hp
    exact hp

/-! ## The tail's durable bytes past `wr` -/

/-- The frames the reader accepts are at or after its start. -/
theorem acceptsFrom_ge (C : WalCodec) (last : Bool) (bs : List w8) (off : Nat) (c : w32) :
    ∀ o ∈ acceptsFrom C last bs off c, off ≤ o := by
  rw [acceptsFrom_unfold]
  split
  · simp
  · rename_i r len c' h
    intro o ho
    rcases List.mem_cons.1 ho with rfl | ho
    · exact Nat.le_refl _
    · have := acceptsFrom_ge C last bs (off + len) c' o ho; omega
termination_by bs.length - off
decreasing_by
  have := decStep_rec_bound ‹decStep C last bs off c = DecStep.accept _ _ _›
  omega

/-- An accepted frame's core is within its length. -/
theorem decStep_core_le {C : WalCodec} {last : Bool} {bs : List w8} {off : Nat} {c : w32}
    {r : WalRec} {len : Nat} {c' : w32} (h : decStep C last bs off c = .accept r len c') :
    frameCore bs off ≤ len := by
  unfold decStep at h
  unfold frameCore
  simp only at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h; omega
      · cases h
    · split at h
      · cases h
      · cases h; omega

section rep
variable [GooseExts]

/-! ## W1 type bytes, stage 5 step 2 (WIP, W1T-39): `Typ89` and the reader's step over bytes 8-9 -/

/-- **Bytes 8-9 of the frame at `p` are a writer's or zero** (design §43.3): the length word zero, or byte 8
the tag `0x08` or 0 and byte 9 zero or a non-CRC writer type (1..6 but 4). Stable under zeroing bytes. -/
def Typ89At (img : List w8) (p : Nat) : Prop :=
  (∀ j, j < 8 → img.getD (p + j) 0 = 0#8) ∨
  ((img.getD (p + 8) 0 = 8#8 ∨ img.getD (p + 8) 0 = 0#8) ∧
   (img.getD (p + 9) 0 = 0#8 ∨
     (1 ≤ (img.getD (p + 9) 0).toNat ∧ (img.getD (p + 9) 0).toNat ≤ 6 ∧ img.getD (p + 9) 0 ≠ 4#8)))

/-- **`Typ89At` on the reader's path from `off`**: every frame it accepts, and the one it stops at
(`walDecodeFrom`'s `off`). To become `PendStopW`'s sixth conjunct, at the run's end. -/
def Typ89 (C : WalCodec) (img : List w8) (off : Nat) (c : w32) : Prop :=
  ∀ p, (p ∈ acceptsFrom C true img off c ∨ p = (walDecodeFrom C true img off c).off) → Typ89At img p

/-- **`dec_typ_set` as a hypothesis** (`walCodec_dec_typ_set`; a `WalCodec.Ok` field in step 2). -/
def DecTypSet (C : WalCodec) : Prop :=
  ∀ (x : List w8) (t : w8), x.head? = some 8#8 → t.toNat < 128 →
    (C.decRec (x.set 1 t)).isSome = (C.decRec (x.set 1 0#8)).isSome ∧
    ∀ r r', C.decRec (x.set 1 t) = some r → C.decRec (x.set 1 0#8) = some r' →
      r = r' ∨ (r = { r' with typ := BitVec.ofNat 64 t.toNat } ∧ r'.typ = 0#64)

/-- **What an accepted step read** (W1T-40): a nonzero length word, the record bytes (the core past the
length word) decoding to the record, and the chain's check of a non-CRC record. -/
theorem decStep_accept_rec {C : WalCodec} {last : Bool} {bs : List w8} {off : Nat} {c : w32}
    {r : WalRec} {len : Nat} {c' : w32} (h : decStep C last bs off c = .accept r len c') :
    leToU64 ((bs.drop off).take 8) ≠ 0#64 ∧
    C.decRec (((bs.drop off).drop 8).take (frameCore bs off - 8)) = some r ∧
    (r.typ ≠ crcType → c' = C.crc32c c r.data ∧ r.crc = C.crc32c c r.data) := by
  unfold decStep at h
  unfold frameCore
  rw [Nat.add_sub_cancel_left]
  simp only at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i hl0
  split at h; · cases h
  split at h; · cases h
  rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)] at h
  refine ⟨hl0, ?_⟩
  split at h
  · cases h
  · rename_i r0 hr0
    by_cases ht : r0.typ ≠ crcType
    · rw [if_pos ht] at h
      by_cases hc : r0.crc = C.crc32c c r0.data
      · rw [if_pos hc] at h
        cases h
        exact ⟨hr0, fun _ => ⟨rfl, hc⟩⟩
      · rw [if_neg hc] at h; cases h
    · rw [if_neg ht] at h
      split at h; · cases h
      cases h
      exact ⟨hr0, fun h' => absurd h' ht⟩

/-- **A step that reads other record bytes** (W1T-40): where `bs` accepts `r`, an image `bs'` with the
same length word whose record bytes decode to `r''`, which is `r` or (neither a CRC record) `r` with
another type, accepts `r''` with the same length and chain. -/
theorem decStep_congr_rec {C : WalCodec} {last : Bool} {bs bs' : List w8} {off : Nat} {c : w32}
    {r r'' : WalRec} {len : Nat} {c' : w32} (h : decStep C last bs off c = .accept r len c')
    (hl : bs.length ≤ bs'.length)
    (h8 : (bs'.drop off).take 8 = (bs.drop off).take 8)
    (hrec : C.decRec (((bs'.drop off).drop 8).take (frameCore bs off - 8)) = some r'')
    (hbr : r'' = r ∨ (r.typ ≠ crcType ∧ r''.typ ≠ crcType ∧ r''.crc = r.crc ∧ r''.data = r.data)) :
    decStep C last bs' off c = .accept r'' len c' := by
  have hcb := decStep_core_bound h
  have hrb := decStep_rec_bound h
  unfold frameCore at hrec
  rw [Nat.add_sub_cancel_left] at hrec
  unfold decStep at h ⊢
  simp only at h ⊢
  split at h; · cases h
  split at h; · cases h
  rename_i h1 h2
  rw [h8]
  split at h; · cases h
  rename_i h3
  split at h; · cases h
  rename_i h4
  split at h; · cases h
  rename_i h5
  have hl' : (bs.drop off).length ≤ (bs'.drop off).length := by
    simp only [List.length_drop]; omega
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h3,
    ite_eq_right (by omega), ite_eq_right (by omega),
    List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), hrec]
  rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)] at h
  split at h
  · cases h
  · rename_i r0 _
    by_cases ht : r0.typ ≠ crcType
    · rw [if_pos ht] at h
      by_cases hc : r0.crc = C.crc32c c r0.data
      · rw [if_pos hc] at h
        cases h
        rcases hbr with rfl | ⟨-, h2', h3', h4'⟩
        · simp only [if_pos ht, if_pos hc]
        · simp only [ne_eq, h2', not_false_eq_true, if_true, h3', h4', hc]
      · rw [if_neg hc] at h; cases h
    · rw [if_neg ht] at h
      split at h; · cases h
      rename_i hcc
      cases h
      rcases hbr with rfl | ⟨h1', -⟩
      · simp only [if_neg ht, if_neg hcc]
      · exact absurd h1' ht

/-- **The reader's step over W1's narrower clause** (design §43.3, the heart of `pendStopW_transfer` over
`W1Bytes`): a frame the image accepts, agreeing with `old` on its core but bytes 8-9, which are `old`'s or
zero, with `old`'s bytes 8-9 a writer's (`Typ89At`), is accepted by `old` too, with the same length and
chain, as the same record or (the image's of `Type` 0) that record with `old`'s type. Proof plan: the
length words agree (`hv` on bytes `< p+8`); if bytes 8 and 9 agree (or 9 is outside the core), the whole
core does (`decStep_congr`); else the image's byte 9 is 0, `old`'s is `t` in 1..6 but 4, byte 8 agrees
(the image's is not 0: `dec_zero`) and is `0x08`; `old`'s record bytes are the image's `.set 1 t`;
`DecTypSet` gives `old`'s record, of a non-CRC type, so the CRC check passes with the same chain. -/
theorem decStep_congrB {C : WalCodec} (hC : C.Ok) (hts : DecTypSet C) {old img : List w8} {p : Nat}
    {cc : w32} {r : WalRec} {len : Nat} {c' : w32} (h : decStep C true img p cc = .accept r len c')
    (hl : img.length ≤ old.length)
    (hv : ∀ b, p ≤ b → b < p + frameCore img p → b ≠ p + 8 → b ≠ p + 9 → img.getD b 0 = old.getD b 0)
    (h8 : img.getD (p + 8) 0 = old.getD (p + 8) 0 ∨ img.getD (p + 8) 0 = 0)
    (h9 : img.getD (p + 9) 0 = old.getD (p + 9) 0 ∨ img.getD (p + 9) 0 = 0)
    (ht : Typ89At old p) :
    ∃ r', decStep C true old p cc = .accept r' len c' ∧ (r' = r ∨ r.typ = 0#64) := by
  have hcb := decStep_core_bound h
  have hrb := decStep_rec_bound h
  obtain ⟨hl0, hrecI, -⟩ := decStep_accept_rec h
  have hF8 : 8 ≤ frameCore img p := by unfold frameCore; omega
  -- `getD` inside the image's core, as an element of the list
  have gI : ∀ i (hi : p + i < img.length), img.getD (p + i) 0 = (img.drop p)[i]'(by simp; omega) := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; simp
  have gO : ∀ i (hi : p + i < old.length), old.getD (p + i) 0 = (old.drop p)[i]'(by simp; omega) := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; simp
  -- the length words agree
  have hw : (old.drop p).take 8 = (img.drop p).take 8 := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]; omega
    · intro i h1 h2
      simp only [List.length_take, List.length_drop] at h1 h2
      have e := hv (p + i) (by omega) (by omega) (by omega) (by omega)
      rw [gI i (by omega), gO i (by omega)] at e
      simp only [List.getElem_take]
      exact e.symm
  by_cases hA : (frameCore img p ≤ 8 ∨ img.getD (p + 8) 0 = old.getD (p + 8) 0) ∧
      (frameCore img p ≤ 9 ∨ img.getD (p + 9) 0 = old.getD (p + 9) 0)
  · refine ⟨r, decStep_congr h hl (fun b hb1 hb2 => ?_), .inl rfl⟩
    by_cases e8 : b = p + 8
    · subst e8; rcases hA.1 with h' | h'
      · omega
      · exact h'.symm
    by_cases e9 : b = p + 9
    · subst e9; rcases hA.2 with h' | h'
      · omega
      · exact h'.symm
    exact (hv b hb1 hb2 e8 e9).symm
  -- the record bytes of the image and of `old`
  generalize hxI : ((img.drop p).drop 8).take (frameCore img p - 8) = xI at hrecI
  generalize hxO : ((old.drop p).drop 8).take (frameCore img p - 8) = xO
  have hxIl : xI.length = frameCore img p - 8 := by rw [← hxI]; simp; omega
  have hxOl : xO.length = frameCore img p - 8 := by rw [← hxO]; simp; omega
  have eI : ∀ i (hi : i < xI.length), xI[i] = img.getD (p + 8 + i) 0 := by
    intro i hi; subst hxI; simp only [List.getElem_take, List.getElem_drop]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at hi; omega)]; simp; congr 1; omega
  have eO : ∀ i (hi : i < xO.length), xO[i] = old.getD (p + 8 + i) 0 := by
    intro i hi; subst hxO; simp only [List.getElem_take, List.getElem_drop]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at hi; omega)]; simp; congr 1; omega
  -- byte 8, if in the core, is not zero in the image (`dec_zero`)
  have h8n : 9 ≤ frameCore img p → img.getD (p + 8) 0 ≠ 0#8 := by
    intro h9 hz
    obtain ⟨y, ys, hy⟩ : ∃ y ys, xI = y :: ys := by
      cases xI with
      | nil => simp at hxIl; omega
      | cons y ys => exact ⟨y, ys, rfl⟩
    have := eI 0 (by omega)
    simp only [hy, List.getElem_cons_zero, Nat.add_zero] at this
    rw [hy, this, hz, hC.dec_zero] at hrecI
    cases hrecI
  have hA8 : frameCore img p ≤ 8 ∨ img.getD (p + 8) 0 = old.getD (p + 8) 0 := by
    by_cases h9 : 9 ≤ frameCore img p
    · rcases h8 with h' | h'
      · exact .inr h'
      · exact absurd h' (h8n h9)
    · exact .inl (by omega)
  have h9c : 10 ≤ frameCore img p ∧ img.getD (p + 9) 0 ≠ old.getD (p + 9) 0 := by
    by_cases h10 : 10 ≤ frameCore img p
    · refine ⟨h10, fun e => hA ⟨hA8, .inr e⟩⟩
    · exact absurd ⟨hA8, .inl (by omega)⟩ hA
  obtain ⟨h10, hne9⟩ := h9c
  have hi9 : img.getD (p + 9) 0 = 0#8 := by
    rcases h9 with h' | h'
    · exact absurd h' hne9
    · exact h'
  have he8 : img.getD (p + 8) 0 = old.getD (p + 8) 0 := by
    rcases hA8 with h' | h'
    · omega
    · exact h'
  -- `old`'s bytes 8-9: the tag and a writer type
  rcases ht with ht | ⟨ht8, ht9⟩
  · exact absurd h (decStep_zeroWord C true (fun j hj =>
      (hv (p + j) (by omega) (by omega) (by omega) (by omega)).trans (ht j hj)) r len c')
  have hO8 : old.getD (p + 8) 0 = 8#8 := by
    rcases ht8 with h' | h'
    · exact h'
    · exact absurd (he8.trans h') (h8n (by omega))
  have hO9 : 1 ≤ (old.getD (p + 9) 0).toNat ∧ (old.getD (p + 9) 0).toNat ≤ 6 ∧
      old.getD (p + 9) 0 ≠ 4#8 := by
    rcases ht9 with h' | h'
    · exact absurd (hi9.trans h'.symm) hne9
    · exact h'
  generalize htt : old.getD (p + 9) 0 = t at hO9
  -- the image's record bytes are `old`'s with byte 1 zeroed; `old`'s are themselves with byte 1 `t`
  have hxIs : xI = xO.set 1 0#8 := by
    apply List.ext_getElem
    · simp [hxIl, hxOl]
    · intro i h1 h2
      rw [List.getElem_set, eI i h1]
      split
      · rename_i e; subst e; exact hi9
      · rw [eO i (by simpa using h2)]
        rcases Nat.lt_or_ge i 1 with hi | hi
        · have : i = 0 := by omega
          subst this; exact he8
        · exact hv (p + 8 + i) (by omega) (by omega) (by omega) (by omega)
  have hxOs : xO.set 1 t = xO := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      rw [List.getElem_set]
      split
      · rename_i e; subst e; rw [eO 1 h2]; exact htt.symm
      · rfl
  have hhd : xO.head? = some 8#8 := by
    cases xO with
    | nil => simp at hxOl; omega
    | cons y ys =>
      have := eO 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at this
      exact congrArg some (this.trans hO8)
  have htl : t.toNat < 128 := by omega
  obtain ⟨hsome, hrel⟩ := hts xO t hhd htl
  rw [← hxIs, hrecI, hxOs] at hsome
  obtain ⟨r'', hr''⟩ := Option.isSome_iff_exists.1 (by rw [hsome]; rfl : (C.decRec xO).isSome)
  have hrel' := hrel r'' r (by rw [hxOs]; exact hr'') (by rw [← hxIs]; exact hrecI)
  have hrecO : C.decRec (((old.drop p).drop 8).take (frameCore img p - 8)) = some r'' := by
    rw [hxO]; exact hr''
  have hO := decStep_congr_rec h hl hw hrecO (by
    rcases hrel' with e | ⟨e, h0⟩
    · exact .inl e
    · refine .inr ⟨by rw [h0]; decide, ?_, by rw [e], by rw [e]⟩
      rw [e]; show BitVec.ofNat 64 t.toNat ≠ crcType
      intro hc
      apply hO9.2.2
      have := congrArg BitVec.toNat hc
      simp [crcType] at this
      apply BitVec.eq_of_toNat_eq
      simp; omega)
  refine ⟨r'', hO, ?_⟩
  rcases hrel' with e | ⟨-, h0⟩
  · exact .inl e
  · exact .inr h0

/-- **`Typ89At` survives zeroing bytes** (each of the frame's first ten bytes the same or 0). -/
theorem Typ89At.mono {old img : List w8} {p : Nat}
    (hv : ∀ j, j < 10 → img.getD (p + j) 0 = old.getD (p + j) 0 ∨ img.getD (p + j) 0 = 0#8)
    (h : Typ89At old p) : Typ89At img p := by
  rcases h with hz | ⟨h8, h9⟩
  · exact .inl fun j hj => (hv j (by omega)).elim (fun e => e.trans (hz j hj)) id
  · refine .inr ⟨?_, ?_⟩
    · rcases hv 8 (by omega) with e | e
      · rw [e]; exact h8
      · exact .inr e
    · rcases hv 9 (by omega) with e | e
      · rw [e]; exact h9
      · exact .inl e

/-- **The frame the reader starts at is on its path.** -/
theorem Typ89.head {C : WalCodec} {bs : List w8} {off : Nat} {c : w32} (h : Typ89 C bs off c) :
    Typ89At bs off := by
  apply h
  cases hd : decStep C true bs off c with
  | stop s => right; rw [walDecodeFrom_unfold, hd]
  | accept r len c' => left; rw [acceptsFrom_accept hd]; exact List.mem_cons_self ..

/-- **`Typ89` past an accepted frame.** -/
theorem Typ89.next {C : WalCodec} {bs : List w8} {off : Nat} {c : w32} {r : WalRec} {len : Nat}
    {c' : w32} (hd : decStep C true bs off c = .accept r len c') (h : Typ89 C bs off c) :
    Typ89 C bs (off + len) c' := by
  intro p hp
  apply h
  rcases hp with hp | hp
  · left; rw [acceptsFrom_accept hd]; exact List.mem_cons_of_mem _ hp
  · right; rw [walDecodeFrom_unfold C true bs off, hd]; exact hp

/-- **The image's reader stays on `old`'s path, and `Typ89` carries over** (W1T-40, over W1's narrower
clause): each frame the image accepts agrees with `old`'s on its core but bytes 8-9, every byte from
`off` on is `old`'s or zero, and `Typ89` of `old` from `off`. -/
theorem typ89_transferB {C : WalCodec} (hC : C.Ok) (hts : DecTypSet C) {old img : List w8}
    (hl : img.length ≤ old.length) (off : Nat) (c : w32)
    (hag : ∀ p cc r len c', p ∈ acceptsFrom C true img off c → decStep C true img p cc = .accept r len c' →
      ∀ b, p ≤ b → b < p + frameCore img p → b ≠ p + 8 → b ≠ p + 9 → img.getD b 0 = old.getD b 0)
    (hvals : ∀ b, off ≤ b → img.getD b 0 = old.getD b 0 ∨ img.getD b 0 = 0)
    (h : Typ89 C old off c) : Typ89 C img off c := by
  have hm0 : Typ89At img off := Typ89At.mono (fun j _ => hvals (off + j) (by omega)) h.head
  intro p hp
  cases himg : decStep C true img off c with
  | stop s =>
    rw [acceptsFrom_unfold, himg, walDecodeFrom_unfold, himg] at hp
    rcases hp with hp | hp
    · simp at hp
    · subst hp; exact hm0
  | accept r len c' =>
    have hm : off ∈ acceptsFrom C true img off c := by
      rw [acceptsFrom_accept himg]; exact List.mem_cons_self ..
    obtain ⟨r', hold, -⟩ := decStep_congrB hC hts himg hl (hag off c r len c' hm himg)
      (hvals (off + 8) (by omega)) (hvals (off + 9) (by omega)) h.head
    have hb := decStep_rec_bound himg
    rw [acceptsFrom_accept himg, walDecodeFrom_unfold C true img off, himg] at hp
    simp only [List.mem_cons] at hp
    rcases hp with (rfl | hp) | hp
    · exact hm0
    · exact typ89_transferB hC hts hl (off + len) c'
        (fun p cc r' len' c'' hp' => hag p cc r' len' c'' (by
          rw [acceptsFrom_accept himg]; exact List.mem_cons_of_mem _ hp'))
        (fun b hb' => hvals b (by omega)) (h.next hold) p (.inl hp)
    · exact typ89_transferB hC hts hl (off + len) c'
        (fun p cc r' len' c'' hp' => hag p cc r' len' c'' (by
          rw [acceptsFrom_accept himg]; exact List.mem_cons_of_mem _ hp'))
        (fun b hb' => hvals b (by omega)) (h.next hold) p (.inr hp)
termination_by img.length - off
decreasing_by all_goals omega

/-- **`RestEnc` carries over under W1's narrower clause** (`restEnc_transfer` over `W1Bytes`, W1T-40):
`old`'s reader accepts at each of the image's frames the same record, or the image's is of `Type` 0
(`decStep_congrB`). -/
theorem restEnc_transferB {C : WalCodec} (hC : C.Ok) (hts : DecTypSet C) {Mr : WalMarshal}
    {old img : List w8} (hl : img.length ≤ old.length) (off : Nat) (c : w32)
    (hag : ∀ p cc r len c', p ∈ acceptsFrom C true img off c → decStep C true img p cc = .accept r len c' →
      ∀ b, p ≤ b → b < p + frameCore img p → b ≠ p + 8 → b ≠ p + 9 → img.getD b 0 = old.getD b 0)
    (hvals : ∀ b, off ≤ b → img.getD b 0 = old.getD b 0 ∨ img.getD b 0 = 0)
    (hty : Typ89 C old off c) (h : RestEnc C Mr old off c) : RestEnc C Mr img off c := by
  intro y hy
  rw [walDecodeFrom_unfold] at hy
  split at hy
  · simp at hy
  · rename_i r len c' himg
    have hm : off ∈ acceptsFrom C true img off c := by
      rw [acceptsFrom_accept himg]; exact List.mem_cons_self ..
    obtain ⟨r', h', hrr⟩ := decStep_congrB hC hts himg hl (hag off c r len c' hm himg)
      (hvals (off + 8) (by omega)) (hvals (off + 9) (by omega)) hty.head
    have hold : (walDecodeFrom C true old off c).recs =
        r' :: (walDecodeFrom C true old (off + len) c').recs := by
      rw [walDecodeFrom_unfold C true old, h']
    have hb := decStep_rec_bound himg
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · rcases hrr with rfl | h0
      · exact h _ (by rw [hold]; exact List.mem_cons_self ..)
      · exact .inl h0
    · refine restEnc_transferB hC hts hl (off + len) c'
        (fun p cc r' len' c'' hp => hag p cc r' len' c'' ?_)
        (fun b hb' => hvals b (by omega)) (hty.next h') (fun y hy => h y ?_) y hy
      · rw [acceptsFrom_accept himg]; exact List.mem_cons_of_mem _ hp
      · rw [hold]; exact List.mem_cons_of_mem _ hy
termination_by img.length - off
decreasing_by omega

/-- **`RestEnc` carries over to an image that agrees with `old` on every frame its reader accepts**: the
image's reader accepts `old`'s records, so what it reads is a prefix of what `old`'s does. -/
theorem restEnc_transfer {C : WalCodec} {Mr : WalMarshal} {old img : List w8}
    (hl : img.length ≤ old.length) (off : Nat) (c : w32)
    (hag : ∀ p cc r len c', p ∈ acceptsFrom C true img off c → decStep C true img p cc = .accept r len c' →
      ∀ b, p ≤ b → b < p + frameCore img p → img.getD b 0 = old.getD b 0)
    (h : RestEnc C Mr old off c) : RestEnc C Mr img off c := by
  intro y hy
  rw [walDecodeFrom_unfold] at hy
  split at hy
  · simp at hy
  · rename_i r len c' himg
    have hm : off ∈ acceptsFrom C true img off c := by
      rw [acceptsFrom_accept himg]; exact List.mem_cons_self ..
    have h' := decStep_congr himg hl (fun b hb1 hb2 => (hag off c r len c' hm himg b hb1 hb2).symm)
    have hold : (walDecodeFrom C true old off c).recs = r :: (walDecodeFrom C true old (off + len) c').recs := by
      rw [walDecodeFrom_unfold C true old, h']
    have hb := decStep_rec_bound himg
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact h y (by rw [hold]; exact List.mem_cons_self ..)
    · refine restEnc_transfer hl (off + len) c' (fun p cc r' len' c'' hp => hag p cc r' len' c'' ?_)
        (fun y hy => h y ?_) y hy
      · rw [acceptsFrom_accept himg]; exact List.mem_cons_of_mem _ hp
      · rw [hold]; exact List.mem_cons_of_mem _ hy
termination_by img.length - off
decreasing_by omega

/-- **`HeadAt` carries over to an image that agrees with `old` on the frame it accepts** (and is `old`'s
or zero past `off`): the frame's core is `old`'s, its padding zero in both. -/
theorem headAt_transfer {C : WalCodec} {old img : List w8} (hl : img.length ≤ old.length) {off : Nat}
    {c : w32}
    (hag : ∀ r len c', decStep C true img off c = .accept r len c' →
      ∀ b, off ≤ b → b < off + frameCore img off → img.getD b 0 = old.getD b 0)
    (hvals : ∀ b, off ≤ b → img.getD b 0 = old.getD b 0 ∨ img.getD b 0 = 0)
    (h : HeadAt C old off c) : HeadAt C img off c := by
  intro r len c' himg
  have hag0 := hag r len c' himg
  have h' := decStep_congr himg hl (fun b hb1 hb2 => (hag0 b hb1 hb2).symm)
  obtain ⟨y, h1, h2, h3, rest, hbs⟩ := h r len c' h'
  refine ⟨y, h1, h2, h3, ?_⟩
  generalize hx : (C.encRec y).set 1 0#8 = x at hbs
  have hfit : x.length < 2 ^ 56 := by rw [← hx, List.length_set]; exact h3
  have hp := framePad_lt x.length
  have htakeO : (old.drop off).take 8 = u64Le (encodeFrameSize x.length).1 := by
    rw [← hbs]; simp only [frame, List.append_assoc]
    exact List.take_left' (u64Le_length _)
  have hl' := decStep_accept_len h'
  rw [htakeO, u64Le_to_word, decodeFrameSize_encode _ hfit] at hl'
  simp only at hl'
  have hrb := decStep_rec_bound himg
  have hcb := decStep_core_bound himg
  have hc8 : 8 ≤ frameCore img off := by unfold frameCore; omega
  have hlenO : (old.drop off).length = 8 + x.length + framePad x.length + rest.length := by
    rw [← hbs, List.length_append, frame_length]
  have hOld : ∀ i (hi : i < (old.drop off).length), old.getD (off + i) 0 = (old.drop off)[i]'hi := by
    intro i hi
    have hi' := hi
    simp only [List.length_drop] at hi'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getElem_drop]
  have hImg : ∀ i (hi : off + i < img.length), img.getD (off + i) 0 = (img.drop off)[i]'(by simp; omega) := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_drop]
  -- the header: the image's is `old`'s
  have hhd : (img.drop off).take 8 = (old.drop off).take 8 := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]; omega
    · intro i h1 h2
      simp only [List.length_take, List.length_drop] at h1 h2
      have := hag0 (off + i) (by omega) (by omega)
      rw [hImg i (by omega), hOld i (by simp only [List.length_drop]; omega)] at this
      simp only [List.getElem_take]
      exact this
  have hcI : frameCore img off = 8 + x.length := by
    unfold frameCore; rw [hhd, htakeO, u64Le_to_word, decodeFrameSize_encode _ hfit]
  -- every byte of the frame agrees
  have hall : (img.drop off).take (frame x).length = (old.drop off).take (frame x).length := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, frame_length]; omega
    · intro i h1 h2
      simp only [List.length_take, List.length_drop, frame_length] at h1 h2
      simp only [List.getElem_take]
      rw [← hImg i (by omega), ← hOld i (by simp only [List.length_drop]; omega)]
      by_cases hi : i < 8 + x.length
      · exact hag0 (off + i) (by omega) (by omega)
      · have hz : old.getD (off + i) 0 = 0 := by
          rw [hOld i (by simp only [List.length_drop]; omega)]
          simp only [← hbs, frame, List.append_assoc]
          rw [List.getElem_append_right (by simp [u64Le_length]; omega),
            List.getElem_append_right (by simp [u64Le_length]; omega),
            List.getElem_append_left (by simp [u64Le_length]; omega)]
          simp
        rcases hvals (off + i) (by omega) with e | e
        · exact e
        · rw [e, hz]
  rw [List.prefix_iff_eq_take, hall, ← hbs, List.take_left' rfl]

/-- **The record bytes of a frame at `off`, by offset** (`getD` past the length word). -/
theorem getD_frame_prefix {bs x : List w8} {off : Nat} (h : frame x <+: bs.drop off) (i : Nat)
    (hi : i < x.length) : bs.getD (off + 8 + i) 0 = x[i] := by
  obtain ⟨t, ht⟩ := h
  have e := congrArg (fun l => l[8 + i]?) ht
  simp only [frame, List.append_assoc, List.getElem?_drop] at e
  rw [List.getElem?_append_right (by rw [u64Le_length]; omega), u64Le_length,
    show 8 + i - 8 = i by omega, List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at e
  rw [List.getD_eq_getElem?_getD, show off + 8 + i = off + (8 + i) by omega, ← e]
  rfl

/-- **`HeadAt` carries over under W1's narrower clause** (`headAt_transfer` over `W1Bytes`, W1T-41): the
image's whole core is `old`'s. Its byte 8 is not zero (`dec_zero`), so `old`'s; `old` accepts there
(`decStep_congrB`), so its frame is a torn head, whose byte 9 is 0: the image's (`old`'s or 0) too. -/
theorem headAt_transferB {C : WalCodec} (hC : C.Ok) (hts : DecTypSet C) {old img : List w8}
    (hl : img.length ≤ old.length) {off : Nat} {c : w32}
    (hag : ∀ r len c', decStep C true img off c = .accept r len c' →
      ∀ b, off ≤ b → b < off + frameCore img off → b ≠ off + 8 → b ≠ off + 9 →
        img.getD b 0 = old.getD b 0)
    (hvals : ∀ b, off ≤ b → img.getD b 0 = old.getD b 0 ∨ img.getD b 0 = 0)
    (hty : Typ89At old off) (h : HeadAt C old off c) : HeadAt C img off c := by
  refine headAt_transfer hl (fun r len c' himg => ?_) hvals h
  have hag0 := hag r len c' himg
  obtain ⟨r', h', -⟩ := decStep_congrB hC hts himg hl hag0 (hvals (off + 8) (by omega))
    (hvals (off + 9) (by omega)) hty
  obtain ⟨y, -, -, h3, rest, hbs⟩ := h r' len c' h'
  generalize hx : (C.encRec y).set 1 0#8 = x at hbs
  have hfit : x.length < 2 ^ 56 := by rw [← hx, List.length_set]; exact h3
  have hcb := decStep_core_bound himg
  have hrb := decStep_rec_bound himg
  have hc8 : 8 ≤ frameCore img off := by unfold frameCore; omega
  have htakeO : (old.drop off).take 8 = u64Le (encodeFrameSize x.length).1 := by
    rw [← hbs]; simp only [frame, List.append_assoc]
    exact List.take_left' (u64Le_length _)
  have hlenO : (old.drop off).length = 8 + x.length + framePad x.length + rest.length := by
    rw [← hbs, List.length_append, frame_length]
  have hhd : (img.drop off).take 8 = (old.drop off).take 8 := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]; omega
    · intro i h1 h2
      simp only [List.length_take, List.length_drop] at h1 h2
      have := hag0 (off + i) (by omega) (by omega) (by omega) (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
      simp only [Option.getD_some] at this
      simp only [List.getElem_take, List.getElem_drop]
      exact this
  have hcI : frameCore img off = 8 + x.length := by
    unfold frameCore; rw [hhd, htakeO, u64Le_to_word, decodeFrameSize_encode _ hfit]
  intro b hb1 hb2
  by_cases e8 : b = off + 8
  · subst e8
    rcases hvals (off + 8) (by omega) with e | e
    · exact e
    · exfalso
      obtain ⟨-, hrecI, -⟩ := decStep_accept_rec himg
      have hxl : 0 < (((img.drop off).drop 8).take (frameCore img off - 8)).length := by
        simp only [List.length_take, List.length_drop]; omega
      obtain ⟨z, zs, hz⟩ := List.exists_cons_of_length_pos hxl
      have hz0 : z = 0#8 := by
        have e0 := congrArg (fun l => l[0]?) hz
        simp only [List.getElem?_take, List.getElem?_drop, List.getElem?_cons_zero] at e0
        rw [if_pos (by omega)] at e0
        have e' := e
        rw [List.getD_eq_getElem?_getD, show off + 8 = off + (8 + 0) by rfl, e0] at e'
        exact e'
      rw [hz, hz0, hC.dec_zero] at hrecI
      cases hrecI
  by_cases e9 : b = off + 9
  · subst e9
    have hx1 : 1 < x.length := by omega
    have hO : old.getD (off + 9) 0 = 0#8 := by
      have := getD_frame_prefix ⟨rest, hbs⟩ 1 hx1
      rw [show off + 8 + 1 = off + 9 by omega] at this
      rw [this]; simp only [← hx, List.getElem_set_self]
    rcases hvals (off + 9) (by omega) with e | e
    · exact e
    · rw [e, hO]; rfl
  exact hag0 b hb1 hb2 e8 e9

/-- **A pending run carries over to an image that agrees with `old` on every frame it accepts** (the
image no longer than `old`, its bytes from `off` `old`'s or zero): from `off`, the image's reader accepts a prefix of `old`'s pending run, then
stops, at nothing or a type-0 record, `RestEnc` kept (`restEnc_transfer`). -/
theorem pendStopW_transfer {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {old img : List w8}
    (hl : img.length ≤ old.length) :
    ∀ (es : List EntryM) (off : Nat) (c : w32),
    RecsFit C (chainRecs C c (pendDs Mr es)) →
    recFrames C (chainRecs C c (pendDs Mr es)) <+: old.drop off →
    StopAt C true old (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
      (crcAfter C c (pendDs Mr es)) →
    RestEnc C Mr old (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
      (crcAfter C c (pendDs Mr es)) →
    HeadAt C old (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
      (crcAfter C c (pendDs Mr es)) →
    (∀ p cc r len c', p ∈ acceptsFrom C true img off c → decStep C true img p cc = .accept r len c' →
      ∀ b, p ≤ b → b < p + frameCore img p → img.getD b 0 = old.getD b 0) →
    (∀ b, off ≤ b → img.getD b 0 = old.getD b 0 ∨ img.getD b 0 = 0) →
    PendStopW C Mr img off c
  | [], off, c, _, _, hst, hre, hhd, hag, hvals => by
    have e1 : off + (recFrames C (chainRecs C c (pendDs Mr ([] : List EntryM)))).length = off := by
      simp [pendDs, chainRecs, recFrames_nil]
    have e2 : crcAfter C c (pendDs Mr ([] : List EntryM)) = c := by simp [pendDs, crcAfter]
    refine ⟨[], fun _ h => by simp [pendDs, chainRecs] at h, by simp [pendDs, chainRecs, recFrames_nil],
      ?_, ?_, ?_⟩
    · rw [e1, e2] at hst ⊢
      intro r len c' h
      have hm : off ∈ acceptsFrom C true img off c := by
        rw [acceptsFrom_accept h]; exact List.mem_cons_self ..
      exact hst r len c' (decStep_congr h hl (fun b hb1 hb2 => (hag off c r len c' hm h b hb1 hb2).symm))
    · rw [e1, e2] at hre ⊢
      exact restEnc_transfer hl off c hag hre
    · rw [e1, e2] at hhd ⊢
      exact headAt_transfer hl (fun r len c' h => hag off c r len c'
        (by rw [acceptsFrom_accept h]; exact List.mem_cons_self ..) h) hvals hhd
  | e :: es, off, c, hfit, hpre, hst, hre, hhd, hag, hvals => by
    generalize hr : (⟨entryType, C.crc32c c (Mr.encEntry e), Mr.encEntry e⟩ : WalRec) = r
    have hX : chainRecs C c (pendDs Mr (e :: es)) =
        r :: chainRecs C (C.crc32c c (Mr.encEntry e)) (pendDs Mr es) := by
      rw [← hr]; rfl
    have hA : crcAfter C c (pendDs Mr (e :: es)) =
        crcAfter C (C.crc32c c (Mr.encEntry e)) (pendDs Mr es) := rfl
    rw [hX] at hfit hpre hst hre hhd
    rw [hA] at hst hre hhd
    have hrt : r.typ ≠ crcType := by rw [← hr]; show entryType ≠ crcType; unfold entryType crcType; decide
    have hcrc : CrcOk C c r := by unfold CrcOk; rw [if_pos hrt, ← hr]
    have hnext : crcNext C c r = C.crc32c c (Mr.encEntry e) := by
      unfold crcNext; rw [if_pos hrt, ← hr]
    obtain ⟨t, ht⟩ := hpre
    rw [recFrames_cons, List.append_assoc] at ht
    replace ht := ht.symm
    have hfr0 := hfit r (List.mem_cons_self ..)
    have hold := decStep_frame hC true hfr0 ht hcrc
    rw [hnext] at hold
    have hcO : frameCore old off = 8 + (C.encRec r).length := by
      unfold frameCore
      have htake : (old.drop off).take 8 = u64Le (encodeFrameSize (C.encRec r).length).1 := by
        rw [ht]; simp only [frame, List.append_assoc]
        exact List.take_left' (u64Le_length _)
      rw [htake, u64Le_to_word, decodeFrameSize_encode _ hfr0]
    cases himg : decStep C true img off c with
    | stop sx => exact (pendStop_nil (fun r' len c' h => by rw [himg] at h; cases h)).toW
    | accept r1 len1 c1 =>
      have hm : off ∈ acceptsFrom C true img off c := by
        rw [acceptsFrom_accept himg]; exact List.mem_cons_self ..
      have hag0 := hag off c r1 len1 c1 hm himg
      have h' := decStep_congr himg hl (fun b hb1 hb2 => (hag0 b hb1 hb2).symm)
      rw [hold] at h'
      simp only [DecStep.accept.injEq] at h'
      obtain ⟨rfl, rfl, rfl⟩ := h'
      have hcb := decStep_core_bound himg
      have hrb := decStep_rec_bound himg
      -- the image's core is `old`'s: the same length word
      have hcI : frameCore img off = 8 + (C.encRec r).length := by
        rw [← hcO]
        have hc8 : 8 ≤ frameCore img off := by unfold frameCore; omega
        unfold frameCore
        congr 4
        apply List.ext_getElem
        · simp only [List.length_take, List.length_drop]
          have := decStep_core_bound hold
          omega
        · intro i h1 h2
          simp only [List.length_take, List.length_drop] at h1 h2
          have := hag0 (off + i) (by omega) (by unfold frameCore at hc8 ⊢; omega)
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
          simp only [Option.getD_some] at this
          simp only [List.getElem_take, List.getElem_drop]
          exact this
      have hfit' : RecsFit C (chainRecs C (C.crc32c c (Mr.encEntry e)) (pendDs Mr es)) :=
        fun q hq => hfit q (List.mem_cons_of_mem _ hq)
      have hpre' : recFrames C (chainRecs C (C.crc32c c (Mr.encEntry e)) (pendDs Mr es)) <+:
          old.drop (off + (frame (C.encRec r)).length) := by
        refine ⟨t, ?_⟩
        rw [← List.drop_drop, ht, List.drop_left]
      have hst' : StopAt C true old (off + (frame (C.encRec r)).length +
          (recFrames C (chainRecs C (C.crc32c c (Mr.encEntry e)) (pendDs Mr es))).length)
          (crcAfter C (C.crc32c c (Mr.encEntry e)) (pendDs Mr es)) := by
        rwa [recFrames_cons, List.length_append, ← Nat.add_assoc] at hst
      have hre' : RestEnc C Mr old (off + (frame (C.encRec r)).length +
          (recFrames C (chainRecs C (C.crc32c c (Mr.encEntry e)) (pendDs Mr es))).length)
          (crcAfter C (C.crc32c c (Mr.encEntry e)) (pendDs Mr es)) := by
        rwa [recFrames_cons, List.length_append, ← Nat.add_assoc] at hre
      have hhd' : HeadAt C old (off + (frame (C.encRec r)).length +
          (recFrames C (chainRecs C (C.crc32c c (Mr.encEntry e)) (pendDs Mr es))).length)
          (crcAfter C (C.crc32c c (Mr.encEntry e)) (pendDs Mr es)) := by
        rwa [recFrames_cons, List.length_append, ← Nat.add_assoc] at hhd
      have hag' : ∀ p cc r' len c', p ∈ acceptsFrom C true img (off + (frame (C.encRec r)).length)
          (C.crc32c c (Mr.encEntry e)) → decStep C true img p cc = .accept r' len c' →
          ∀ b, p ≤ b → b < p + frameCore img p → img.getD b 0 = old.getD b 0 := by
        intro p cc r' len c' hp
        apply hag p cc r' len c'
        rw [acceptsFrom_accept himg]; exact List.mem_cons_of_mem _ hp
      obtain ⟨es', hf', hp', hs', hr', hh'⟩ := pendStopW_transfer hC hl es _ _ hfit' hpre' hst' hre' hhd' hag'
        (fun b hb => hvals b (by omega))
      have hX' : chainRecs C c (pendDs Mr (e :: es')) =
          r :: chainRecs C (C.crc32c c (Mr.encEntry e)) (pendDs Mr es') := by
        rw [← hr]; rfl
      refine ⟨e :: es', ?_, ?_, ?_, ?_, ?_⟩
      · rw [hX']
        intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hfr0
        · exact hf' q hq
      · rw [hX', recFrames_cons]
        obtain ⟨u, hu⟩ := hp'
        refine ⟨u, ?_⟩
        have hfr : (img.drop off).take (frame (C.encRec r)).length = frame (C.encRec r) := by
          apply List.ext_getElem
          · simp only [List.length_take, List.length_drop]; omega
          · intro i h1 h2
            simp only [List.length_take, List.length_drop] at h1
            have hi : i < (frame (C.encRec r)).length := by omega
            have e2 := congrArg (fun l => l[i]?) ht
            simp only [List.getElem?_drop] at e2
            rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at e2
            have hio : off + i < old.length := by
              have := (List.getElem?_eq_some_iff.1 e2).1; exact this
            have hoi : old[off + i] = (frame (C.encRec r))[i] := (List.getElem?_eq_some_iff.1 e2).2
            simp only [List.getElem_take, List.getElem_drop]
            rw [← hoi]
            have hgi : img.getD (off + i) 0 = old.getD (off + i) 0 := by
              by_cases hc : i < 8 + (C.encRec r).length
              · exact hag0 (off + i) (by omega) (by rw [hcI]; omega)
              · rcases hvals (off + i) (by omega) with h | h
                · exact h
                · rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hio, Option.getD_some, hoi]
                  simp only [frame, List.append_assoc]
                  rw [List.getElem_append_right (by rw [u64Le_length]; omega),
                    List.getElem_append_right (by rw [u64Le_length]; omega), List.getElem_replicate]
                  rfl
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hio] at hgi
            simpa using hgi
        rw [List.append_assoc, hu]
        have := List.take_append_drop (frame (C.encRec r)).length (img.drop off)
        rw [hfr, List.drop_drop] at this
        exact this
      · have hA' : crcAfter C c (pendDs Mr (e :: es')) =
            crcAfter C (C.crc32c c (Mr.encEntry e)) (pendDs Mr es') := rfl
        rw [hX', hA', recFrames_cons, List.length_append, ← Nat.add_assoc]
        exact hs'
      · have hA' : crcAfter C c (pendDs Mr (e :: es')) =
            crcAfter C (C.crc32c c (Mr.encEntry e)) (pendDs Mr es') := rfl
        rw [hX', hA', recFrames_cons, List.length_append, ← Nat.add_assoc]
        exact hr'
      · have hA' : crcAfter C c (pendDs Mr (e :: es')) =
            crcAfter C (C.crc32c c (Mr.encEntry e)) (pendDs Mr es') := rfl
        rw [hX', hA', recFrames_cons, List.length_append, ← Nat.add_assoc]
        exact hh'

/-- **`dec_zero` at an accepted frame** (W1T-41): the record bytes' first byte, if in the core, is not 0. -/
theorem decStep_byte8_ne {C : WalCodec} (hC : C.Ok) {last : Bool} {bs : List w8} {p : Nat} {c : w32}
    {r : WalRec} {len : Nat} {c' : w32} (h : decStep C last bs p c = .accept r len c')
    (h9 : 9 ≤ frameCore bs p) : bs.getD (p + 8) 0 ≠ 0#8 := by
  intro e
  have hcb := decStep_core_bound h
  obtain ⟨-, hrecI, -⟩ := decStep_accept_rec h
  have hxl : 0 < (((bs.drop p).drop 8).take (frameCore bs p - 8)).length := by
    simp only [List.length_take, List.length_drop]; omega
  obtain ⟨z, zs, hz⟩ := List.exists_cons_of_length_pos hxl
  have e0 := congrArg (fun l => l[0]?) hz
  simp only [List.getElem?_take, List.getElem?_drop, List.getElem?_cons_zero] at e0
  rw [if_pos (by omega)] at e0
  have e' := e
  rw [List.getD_eq_getElem?_getD, show p + 8 = p + (8 + 0) by rfl, e0] at e'
  rw [hz, show z = 0#8 from e', hC.dec_zero] at hrecI
  cases hrecI

/-- **The bytes of a list at `off`, by offset.** -/
theorem getD_of_drop_eq {bs l t : List w8} {off : Nat} (h : bs.drop off = l ++ t) (i : Nat)
    (hi : i < l.length) : bs.getD (off + i) 0 = l[i] := by
  have e := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_drop] at e
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at e
  rw [List.getD_eq_getElem?_getD, e]; rfl

/-- **A list read byte by byte at `off`** is a prefix of `bs.drop off`. -/
theorem drop_eq_of_getD {bs l : List w8} {off : Nat} (hl : off + l.length ≤ bs.length)
    (h : ∀ i (hi : i < l.length), bs.getD (off + i) 0 = l[i]) :
    bs.drop off = l ++ (bs.drop off).drop l.length := by
  have ht : (bs.drop off).take l.length = l := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]; omega
    · intro i h1 h2
      have := h i h2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
      simp only [List.getElem_take, List.getElem_drop]
      exact this
  conv => lhs; rw [← List.take_append_drop l.length (bs.drop off)]
  rw [ht]

/-- **A frame's padding is zeros.** -/
theorem frame_getElem_pad (x : List w8) (i : Nat) (h1 : 8 + x.length ≤ i)
    (h2 : i < (frame x).length) : (frame x)[i] = 0#8 := by
  simp only [frame, List.append_assoc]
  rw [List.getElem_append_right (by rw [u64Le_length]; omega),
    List.getElem_append_right (by rw [u64Le_length]; omega), List.getElem_replicate]

/-- **A torn head's frame is the frame with byte 9 zeroed** (record bytes of at least two bytes). -/
theorem frame_set1 (x : List w8) (v : w8) (hx : 1 < x.length) :
    frame (x.set 1 v) = (frame x).set 9 v := by
  simp only [frame, List.length_set, List.append_assoc]
  rw [List.set_append_right _ _ (by rw [u64Le_length]; omega), u64Le_length,
    List.set_append_left _ _ (by omega)]

/-- **`enc_head` as a hypothesis** (W1T-41; a `WalCodec.Ok` field in step 3): a writer record's
encoding starts with the `Type` field, tag `0x08` and the type as one byte. -/
def EncHead (C : WalCodec) : Prop :=
  ∀ r, TypOk r → (C.encRec r).take 2 = [8#8, BitVec.ofNat 8 r.typ.toNat]

/-- **A writer's frame has `Typ89At`** (`EncHead`): byte 8 the tag, byte 9 a non-CRC type. -/
theorem typ89At_frame {C : WalCodec} (hh : EncHead C) {bs t : List w8} {p : Nat} {r : WalRec}
    (ht : TypOk r) (hc : r.typ ≠ crcType) (h : bs.drop p = frame (C.encRec r) ++ t) :
    Typ89At bs p := by
  have e := hh r ht
  have hl2 : 2 ≤ (C.encRec r).length := by
    have := congrArg List.length e; simp at this; omega
  have h' : bs.drop (p + 8) = C.encRec r ++ (List.replicate (framePad (C.encRec r).length) 0#8 ++ t) := by
    rw [← List.drop_drop, h]; simp only [frame, List.append_assoc]
    rw [List.drop_left' (u64Le_length _)]
  have g0 := getD_of_drop_eq h' 0 (by omega)
  have g1 := getD_of_drop_eq h' 1 (by omega)
  have x0 : (C.encRec r)[0] = 8#8 := by
    have := congrArg (fun l => l[0]?) e
    simp only [List.getElem?_take, List.getElem?_eq_getElem (show 0 < (C.encRec r).length by omega)] at this
    simpa using this
  have x1 : (C.encRec r)[1] = BitVec.ofNat 8 r.typ.toNat := by
    have := congrArg (fun l => l[1]?) e
    simp only [List.getElem?_take, List.getElem?_eq_getElem (show 1 < (C.encRec r).length by omega)] at this
    simpa using this
  simp only [Nat.add_zero] at g0
  rw [x0] at g0
  rw [x1] at g1
  refine .inr ⟨.inl g0, .inr ?_⟩
  unfold TypOk at ht
  have hc' : r.typ.toNat ≠ 4 := fun e => hc (BitVec.eq_of_toNat_eq (by simp [crcType, e]))
  rw [g1]
  refine ⟨by simp; omega, by simp; omega, fun e4 => hc' ?_⟩
  have := congrArg BitVec.toNat e4
  simp at this; omega

/-- **`Typ89` before an accepted frame.** -/
theorem Typ89.cons {C : WalCodec} {bs : List w8} {p : Nat} {c : w32} {r : WalRec} {len : Nat}
    {c' : w32} (hd : decStep C true bs p c = .accept r len c') (h0 : Typ89At bs p)
    (h : Typ89 C bs (p + len) c') : Typ89 C bs p c := by
  intro q hq
  rw [acceptsFrom_accept hd, walDecodeFrom_unfold C true bs p, hd] at hq
  simp only [List.mem_cons] at hq
  rcases hq with (rfl | hq) | hq
  · exact h0
  · exact h q (.inl hq)
  · exact h q (.inr hq)

/-- **`Typ89` where the reader stops at once.** -/
theorem Typ89.of_stop {C : WalCodec} {bs : List w8} {p : Nat} {c : w32} {s : WalStop}
    (hd : decStep C true bs p c = .stop s) (h0 : Typ89At bs p) : Typ89 C bs p c := by
  intro q hq
  rw [acceptsFrom_unfold, hd, walDecodeFrom_unfold, hd] at hq
  rcases hq with hq | hq
  · simp at hq
  · subst hq; exact h0

/-- **`RestEnc` before an accepted frame.** -/
theorem RestEnc.cons {C : WalCodec} {Mr : WalMarshal} {bs : List w8} {p : Nat} {c : w32} {r : WalRec}
    {len : Nat} {c' : w32} (hd : decStep C true bs p c = .accept r len c')
    (h0 : r.typ = 0#64 ∨ RecEnc Mr r) (h : RestEnc C Mr bs (p + len) c') : RestEnc C Mr bs p c := by
  intro y hy
  have hold : (walDecodeFrom C true bs p c).recs = r :: (walDecodeFrom C true bs (p + len) c').recs := by
    rw [walDecodeFrom_unfold C true bs p, hd]
  rw [hold] at hy
  rcases List.mem_cons.1 hy with rfl | hy
  · exact h0
  · exact h y hy

/-- **`RestEnc` and `Typ89` from a pending run's start** (W1T-41): its entry frames, then the run's end. -/
theorem pend_restEnc_typ89 {C : WalCodec} (hC : C.Ok) (hh : EncHead C) {Mr : WalMarshal}
    {bs : List w8} :
    ∀ (es : List EntryM) (off : Nat) (c : w32),
    RecsFit C (chainRecs C c (pendDs Mr es)) →
    recFrames C (chainRecs C c (pendDs Mr es)) <+: bs.drop off →
    RestEnc C Mr bs (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
      (crcAfter C c (pendDs Mr es)) →
    Typ89 C bs (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
      (crcAfter C c (pendDs Mr es)) →
    RestEnc C Mr bs off c ∧ Typ89 C bs off c
  | [], off, c, _, _, hre, hty => by
    have e1 : off + (recFrames C (chainRecs C c (pendDs Mr ([] : List EntryM)))).length = off := by
      simp [pendDs, chainRecs, recFrames_nil]
    have e2 : crcAfter C c (pendDs Mr ([] : List EntryM)) = c := by simp [pendDs, crcAfter]
    rw [e1, e2] at hre hty
    exact ⟨hre, hty⟩
  | e :: es, off, c, hfit, hpre, hre, hty => by
    have hrec := recEnc_chainRecs C Mr c _ (dsEnc_pendDs Mr (e :: es))
    generalize hr : (⟨entryType, C.crc32c c (Mr.encEntry e), Mr.encEntry e⟩ : WalRec) = r
    have hX : chainRecs C c (pendDs Mr (e :: es)) =
        r :: chainRecs C (C.crc32c c (Mr.encEntry e)) (pendDs Mr es) := by
      rw [← hr]; rfl
    have hA : crcAfter C c (pendDs Mr (e :: es)) =
        crcAfter C (C.crc32c c (Mr.encEntry e)) (pendDs Mr es) := rfl
    rw [hX] at hfit hpre hre hty hrec
    rw [hA] at hre hty
    have hrt : r.typ ≠ crcType := by rw [← hr]; show entryType ≠ crcType; unfold entryType crcType; decide
    have htO : TypOk r := by
      rw [← hr]; exact ⟨(by decide : 1 ≤ entryType.toNat), (by decide : entryType.toNat ≤ 6)⟩
    have hcrc : CrcOk C c r := by unfold CrcOk; rw [if_pos hrt, ← hr]
    have hnext : crcNext C c r = C.crc32c c (Mr.encEntry e) := by
      unfold crcNext; rw [if_pos hrt, ← hr]
    obtain ⟨t, ht⟩ := hpre
    rw [recFrames_cons, List.append_assoc] at ht
    replace ht := ht.symm
    have hfr0 := hfit r (List.mem_cons_self ..)
    have hold := decStep_frame hC true hfr0 ht hcrc
    rw [hnext] at hold
    have hfit' : RecsFit C (chainRecs C (C.crc32c c (Mr.encEntry e)) (pendDs Mr es)) :=
      fun q hq => hfit q (List.mem_cons_of_mem _ hq)
    have hpre' : recFrames C (chainRecs C (C.crc32c c (Mr.encEntry e)) (pendDs Mr es)) <+:
        bs.drop (off + (frame (C.encRec r)).length) := by
      refine ⟨t, ?_⟩
      rw [← List.drop_drop, ht, List.drop_left]
    rw [recFrames_cons, List.length_append, ← Nat.add_assoc] at hre hty
    obtain ⟨h1, h2⟩ := pend_restEnc_typ89 hC hh es _ _ hfit' hpre' hre hty
    exact ⟨RestEnc.cons hold (.inr (hrec r (List.mem_cons_self ..))) h1,
      Typ89.cons hold (typ89At_frame hh htO hrt ht) h2⟩

/-- **A pending run carries over under W1's narrower clause** (`pendStopW_transfer` over `W1Bytes`,
W1T-41; the conclusion is `PendStopW` with `Typ89` as its sixth conjunct, step 3's form). At an entry
frame of `old`'s run the image accepts the same frame (and goes on), stops, or (its byte 9 zeroed)
accepts the torn head as `Type` 0 and stops there (`decStep_tornHead`). -/
theorem pendStopW_transferB {C : WalCodec} (hC : C.Ok) (hts : DecTypSet C) (hh : EncHead C)
    {Mr : WalMarshal} {old img : List w8} (hl : img.length ≤ old.length) :
    ∀ (es : List EntryM) (off : Nat) (c : w32),
    RecsFit C (chainRecs C c (pendDs Mr es)) →
    recFrames C (chainRecs C c (pendDs Mr es)) <+: old.drop off →
    StopAt C true old (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
      (crcAfter C c (pendDs Mr es)) →
    RestEnc C Mr old (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
      (crcAfter C c (pendDs Mr es)) →
    HeadAt C old (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
      (crcAfter C c (pendDs Mr es)) →
    Typ89 C old (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
      (crcAfter C c (pendDs Mr es)) →
    (∀ p cc r len c', p ∈ acceptsFrom C true img off c → decStep C true img p cc = .accept r len c' →
      ∀ b, p ≤ b → b < p + frameCore img p → b ≠ p + 8 → b ≠ p + 9 → img.getD b 0 = old.getD b 0) →
    (∀ b, off ≤ b → img.getD b 0 = old.getD b 0 ∨ img.getD b 0 = 0) →
    ∃ es : List EntryM, RecsFit C (chainRecs C c (pendDs Mr es)) ∧
      recFrames C (chainRecs C c (pendDs Mr es)) <+: img.drop off ∧
      StopAt C true img (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
        (crcAfter C c (pendDs Mr es)) ∧
      RestEnc C Mr img (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
        (crcAfter C c (pendDs Mr es)) ∧
      HeadAt C img (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
        (crcAfter C c (pendDs Mr es)) ∧
      Typ89 C img (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
        (crcAfter C c (pendDs Mr es))
  | [], off, c, _, _, hst, hre, hhd, hty, hag, hvals => by
    have e1 : off + (recFrames C (chainRecs C c (pendDs Mr ([] : List EntryM)))).length = off := by
      simp [pendDs, chainRecs, recFrames_nil]
    have e2 : crcAfter C c (pendDs Mr ([] : List EntryM)) = c := by simp [pendDs, crcAfter]
    rw [e1, e2] at hst hre hhd hty
    refine ⟨[], fun _ h => by simp [pendDs, chainRecs] at h, by simp [pendDs, chainRecs, recFrames_nil],
      ?_, ?_, ?_, ?_⟩ <;> rw [e1, e2]
    · intro r len c' h
      have hm : off ∈ acceptsFrom C true img off c := by
        rw [acceptsFrom_accept h]; exact List.mem_cons_self ..
      obtain ⟨r', h', hrr⟩ := decStep_congrB hC hts h hl (hag off c r len c' hm h)
        (hvals (off + 8) (by omega)) (hvals (off + 9) (by omega)) hty.head
      rcases hrr with rfl | h0
      · exact hst _ _ _ h'
      · exact h0
    · exact restEnc_transferB hC hts hl off c hag hvals hty hre
    · exact headAt_transferB hC hts hl (fun r len c' h => hag off c r len c'
        (by rw [acceptsFrom_accept h]; exact List.mem_cons_self ..) h) hvals hty.head hhd
    · exact typ89_transferB hC hts hl off c hag hvals hty
  | e :: es, off, c, hfit, hpre, hst, hre, hhd, hty, hag, hvals => by
    have hRT := pend_restEnc_typ89 hC hh (e :: es) off c hfit hpre hre hty
    generalize hr : (⟨entryType, C.crc32c c (Mr.encEntry e), Mr.encEntry e⟩ : WalRec) = r
    have hX : chainRecs C c (pendDs Mr (e :: es)) =
        r :: chainRecs C (C.crc32c c (Mr.encEntry e)) (pendDs Mr es) := by
      rw [← hr]; rfl
    have hA : crcAfter C c (pendDs Mr (e :: es)) =
        crcAfter C (C.crc32c c (Mr.encEntry e)) (pendDs Mr es) := rfl
    rw [hX] at hfit hpre hst hre hhd hty
    rw [hA] at hst hre hhd hty
    have hrt : r.typ ≠ crcType := by rw [← hr]; show entryType ≠ crcType; unfold entryType crcType; decide
    have htO : TypOk r := by
      rw [← hr]; exact ⟨(by decide : 1 ≤ entryType.toNat), (by decide : entryType.toNat ≤ 6)⟩
    have hcrc : CrcOk C c r := by unfold CrcOk; rw [if_pos hrt, ← hr]
    have hnext : crcNext C c r = C.crc32c c (Mr.encEntry e) := by
      unfold crcNext; rw [if_pos hrt, ← hr]
    obtain ⟨t, ht⟩ := hpre
    rw [recFrames_cons, List.append_assoc] at ht
    replace ht := ht.symm
    have hfr0 := hfit r (List.mem_cons_self ..)
    have hold := decStep_frame hC true hfr0 ht hcrc
    rw [hnext] at hold
    have hT0 : Typ89At old off := typ89At_frame hh htO hrt ht
    have hl2 : 2 ≤ (C.encRec r).length := by
      have := congrArg List.length (hh r htO); simp at this; omega
    have hcO : frameCore old off = 8 + (C.encRec r).length := by
      unfold frameCore
      have htake : (old.drop off).take 8 = u64Le (encodeFrameSize (C.encRec r).length).1 := by
        rw [ht]; simp only [frame, List.append_assoc]
        exact List.take_left' (u64Le_length _)
      rw [htake, u64Le_to_word, decodeFrameSize_encode _ hfr0]
    have hOf : ∀ i (hi : i < (frame (C.encRec r)).length),
        old.getD (off + i) 0 = (frame (C.encRec r))[i] := getD_of_drop_eq ht
    have e1 : off + (recFrames C (chainRecs C c (pendDs Mr ([] : List EntryM)))).length = off := by
      simp [pendDs, chainRecs, recFrames_nil]
    have e2 : crcAfter C c (pendDs Mr ([] : List EntryM)) = c := by simp [pendDs, crcAfter]
    have hnil : StopAt C true img off c → RestEnc C Mr img off c → HeadAt C img off c →
        Typ89 C img off c → ∃ es : List EntryM, RecsFit C (chainRecs C c (pendDs Mr es)) ∧
          recFrames C (chainRecs C c (pendDs Mr es)) <+: img.drop off ∧
          StopAt C true img (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
            (crcAfter C c (pendDs Mr es)) ∧
          RestEnc C Mr img (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
            (crcAfter C c (pendDs Mr es)) ∧
          HeadAt C img (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
            (crcAfter C c (pendDs Mr es)) ∧
          Typ89 C img (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
            (crcAfter C c (pendDs Mr es)) := fun a b c' d =>
      ⟨[], fun _ h => by simp [pendDs, chainRecs] at h, by simp [pendDs, chainRecs, recFrames_nil],
        by rw [e1, e2]; exact a, by rw [e1, e2]; exact b, by rw [e1, e2]; exact c',
        by rw [e1, e2]; exact d⟩
    cases himg : decStep C true img off c with
    | stop sx =>
      have hne : ∀ r' len c', decStep C true img off c ≠ .accept r' len c' := by
        intro r' len c' h; rw [himg] at h; cases h
      exact hnil (StopAt.of_ne hne) (restEnc_of_ne hne) (HeadAt.of_ne hne)
        (Typ89.of_stop himg (Typ89At.mono (fun j _ => hvals (off + j) (by omega)) hT0))
    | accept r1 len1 c1 =>
      have hm : off ∈ acceptsFrom C true img off c := by
        rw [acceptsFrom_accept himg]; exact List.mem_cons_self ..
      have hag0 := hag off c r1 len1 c1 hm himg
      obtain ⟨r', h', -⟩ := decStep_congrB hC hts himg hl hag0 (hvals (off + 8) (by omega))
        (hvals (off + 9) (by omega)) hT0
      rw [hold] at h'
      simp only [DecStep.accept.injEq] at h'
      obtain ⟨rfl, rfl, rfl⟩ := h'
      have hcb := decStep_core_bound himg
      have hrb := decStep_rec_bound himg
      have hc8 : 8 ≤ frameCore img off := by unfold frameCore; omega
      -- the image's core is `old`'s: the same length word
      have hcI : frameCore img off = 8 + (C.encRec r).length := by
        rw [← hcO]
        unfold frameCore
        congr 4
        apply List.ext_getElem
        · simp only [List.length_take, List.length_drop]
          have := decStep_core_bound hold
          omega
        · intro i h1 h2
          simp only [List.length_take, List.length_drop] at h1 h2
          have := hag0 (off + i) (by omega) (by unfold frameCore at hc8 ⊢; omega) (by omega) (by omega)
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
          simp only [Option.getD_some] at this
          simp only [List.getElem_take, List.getElem_drop]
          exact this
      have hb8 : img.getD (off + 8) 0 = old.getD (off + 8) 0 := by
        rcases hvals (off + 8) (by omega) with h | h
        · exact h
        · exact absurd h (decStep_byte8_ne hC himg (by omega))
      -- every byte of the frame but byte 9 is `old`'s frame's
      have hbytes : ∀ i (hi : i < (frame (C.encRec r)).length), i ≠ 9 →
          img.getD (off + i) 0 = (frame (C.encRec r))[i] := by
        intro i hi h9
        rw [← hOf i hi]
        by_cases h8 : i = 8
        · subst h8; exact hb8
        by_cases hc : i < 8 + (C.encRec r).length
        · exact hag0 (off + i) (by omega) (by rw [hcI]; omega) (by omega) (by omega)
        · rcases hvals (off + i) (by omega) with h | h
          · exact h
          · rw [h, hOf i hi, frame_getElem_pad _ _ (by omega) hi]; rfl
      have hlenF : off + (frame (C.encRec r)).length ≤ img.length := hrb.2
      by_cases hE9 : img.getD (off + 9) 0 = old.getD (off + 9) 0
      · -- intact: the image's frame is `old`'s; the run goes on
        have hfr : img.drop off = frame (C.encRec r) ++ (img.drop off).drop (frame (C.encRec r)).length := by
          refine drop_eq_of_getD hlenF (fun i hi => ?_)
          by_cases h9 : i = 9
          · subst h9; rw [hE9]; exact hOf 9 hi
          · exact hbytes i hi h9
        have hfit' : RecsFit C (chainRecs C (C.crc32c c (Mr.encEntry e)) (pendDs Mr es)) :=
          fun q hq => hfit q (List.mem_cons_of_mem _ hq)
        have hpre' : recFrames C (chainRecs C (C.crc32c c (Mr.encEntry e)) (pendDs Mr es)) <+:
            old.drop (off + (frame (C.encRec r)).length) := by
          refine ⟨t, ?_⟩
          rw [← List.drop_drop, ht, List.drop_left]
        rw [recFrames_cons, List.length_append, ← Nat.add_assoc] at hst hre hhd hty
        have hag' : ∀ p cc r' len c', p ∈ acceptsFrom C true img (off + (frame (C.encRec r)).length)
            (C.crc32c c (Mr.encEntry e)) → decStep C true img p cc = .accept r' len c' →
            ∀ b, p ≤ b → b < p + frameCore img p → b ≠ p + 8 → b ≠ p + 9 →
              img.getD b 0 = old.getD b 0 := by
          intro p cc r' len c' hp
          apply hag p cc r' len c'
          rw [acceptsFrom_accept himg]; exact List.mem_cons_of_mem _ hp
        obtain ⟨es', hf', hp', hs', hr', hh', hy'⟩ := pendStopW_transferB hC hts hh hl es _ _ hfit' hpre'
          hst hre hhd hty hag' (fun b hb => hvals b (by omega))
        have hX' : chainRecs C c (pendDs Mr (e :: es')) =
            r :: chainRecs C (C.crc32c c (Mr.encEntry e)) (pendDs Mr es') := by
          rw [← hr]; rfl
        have hA' : crcAfter C c (pendDs Mr (e :: es')) =
            crcAfter C (C.crc32c c (Mr.encEntry e)) (pendDs Mr es') := rfl
        refine ⟨e :: es', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hX']
          intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · exact hfr0
          · exact hf' q hq
        · rw [hX', recFrames_cons]
          obtain ⟨u, hu⟩ := hp'
          refine ⟨u, ?_⟩
          rw [List.append_assoc, hu]
          have h' := hfr
          rw [List.drop_drop] at h'
          exact h'.symm
        · rw [hX', hA', recFrames_cons, List.length_append, ← Nat.add_assoc]; exact hs'
        · rw [hX', hA', recFrames_cons, List.length_append, ← Nat.add_assoc]; exact hr'
        · rw [hX', hA', recFrames_cons, List.length_append, ← Nat.add_assoc]; exact hh'
        · rw [hX', hA', recFrames_cons, List.length_append, ← Nat.add_assoc]; exact hy'
      · -- torn: byte 9 is 0, the image accepts the torn head as `Type` 0 and stops there
        have hi9 : img.getD (off + 9) 0 = 0#8 := by
          rcases hvals (off + 9) (by omega) with h | h
          · exact absurd h hE9
          · exact h
        have hfrT : img.drop off = frame ((C.encRec r).set 1 0#8) ++
            (img.drop off).drop (frame ((C.encRec r).set 1 0#8)).length := by
          rw [frame_set1 _ _ (by omega)]
          refine drop_eq_of_getD (by rw [List.length_set]; exact hlenF) (fun i hi => ?_)
          rw [List.length_set] at hi
          rw [List.getElem_set]
          split
          · rename_i h9; subst h9; exact hi9
          · rename_i h9; exact hbytes i hi (Ne.symm h9)
        have hT := decStep_tornHead hC htO hrt hfr0 hcrc hfrT
        rw [himg] at hT
        simp only [DecStep.accept.injEq] at hT
        obtain ⟨rfl, -, -⟩ := hT
        refine hnil (fun r2 len2 c2 h2 => ?_) (restEnc_transferB hC hts hl off c hag hvals hRT.2 hRT.1)
          (fun _ _ _ _ => ⟨r, htO, fun h => hrt h.1, hfr0, _, hfrT.symm⟩)
          (typ89_transferB hC hts hl off c hag hvals hRT.2)
        rw [himg] at h2
        simp only [DecStep.accept.injEq] at h2
        obtain ⟨rfl, -, -⟩ := h2
        rfl

/-- **An exact tail with `wr = z0` has `RepOld`**: past `wr` its bytes are unsynced, `old`'s byte
stamped 0 first, then writes' candidates stamped `> 0` (`ByteOk`); the segment is `old` long. -/
theorem TailLast.repOld {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {g : SegG}
    (h : TailLast C Mr d lay g) (hx : SegExact g) (hwz : lay.wr = lay.z0) :
    ∀ b, lay.wr ≤ b → b < (segBytesX g).length →
      b < lay.old.length ∧ valAt ((segBytesX g).getD b (0, [])).2 0 = lay.old.getD b 0 := by
  obtain ⟨hso, -, hlen, -, hB, -⟩ := h
  have hX : segBytesX g = g.bs := segBytesX_of_hi (Nat.le_of_eq hx.2)
  intro b hb1 hb2
  rw [hX] at hb2 ⊢
  refine ⟨by omega, ?_⟩
  have hok := hB b (g.bs[b]) (List.getElem?_eq_getElem hb2)
  rw [show decide (b < lay.so) = false from decide_eq_false (by omega)] at hok
  obtain ⟨ex, he, hex, -, -⟩ := hok
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb2, Option.getD_some, he]
  exact valAt_head_zero (fun q hq => (hex q hq).2)

theorem WalAbsD.repOld {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (habs : WalAbsD C Mr d lay ents) (hex : TailExact lay) (hwz : lay.wr = lay.z0) : RepOld lay :=
  ⟨hwz, fun g hg => (habs.lastEx hex g hg).repOld (hex g hg) hwz⟩

/-- A resize's zero, stamped `> 0`, leaves the value as of the last sync. -/
theorem valAt0_rzCands {rz : List Nat} {cs cs' : Cands} (h : RzCands rz cs cs') :
    valAt cs' 0 = valAt cs 0 := by
  rcases h with rfl | ⟨n, hn, -, rfl⟩
  · rfl
  · unfold valAt
    rw [List.filter_append, List.filter_cons_of_neg (by simp; omega), List.filter_nil,
      List.append_nil]

/-- **`RepOld` across a resize's first step** (`segBytesX` as long, each byte's candidates the old ones
or with a resize's zero appended, `segBytesX_rzSeg`'s form). -/
theorem repOld_rzCands {lay : WalLay} {pre : List SegG} {g0 g : SegG} {wr' : Nat}
    (hs : lay.segs = pre ++ [g0]) (hwr : wr' = lay.wr) (hR : RepOld lay)
    (hlen : (segBytesX g).length = (segBytesX g0).length)
    (hc : ∀ b, b < (segBytesX g0).length →
      RzCands g.om.rz ((segBytesX g0).getD b (0, [])).2 ((segBytesX g).getD b (0, [])).2) :
    RepOld (tailLay lay pre g wr') := by
  subst hwr
  refine ⟨hR.1, fun g' hg' b hb1 hb2 => ?_⟩
  simp only [tailLay, List.getLast?_concat, Option.some.injEq] at hg'
  subst hg'
  have hg0 : lay.segs.getLast? = some g0 := by rw [hs]; simp
  obtain ⟨h1, h2⟩ := hR.2 g0 hg0 b hb1 (by rw [← hlen]; exact hb2)
  exact ⟨h1, by rw [valAt0_rzCands (hc b (by rw [← hlen]; exact hb2)), h2]; rfl⟩

/-- **`RepOld` across a step that keeps each byte's candidates** (a truncate's landing,
`segBytesX_rzLand`). -/
theorem repOld_sameCands {lay : WalLay} {pre : List SegG} {g0 g : SegG} {wr' : Nat}
    (hs : lay.segs = pre ++ [g0]) (hwr : wr' = lay.wr) (hR : RepOld lay)
    (hc : (segBytesX g).map (·.2) = (segBytesX g0).map (·.2)) :
    RepOld (tailLay lay pre g wr') := by
  have hlen : (segBytesX g).length = (segBytesX g0).length := by
    have := congrArg List.length hc; simpa using this
  refine repOld_rzCands hs hwr hR hlen (fun b hb => Or.inl ?_)
  have e1 := congrArg (fun l => l.getD b []) hc
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at e1 ⊢
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hb] at e1 ⊢
  simpa using e1

end rep

section crash
variable [GooseExts]

/-- **Every candidate of a tail with `wr = z0` below `wr` has the stream's value** (`WalAbsD.pendVals`'s
first half: `ByteOk` below `wr = z0`). -/
theorem WalAbsD.repValsLo {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    {g : SegG} (habs : WalAbsD C Mr d lay ents) (hg : lay.segs.getLast? = some g)
    (hwz : lay.wr = lay.z0) :
    ∀ b (q : w8 × Nat), b < lay.wr → q ∈ ((segBytesX g).getD b (0, [])).2 →
      q.1 = (segStream C Mr d lay.cuts lay.cuts.length).getD b 0 := by
  obtain ⟨hso, hwS, hbo, hwo, -, hz0, htake, -, -⟩ := habs.lastWin g hg
  intro b q hbw hq
  generalize hSd : segStream C Mr d lay.cuts lay.cuts.length = S at hwS htake ⊢
  have hbl : b < g.bs.length := by omega
  rw [segBytesX_getD_lt hbl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbl,
    Option.getD_some] at hq
  have hx : ByteOk (S.getD b 0) (lay.old.getD b 0) (decide (b < S.length)) (decide (b < lay.wr))
      (decide (b < lay.so)) (g.bs[b]) := by
    rcases habs.low g hg b (g.bs[b]) (List.getElem?_eq_getElem hbl) hbw with ⟨-, h⟩ | ⟨-, h, -⟩
    · rw [← hSd]; exact h
    · omega
  have hold : lay.old.getD b 0 = S.getD b 0 := by
    have h1 := congrArg (fun l => l.getD b 0) htake
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (show b < lay.z0 by omega)]
      at h1
    simp only [List.getD_eq_getElem?_getD]
    exact h1.symm
  unfold ByteOk at hx
  split at hx
  · rw [hx] at hq
    simp only [List.mem_singleton] at hq
    rw [hq]
  · obtain ⟨ex, h1, h2, -, -⟩ := hx
    rw [h1] at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hold
    · exact (h2 q hq).1

/-- **The crash of a tail whose frame at `wr` is the durable image's** (see the file header): the tree
part from a `CrashTo` of the layout over another image `fo0` of the tail (`crashTo_tailP`'s), the history
whole; the tail's image at least the stream long and no longer than `segBytesX`, the stream below `wr`;
the reader's stop at `wr` from W1 (`hw`) and `RepOld`. -/
theorem crashTo_tailR {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {d : WalDur} {lay : WalLay}
    {ents : Ents} {m' : Tree} {fo fo0 : Ino → Option Fs.OsFile} {g : SegG}
    (habs : WalAbsD C Mr d lay ents) (hnd : (lay.segs.map (·.ino)).Nodup)
    (hg : lay.segs.getLast? = some g) (hR : RepOld lay)
    (hS : (segStream C Mr d lay.cuts lay.cuts.length).length = lay.wr)
    (m0 : Nat) (hm0 : segStart lay.cuts lay.cuts.length ≤ m0)
    (h0 : CrashTo C Mr { d with m := m0 } lay m' fo0) (hfo : ∀ i, i ≠ g.ino → fo0 i = fo i)
    (himg : ∀ f, fo g.ino = some f →
      lay.wr ≤ f.size ∧ f.size ≤ (segBytesX g).length ∧
      (∀ b, b < lay.wr → f.cache b = (segStream C Mr d lay.cuts lay.cuts.length).getD b 0) ∧
      ∀ b, lay.wr ≤ b → b < f.size → f.cache b = lay.old.getD b 0 ∨ f.cache b = 0)
    (hn : g.ino ∈ walInos (entsOf m' lay.j) → (fo g.ino).isSome)
    (hw : W1G C (walInos (entsOf m' lay.j)) (fun i => imgOf (fo i)) (segBytesOf lay)) :
    CrashTo C Mr d lay m' fo := by
  rcases h0 with hl | ⟨q, I0, hent, hq, hinos, hI0, hLI0, hpur, hmid, -⟩
  · exact Or.inl hl
  have hsorted := habs.cuts.2.1
  have hmH : d.m ≤ d.H.length := habs.synced.1
  have hgm : g ∈ lay.segs := List.mem_of_getLast? hg
  have hgq : (lay.segs.drop q).getLast? = some g := by
    rw [List.getLast?_drop, if_neg (by omega), hg]
  have hgin : g.ino ∈ walInos (entsOf m' lay.j) := by
    rw [hinos]; exact List.mem_map_of_mem (List.mem_of_getLast? hgq)
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (hn hgin)
  obtain ⟨hlen, hszX, hval, hvhi⟩ := himg f hf
  have hI0H : I0.length ≤ d.H.length := walImg_length_le (walImgS_walImg hI0)
  have hiI0 : initSegs { d with H := I0 } lay.cuts = initSegs d lay.cuts :=
    initSegs_of_take hsorted (walImgS_take hI0 hm0)
  have hpur' := Nat.le_min.1 hpur
  refine Or.inr ⟨q, d.H, hent, hq, hinos, walImgS_refl hmH,
    by omega, Nat.le_min.2 ⟨hpur'.1, Nat.le_trans hpur'.2 hI0H⟩, ?_, ?_⟩
  · intro k g' hk hkc
    have hne : g'.ino ≠ g.ino := by
      intro he
      have hcl := habs.cuts.2.2
      have h1 : (lay.segs.map (·.ino))[q + k]? = some g.ino := by
        rw [List.getElem?_map, ← List.getElem?_drop, hk]; simp [he]
      have h2 : (lay.segs.map (·.ino))[lay.segs.length - 1]? = some g.ino := by
        rw [List.getElem?_map, ← List.getLast?_eq_getElem?, hg]; simp
      have hi1 : q + k < (lay.segs.map (·.ino)).length := by
        simp only [List.length_map]; omega
      have hi2 : lay.segs.length - 1 < (lay.segs.map (·.ino)).length := by
        simp only [List.length_map]; omega
      have := hnd.eq_of_getElem?_eq hi1 (h1.trans h2.symm)
      omega
    rw [← hfo g'.ino hne, hmid k g' hk hkc]
    change segStream C Mr { d with H := I0 } lay.cuts (lay.first + q + k) =
      segStream C Mr d lay.cuts (lay.first + q + k)
    unfold segStream
    rw [segRecs_init_congr C Mr (d := d) (d' := { d with H := I0 }) rfl hiI0 hkc]
  · intro g'' hg''
    rw [hg] at hg''
    cases hg''
    change segStream C Mr d lay.cuts lay.cuts.length <+: imgOf (fo g.ino) ∧ PendStopW C Mr
      (imgOf (fo g.ino)) (segStream C Mr d lay.cuts lay.cuts.length).length
        (WalEnc.chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))
    have himgf : imgOf (fo g.ino) = f.contents := by simp only [imgOf, hf, Option.map_some, Option.getD_some]
    rw [himgf]
    have hpreS : segStream C Mr d lay.cuts lay.cuts.length <+: f.contents :=
      prefix_of_getD (by rw [contents_length]; omega) (fun b hb => by
        rw [contents_getD f b (by omega)]; exact hval b (by omega))
    refine ⟨hpreS, ?_⟩
    -- the fresh reader's path reaches `wr`
    generalize hR' : lastSegRecs C Mr d lay.cuts = R
    have hSR : segStream C Mr d lay.cuts lay.cuts.length = recFrames C R := by rw [← hR']; rfl
    have hfit : RecsFit C R := fun r hr => habs.fit r (by
      rw [allRecs_split, hR']; exact List.mem_append_right _ hr)
    have hch : ChainOk C (lastC0 C Mr d lay.cuts) R := hR' ▸ chainOk_lastRecs hC Mr d lay.cuts
    rw [chainEnd_allRecs_split, hR', hSR]
    rw [hSR] at hpreS
    obtain ⟨t, ht⟩ := hpreS
    have hsub : ∀ p ∈ acceptsFrom C true f.contents (recFrames C R).length
        (WalEnc.chainEnd C (lastC0 C Mr d lay.cuts) R), p ∈ acceptsFrom C true f.contents 0 0#32 := by
      intro p hp
      have hp1 : p ∈ acceptsFrom C true f.contents 0 (lastC0 C Mr d lay.cuts) :=
        acceptsFrom_frames_sub hC R 0 _ hfit hch ⟨t, by rw [List.drop_zero, ht]⟩ _
          (by rw [Nat.zero_add]; exact hp)
      by_cases hc0 : lay.cuts = []
      · rw [hc0, lastC0_nil] at hp1; exact hp1
      · obtain ⟨r0, rs, hR0, ht0⟩ := lastRecs_head_crc C Mr d hc0
        rw [hR'] at hR0
        subst hR0
        have hdr := decStep_frame hC true (bs := f.contents) (off := 0)
          (rest := recFrames C rs ++ t) (hfit r0 (List.mem_cons_self ..))
          (by rw [List.drop_zero, ← ht, recFrames_cons, List.append_assoc]) hch.1
        rw [acceptsFrom_crc0 ht0 hdr]
        exact hp1
    -- W1 at the last file
    have hjs : (walInos (entsOf m' lay.j)).drop ((walInos (entsOf m' lay.j)).length - 1) =
        [g.ino] := by
      rw [hinos]
      have hne : lay.segs.drop q ≠ [] := by simp; omega
      rw [List.length_map, ← List.map_drop, drop_length_sub_one' hne]
      simp only [List.map_cons, List.map_nil]
      rw [(List.getLast_eq_iff_getLast?_eq_some _).2 hgq]
    have hfo' : f.size ≤ lay.old.length := by
      by_cases hlt : lay.wr < (segBytesX g).length
      · have := (hR.2 g hg ((segBytesX g).length - 1) (by omega) (by omega)).1; omega
      · obtain ⟨-, -, hzo, -⟩ := habs.lastWin g hg; have := hR.1; omega
    have hRl : (recFrames C R).length = lay.wr := by rw [← hSR, hS]
    -- every frame the reader accepts from `wr` on is, on its core, the durable image's (`old`'s)
    have hag : ∀ p cc r len c', p ∈ acceptsFrom C true f.contents (recFrames C R).length
        (WalEnc.chainEnd C (lastC0 C Mr d lay.cuts) R) →
        decStep C true f.contents p cc = .accept r len c' →
        ∀ b, p ≤ b → b < p + frameCore f.contents p → f.contents.getD b 0 = lay.old.getD b 0 := by
      intro p cc r len c' hp hd
      have hpw : lay.wr ≤ p := by rw [← hRl]; exact acceptsFrom_ge _ _ _ _ _ p hp
      have hp' : (0, p) ∈ acceptsFiles C (((walInos (entsOf m' lay.j)).drop
          ((walInos (entsOf m' lay.j)).length - 1)).map (fun i => imgOf (fo i))) 0#32 := by
        rw [hjs]
        simp only [List.map_cons, List.map_nil, acceptsFiles, himgf, List.mem_map]
        exact ⟨_, hsub p hp, rfl⟩
      have hcore := decStep_core_bound hd
      have hcore8 : 8 ≤ frameCore f.contents p := by unfold frameCore; omega
      rw [contents_length] at hcore
      have h1 := hw _ _ hp' g.ino (segBytesX g) (by rw [hjs]; rfl) (segBytesOf_mem hnd hgm) (by
        show p + frameCore (imgOf (fo g.ino)) p ≤ _
        rw [himgf]; omega)
      simp only [himgf] at h1
      unfold AsOfOneG at h1
      rcases h1 with h1 | ⟨n, hn0, h1⟩
      · -- as of the last sync: the durable image's bytes
        intro b hb1 hb2
        have e := h1 b hb1 hb2
        simp only at e
        rw [e]; exact (hR.2 g hg b (by omega) (by omega)).2
      · -- as of a change: each byte from `wr` on positive-stamped is a resize's zero, so the length
        -- word is zero, which the reader does not accept
        exfalso
        obtain ⟨-, -, -, -, -, -, -, -, -, hWC⟩ := habs.lastWin g hg
        refine decStep_zeroWord C true (fun j hj => ?_) r len c' hd
        obtain ⟨q', hq', hv, hq0⟩ := h1 (p + j) (by omega) (by omega)
        have hpm := (latestAt_mem hq').1
        simp only at hv
        rw [hv]
        rcases hWC (p + j) (by omega) (by omega) q' hpm with h | ⟨h, -⟩ | ⟨h, -⟩
        · rw [h] at hq0; exact absurd hq0 (Nat.lt_irrefl 0)
        · exact h
        · omega
    have hP := habs.tailStop (by rw [← hR.1, hS])
    rw [← hR.1, ← hS, hSR, chainEnd_allRecs_split, hR'] at hP
    obtain ⟨es, hfE, hpE, hsE, hrE, hhE⟩ := hP
    refine pendStopW_transfer hC (by rw [contents_length]; omega) es _ _ hfE hpE hsE hrE hhE ?_ ?_
    · exact hag
    · intro b hb
      by_cases hbf : b < f.size
      · rw [contents_getD f b hbf]; exact hvhi b (by omega) hbf
      · right; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [contents_length]; omega)]; rfl

/-- **A step on a tail whose frame at `wr` is the durable image's keeps the crash condition**
(`crashOkA_tailPend` with `RepOld` of the new layout in place of `TailPend`, see the file header): the
old condition at the tail's image as of its last sync, then `crashTo_tailR` on `lay` (W1). -/
theorem crashOkA_tailRep {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {d : WalDur}
    {lay0 lay : WalLay} {ents0 ents : Ents} {alt : Option WalLay} {cl : List Claim} {n : Nat}
    {pre : List SegG} {g0 g : SegG}
    (habs0 : WalAbsD C Mr d lay0 ents0) (habs : WalAbsD C Mr d lay ents)
    (hR : RepOld lay) (hS : (segStream C Mr d lay.cuts lay.cuts.length).length = lay.wr)
    (hnd : (lay.segs.map (·.ino)).Nodup)
    (hs0 : lay0.segs = pre ++ [g0]) (hs : lay.segs = pre ++ [g]) (hino : g.ino = g0.ino)
    (hjr : lay.jr = lay0.jr) (hnm : lay.nm = lay0.nm) (hj : lay.j = lay0.j)
    (hcuts : lay.cuts = lay0.cuts) (hfirst : lay.first = lay0.first)
    (hzf0 : ∀ z, g0.om.zf = some z → g0.bs.length ≤ z)
    (hzf : ∀ z, g.om.zf = some z → g.bs.length ≤ z)
    (halt : ∀ la, alt = some la → ∀ g' ∈ la.segs, g'.ino ≠ g.ino)
    (hok : CrashOkA C Mr d lay0 alt cl n) : CrashOkA C Mr d lay alt cl n := by
  intro m' fo hr hf hnmd hw
  have hgm : g ∈ lay.segs := by rw [hs]; simp
  have hg : lay.segs.getLast? = some g := by rw [hs]; simp
  have hg0 : lay0.segs.getLast? = some g0 := by rw [hs0]; simp
  have hinos : lay.segs.map (·.ino) = lay0.segs.map (·.ino) := by
    rw [hs, hs0]; simp [hino]
  have hpre : ∀ g' ∈ pre, g'.ino ≠ g.ino := by
    intro g' hg' he
    have hnd' := hnd
    rw [hs, List.map_append, List.nodup_append] at hnd'
    exact hnd'.2.2 _ (List.mem_map_of_mem hg') _ (by simp) he
  have hpreX : ∀ g' ∈ pre, SegExact g' := by
    intro g' hg'
    obtain ⟨-, -, -, -, h5⟩ := habs0.metas g' (by rw [hs0]; simp [hg'])
    rcases h5 with h5 | h5
    · rw [hg0] at h5; cases h5; exact absurd hino.symm (hpre _ hg')
    · exact h5
  let fo0 : Ino → Option Fs.OsFile := fun i =>
    if i = g.ino then (fo i).map (fun _ => syncImg g0.bs g0.bs.length) else fo i
  have hfo : ∀ i, i ≠ g.ino → fo0 i = fo i := fun i hi => by simp [fo0, hi]
  have hfo0g : fo0 g.ino = (fo g.ino).map (fun _ => syncImg g0.bs g0.bs.length) := by simp [fo0]
  have hfc0 : FileCrashedR g0.om [(0, DFrac.own (1 : Qp).half, g0.bs)] (fo0 g0.ino) := by
    rw [← hino, hfo0g]
    refine fileCrashedR_syncImg habs0 hg0 hzf0 (fun f hf' => ?_)
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hf'
    rfl
  have hf0 : ∀ g' ∈ lay0.segs, FileCrashedR g'.om [(0, DFrac.own (1 : Qp).half, g'.bs)]
      (fo0 g'.ino) := by
    intro g' hg'
    rw [hs0, List.mem_append, List.mem_singleton] at hg'
    rcases hg' with hg' | rfl
    · rw [hfo _ (hpre g' hg')]; exact hf g' (by rw [hs]; simp [hg'])
    · exact hfc0
  have hn0 : ∀ g' ∈ lay0.segs, g'.ino ∈ walInos (entsOf m' lay0.j) → (fo0 g'.ino).isSome := by
    intro g' hg' hnd'
    rw [hs0, List.mem_append, List.mem_singleton] at hg'
    rcases hg' with hg' | rfl
    · rw [hfo _ (hpre g' hg')]; exact hnmd g' (by rw [hs]; simp [hg']) (by rw [hj]; exact hnd')
    · rw [← hino, hfo0g, Option.isSome_map]; exact hnmd g hgm (by rw [hino, hj]; exact hnd')
  have hw0 : W1G C (walInos (entsOf m' lay0.j)) (fun i => imgOf (fo0 i)) (segBytesOf lay0) := by
    apply w1G_sync
    intro i bs hbs b hb
    obtain ⟨g', hg', rfl, rfl⟩ := segBytesOf_some hbs
    have hg'' := hg'
    rw [hs0, List.mem_append, List.mem_singleton] at hg''
    rcases hg'' with hgp | rfl
    · have hX := hpreX g' hgp
      rw [segBytesX_of_hi (Nat.le_of_eq hX.2)]
      rw [hfo _ (hpre g' hgp)] at hb ⊢
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hgp
      have hk' : lay0.segs[k]? = some g' := by
        rw [hs0, List.getElem?_append_left ((List.getElem?_eq_some_iff.1 hk).1)]; exact hk
      have hkl : k + 1 < lay0.segs.length := by
        have := (List.getElem?_eq_some_iff.1 hk).1; rw [hs0]; simp; omega
      have hint := habs0.intact k g' hkl hk'
      have hdur : ∀ y ∈ g'.bs, y = durB y.1 := by
        rw [hint]; intro y hy; obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy; rfl
      cases hfg : fo g'.ino with
      | none => simp [imgOf, hfg] at hb
      | some f' =>
        have hfc := hf g' (by rw [hs]; simp [hgp])
        rw [hfg] at hfc
        have hc := img_durable hfc hdur hX.1 hX.2
        simp only [imgOf, hfg, Option.map_some, Option.getD_some, hc] at hb ⊢
        simp only [List.length_map] at hb
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hb,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]
        simp only [Option.map_some, Option.getD_some]
        rw [hdur _ (List.getElem_mem hb)]
        exact (valAt_durB _).symm
    · rw [← hino, hfo0g] at hb ⊢
      cases hfg : fo g.ino with
      | none => simp [imgOf, hfg] at hb
      | some f' =>
        simp only [imgOf, hfg, Option.map_some, Option.getD_some, syncImg_length] at hb ⊢
        rw [syncImg_getD _ _ _ hb, segBytesX_getD_lt hb]
  rcases hok m' fo0 hr hf0 hn0 hw0 with h | ⟨la, hla, h⟩
  · left
    have h' := crashTo_congr_lay hjr hnm hj hcuts hfirst hinos h
    have hsz := (habs.metas g hgm).1
    obtain ⟨hso, -, -, hwo, -, hz0, -⟩ := habs.lastWin g hg
    have hzf' : ∀ z, g.om.zf = some z → max lay.so lay.z0 ≤ z := fun z hz => by
      have := hzf z hz; omega
    have hV := habs.repValsLo hg hR.1
    refine crashTo_tailR hC habs hnd hg hR hS d.m habs.lastSynced h' hfo (fun f hf1 => ?_) (hnmd g hgm) hw
    obtain ⟨h1, h2, h3⟩ := crashImg_tail (by rw [← hf1]; exact hf g hgm) hsz (habs.winLo_any g hg)
      hzf' (habs.hiX hg)
    have hmx : max lay.so lay.z0 = lay.wr := by have := hR.1; omega
    obtain ⟨-, -, -, -, -, -, -, -, hWC⟩ := habs.lastWin g hg
    refine ⟨by omega, h2, fun b hb => ?_, fun b hb hbf => ?_⟩
    · rcases h3 b (by omega) with ⟨s, hs'⟩ | ⟨hb1, -⟩
      · exact hV b _ hb hs'
      · omega
    · rcases h3 b hbf with ⟨s, hs'⟩ | ⟨-, hb2⟩
      · have hbX : b < (segBytesX g).length := by
          refine Nat.lt_of_not_le fun hc => ?_
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hc] at hs'
          simp at hs'
        rcases hWC.2 b hb hbX _ hs' with h | ⟨h, -⟩ | ⟨h, -⟩
        · left; exact (Prod.mk.inj h).1
        · right; exact h
        · omega
      · right; exact hb2
  · right
    exact ⟨la, hla, crashTo_congr_fo (fun g' hg' => hfo _ (halt la hla g' hg')) h⟩

end crash

/-! ## The truncate's first step at `wr` from a tail whose frame there is the durable image's -/

section pure
variable [GooseExts]

/-- `RepOld` reads the layout's segments only through its last one. -/
theorem repOld_unpurge {lay : WalLay} (pg : List SegG) (hne : lay.segs ≠ []) :
    RepOld (unpurge pg lay) ↔ RepOld lay := by
  unfold RepOld
  rw [unpurge_getLast? pg hne]
  rfl

/-- **The truncate's start at `wr` from a `RepOld` tail is a crash step** (`crashOkA_tailRep`; `RepOld`
of the announced tail by `repOld_rzCands` over `segBytesX_rzSeg`). -/
theorem tailCrashStep_rzStartR {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {d : WalDur}
    {lay : WalLay} {ents : Ents} {cl : List Claim} {k : Nat} {pre : List SegG} {g0 : SegG} {n : Nat}
    (habs : WalAbsD C Mr d lay ents)
    (habs' : WalAbsD C Mr d (tailLay lay pre (rzSeg g0 true lay.wr n) lay.wr) ents)
    (hR : RepOld lay) (hS : (segStream C Mr d lay.cuts lay.cuts.length).length = lay.wr)
    (hnd : (lay.segs.map (·.ino)).Nodup) (hs : lay.segs = pre ++ [g0])
    (hlen : g0.bs.length = g0.om.size) (htcz : g0.om.TcZ) (hn : 0 < n) :
    TailCrashStep C Mr d lay pre g0 (rzSeg g0 true lay.wr n) lay.wr cl k := by
  intro alt halt hok
  have hnd' : ((tailLay lay pre (rzSeg g0 true lay.wr n) lay.wr).segs.map (·.ino)).Nodup := by
    have e : (tailLay lay pre (rzSeg g0 true lay.wr n) lay.wr).segs.map (·.ino) = lay.segs.map (·.ino) := by
      rw [hs]; simp [tailLay, rzSeg]
    rw [e]; exact hnd
  obtain ⟨-, -, -, hhi, -⟩ := habs.metas g0 (by rw [hs]; simp)
  obtain ⟨-, -, -, hwb, -⟩ := habs.lastWin g0 (by rw [hs]; simp)
  obtain ⟨hXl, hXc⟩ := segBytesX_rzSeg (tg := lay.wr) hn (by omega) hlen (by omega) htcz.1
  have hR' := repOld_rzCands hs rfl hR hXl hXc
  exact crashOkA_tailRep hC habs habs' hR' hS hnd' hs rfl rfl rfl rfl rfl rfl rfl
    (fun z hz => by rw [hlen]; exact htcz.1 z hz) (rzSeg_zf hlen htcz) halt hok

/-- **The truncate's first step at the write position, F-Z or `RepOld`**: `rzStart_pure` with `TailZeros
lay ∨ (RepOld lay ∧ |S| = wr)` in place of F-Z (`rzStart_pureP`'s form; `Repair`'s truncate of the
torn frame at `wr`). -/
theorem rzStart_pureR {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {R : Roots} {jr : Ino}
    {s : AbsDiskState} {Ls : GMap GoString WalLay} {cl : List Claim} {n : Nat} {dir : GoString}
    {d : WalDur} {lay : WalLay} {pre : List SegG} {g0 : SegG} {k : Nat}
    (hW : WalsOk C Mr R jr s Ls cl n) (hd : s.wal !! dir = some d) (hl : Ls !! dir = some lay)
    (hs : lay.segs = pre ++ [g0]) (habs : ∃ ents, WalAbsD C Mr d lay ents)
    (hcut : g0.om.cut = none)
    (hZR : TailZeros lay ∨ (RepOld lay ∧ (segStream C Mr d lay.cuts lay.cuts.length).length = lay.wr))
    (hB : TailBound C Mr d lay) (hk : 0 < k)
    (htcz : g0.om.TcZ) (hlo : ¬ SegExact g0 → g0.om.lo ≤ lay.wr)
    (hS0 : (segStream C Mr d lay.cuts lay.cuts.length).length ≤ lay.wr) :
    WalsOk C Mr R jr s (<[dir := tailLay lay pre (rzSeg g0 true lay.wr k) lay.wr]> Ls) cl n ∧
      (∀ K c, DirKeysOk C Mr jr s Ls cl n K c →
        DirKeysOk C Mr jr s (<[dir := tailLay lay pre (rzSeg g0 true lay.wr k) lay.wr]> Ls) cl n K c) := by
  rcases hZR with hZ | ⟨hR, hS⟩
  · exact rzStart_pure hC hW hd hl hs habs hcut hZ hB hk htcz hlo hS0
  obtain ⟨ents, habs⟩ := habs
  obtain ⟨hsz, -, -, hhi, -⟩ := habs.metas g0 (by rw [hs]; simp)
  obtain ⟨-, -, -, hwb, -⟩ := habs.lastWin g0 (by rw [hs]; simp)
  have habs' : ∀ ents', WalAbsD C Mr d lay ents' →
      WalAbsD C Mr d (tailLay lay pre (rzSeg g0 true lay.wr k) lay.wr) ents' := fun ents' h =>
    walAbsD_rzStart h hs (Nat.le_refl _) (Nat.min_le_right _ _) (by omega)
      (segBytesX_rzSeg hk (by omega) hsz.symm (by omega) htcz.1) (Nat.le_of_eq hS)
  have hstep : TailCrashStepF C Mr d lay pre g0 (rzSeg g0 true lay.wr k) lay.wr cl n := by
    intro e0 hF hndF
    have hF' := walAbsD_full_tail habs hF (habs' ents habs) hs rfl rfl hndF rfl rfl (Nat.le_refl _)
    rw [← tailLay_unpurge] at hF'
    exact tailCrashStep_rzStartR (cl := cl) (k := n) hC hF hF' ((repOld_unpurge _ habs.nonempty).2 hR)
      hS hndF (by simp [hs]) hsz.symm htcz hk
  exact ⟨walsOk_tailA hW hd hl hs rfl rfl (by simp [rzSeg, hcut]) habs' hstep,
    fun K c h => dirKeysOk_tailA hW hd hl hstep h⟩

/-- **The truncate's first step at the write position, by the tail's right** (`walTail_truncSup`'s start;
the W7-W12 log, thirteenth session): F-Z by the key; F-Z or `RepOld` (= `TailPend`) lent or registered, not yet zeroed (`rzStart_pureR`), the last kept for the announced tail
(`repOld_rzCands`); the write position the stream's end (`hS`; W1-K: the key's too, so that the
truncate's zeros lie past the stream). -/
theorem rzStart_pureK {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {R : Roots} {jr : Ino}
    {s : AbsDiskState} {Ls : GMap GoString WalLay} {cl : List Claim} {n : Nat} {dir : GoString}
    {d : WalDur} {lay : WalLay} {pre : List SegG} {g0 : SegG} {k : Nat} {ok : Option (Nat × Bool)}
    (hW : WalsOk C Mr R jr s Ls cl n) (hd : s.wal !! dir = some d) (hl : Ls !! dir = some lay)
    (hs : lay.segs = pre ++ [g0]) (habs : ∃ ents, WalAbsD C Mr d lay ents)
    (hcut : g0.om.cut = none) (hZ : TailZK ok lay)
    (hS : (segStream C Mr d lay.cuts lay.cuts.length).length = lay.wr)
    (hB : TailBound C Mr d lay) (hk : 0 < k)
    (htcz : g0.om.TcZ) (hlo : ¬ SegExact g0 → g0.om.lo ≤ lay.wr) :
    WalsOk C Mr R jr s (<[dir := tailLay lay pre (rzSeg g0 true lay.wr k) lay.wr]> Ls) cl n ∧
      (∀ K c, DirKeysOk C Mr jr s Ls cl n K c →
        DirKeysOk C Mr jr s (<[dir := tailLay lay pre (rzSeg g0 true lay.wr k) lay.wr]> Ls) cl n K c) ∧
      TailRK ok (tailLay lay pre (rzSeg g0 true lay.wr k) lay.wr) := by
  have hRK : (segStream C Mr d lay.cuts lay.cuts.length).length = lay.wr → TailZeros lay ∨ RepOld lay →
      WalsOk C Mr R jr s (<[dir := tailLay lay pre (rzSeg g0 true lay.wr k) lay.wr]> Ls) cl n ∧
      (∀ K c, DirKeysOk C Mr jr s Ls cl n K c →
        DirKeysOk C Mr jr s (<[dir := tailLay lay pre (rzSeg g0 true lay.wr k) lay.wr]> Ls) cl n K c) ∧
      (TailZeros (tailLay lay pre (rzSeg g0 true lay.wr k) lay.wr) ∨
        RepOld (tailLay lay pre (rzSeg g0 true lay.wr k) lay.wr)) := fun hS' hR => by
    have hZR : TailZeros lay ∨
        (RepOld lay ∧ (segStream C Mr d lay.cuts lay.cuts.length).length = lay.wr) :=
      hR.elim Or.inl (fun h => Or.inr ⟨h, hS'⟩)
    obtain ⟨h1, h2⟩ := rzStart_pureR hC hW hd hl hs habs hcut hZR hB hk htcz hlo (Nat.le_of_eq hS')
    refine ⟨h1, h2, ?_⟩
    rcases hR with hR | hR
    · exact Or.inl hR
    · obtain ⟨ents, habs⟩ := habs
      obtain ⟨hsz, -, -, hhi, -⟩ := habs.metas g0 (by rw [hs]; simp)
      obtain ⟨-, -, -, hwb, -⟩ := habs.lastWin g0 (by rw [hs]; simp)
      obtain ⟨hXl, hXc⟩ := segBytesX_rzSeg (tg := lay.wr) hk (by omega) hsz.symm (by omega) htcz.1
      exact Or.inr (repOld_rzCands hs rfl hR hXl hXc)
  rcases ok with _ | ⟨kk, _ | _⟩
  · exact ⟨(rzStart_pure hC hW hd hl hs habs hcut hZ hB hk htcz hlo (Nat.le_of_eq hS)).1,
      (rzStart_pure hC hW hd hl hs habs hcut hZ hB hk htcz hlo (Nat.le_of_eq hS)).2, trivial⟩
  · exact hRK hS (hZ : TailZeros lay ∨ TailPend lay)
  · exact hRK hS (hZ : TailZ0 lay ∧ (TailZeros lay ∨ RepOld lay)).2

/-- **`RepOld` across the truncate's landing at `wr`** (`segBytesX_rzLand`: the same candidates). -/
theorem repOld_rzLand {lay : WalLay} {pre : List SegG} {g0 : SegG} {n : Nat}
    (hs : lay.segs = pre ++ [rzSeg g0 true lay.wr n]) (hR : RepOld lay)
    (hlen : g0.bs.length = g0.om.size) (hwr : lay.wr ≤ g0.om.size) (hhi : g0.om.size ≤ g0.om.hi) :
    RepOld (tailLay lay pre (rzLand g0 lay.wr n) lay.wr) :=
  repOld_sameCands hs rfl hR (segBytesX_rzLand hwr hlen hhi)

end pure

end WalFs
end EtcdGrove
end Perennial

end
