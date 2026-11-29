/-
`Open`'s poisoning of an invalid meta slot (the fork's c7bf5a9, `DB.poisonInvalidMeta`, T1b), its
pure facts: the poisoned image of a meta page (`poisonImg`: its meta's checksum set to the complement
of the sum its fields need), which is never a valid meta, and no per-byte mix of an invalid meta page
and its poisoned image is (`poison_mix_invalid`: the crash side's fact, a torn write of the poisoned
page over the invalid one); the file `poisonInvalidMeta` leaves (`poisonFile`: unchanged unless
exactly one slot is valid, else the other slot poisoned); and `openOK_poison`: the poisoned file is
an image of the same data, its committed state the old one with the slots it now holds (the current
slot unchanged, the other poisoned).
-/
module

public import Proof.go_etcd_io.bbolt.Open.Facts
public import Proof.go_etcd_io.bbolt.Crash.Good

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs
open go_etcd_io.bbolt.internal.common

section pure
variable [GooseExts]

/-! ## Definitions -/

/-- **The poisoned meta of a meta page `pg`**: its fields, with the checksum the complement of the
sum they need (`m.SetChecksum(^m.Sum64())`). -/
def poisonMeta (pg : List w8) : Meta := { metaOf pg with checksum' := ~~~ metaSum (metaOf pg) }

/-- **The poisoned image of a meta page**: `pg` with its meta (bytes 16 to 80) the poisoned meta;
only the checksum's bytes (72 to 80) change. -/
def poisonImg (pg : List w8) : List w8 := replaceBytes pg 16 (encode (poisonMeta pg))

/-- The file's bytes `X` with meta slot `j` poisoned. -/
def poisonAt (X : List w8) (j : Nat) : List w8 :=
  replaceBytes X (4096 * j) (poisonImg (bytesAt X (4096 * j) 4096))

/-- **The file `poisonInvalidMeta` leaves** (of at least two pages): unchanged unless exactly one
of the two meta slots holds a valid meta; then the other slot poisoned. -/
def poisonFile (X : List w8) : List w8 :=
  if decide (metaValid (metaOf (bytesAt X 0 4096))) =
      decide (metaValid (metaOf (bytesAt X 4096 4096))) then X
  else if metaValid (metaOf (bytesAt X 0 4096)) then poisonAt X 1 else poisonAt X 0

/-! ## Bytes -/

theorem replaceBytes_getElem? (X new : List w8) (k i : Nat) (h : k + new.length ≤ X.length) :
    (replaceBytes X k new)[i]? = if k ≤ i ∧ i < k + new.length then new[i - k]? else X[i]? := by
  unfold replaceBytes
  have hk : (X.take k).length = k := by simp; omega
  by_cases h1 : i < k
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take, if_pos h1,
      if_neg (by omega)]
  · by_cases h2 : i < k + new.length
    · rw [List.append_assoc, List.getElem?_append_right (by omega), hk,
        List.getElem?_append_left (by omega), if_pos ⟨by omega, h2⟩]
    · have hl : (X.take k ++ new).length = k + new.length := by rw [List.length_append, hk]
      rw [List.getElem?_append_right (by omega), List.getElem?_drop, if_neg (by omega), hl,
        show k + new.length + (i - (k + new.length)) = i by omega]

/-- The bytes written by a replacement, read back. -/
theorem bytesAt_replaceBytes_in (X new : List w8) (k : Nat) (h : k + new.length ≤ X.length) :
    bytesAt (replaceBytes X k new) k new.length = new := by
  unfold bytesAt; exact replaceBytes_drop_take X k new h

/-- The bytes outside a replacement are unchanged. -/
theorem bytesAt_replaceBytes_out (X new : List w8) (k a L : Nat) (h : k + new.length ≤ X.length)
    (hd : a + L ≤ k ∨ k + new.length ≤ a) :
    bytesAt (replaceBytes X k new) a L = bytesAt X a L := by
  apply List.ext_getElem?
  intro i
  unfold bytesAt
  rw [List.getElem?_take, List.getElem?_take, List.getElem?_drop, List.getElem?_drop]
  split
  · rw [replaceBytes_getElem? X new k _ h, if_neg (by omega)]
  · rfl

/-- No byte of the complement of a word is the word's byte. -/
theorem encode_not_byte_ne (s : w64) (k : Nat) (hk : k < 8) :
    (encode (~~~s))[k]? ≠ (encode s)[k]? := by
  rw [encode_w64, encode_w64, BitVec.toNat_not]
  have hs : s.toNat < 18446744073709551616 := s.isLt
  generalize s.toNat = n at hs ⊢
  simp only [natBytes, Nat.reducePow]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, ne_eq, Option.some.injEq]
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.reducePow] at this
    omega

theorem not_ne_self (s : w64) : ~~~s ≠ s := by
  intro h
  exact encode_not_byte_ne s 0 (by decide) (by rw [h])

/-! ## A meta's encoding -/

/-- A meta with its checksum replaced: its first 56 bytes, then the checksum's. -/
theorem encode_meta_with (M : Meta) (c : w64) :
    encode ({ M with checksum' := c } : Meta) = (encode M).take 56 ++ encode c := by
  show encode (M.magic', M.version', M.pageSize', M.flags', M.root', M.freelist', M.pgid',
      M.txid', c) = List.take 56 (encode (M.magic', M.version', M.pageSize', M.flags', M.root',
      M.freelist', M.pgid', M.txid', M.checksum')) ++ encode c
  simp only [ByteEncoding.prod_encode, ← List.append_assoc]
  rw [List.take_left' (by simp)]

/-! ## The poisoned page -/

theorem bytesAt_meta_length (pg : List w8) (h : 80 ≤ pg.length) : (bytesAt pg 16 64).length = 64 := by
  simp [bytesAt]; omega

/-- A page's meta bytes are its meta's encoding. -/
theorem encode_metaOf (pg : List w8) (h : 80 ≤ pg.length) : encode (metaOf pg) = bytesAt pg 16 64 :=
  ByteEncoding.encode_decode _ (bytesAt_meta_length pg h)

theorem poisonImg_length (pg : List w8) (h : 80 ≤ pg.length) : (poisonImg pg).length = pg.length :=
  replaceBytes_length pg 16 _ (by rw [ByteEncoding.encode_length]; omega)

theorem poisonImg_getElem? (pg : List w8) (h : 80 ≤ pg.length) (i : Nat) :
    (poisonImg pg)[i]? =
      if 16 ≤ i ∧ i < 80 then (encode (poisonMeta pg))[i - 16]? else pg[i]? := by
  unfold poisonImg
  rw [replaceBytes_getElem? _ _ _ _ (by rw [ByteEncoding.encode_length]; omega),
    ByteEncoding.encode_length]

/-- **The poisoned page's meta is the poisoned meta.** -/
theorem metaOf_poisonImg (pg : List w8) (h : 80 ≤ pg.length) : metaOf (poisonImg pg) = poisonMeta pg := by
  have e := bytesAt_replaceBytes_in pg (encode (poisonMeta pg)) 16
    (by rw [ByteEncoding.encode_length]; omega)
  rw [ByteEncoding.encode_length] at e
  unfold metaOf poisonImg
  rw [e, ByteEncoding.decode_encode]

/-- A meta whose checksum is the complement of its sum is not valid (stated over the checksum's
value `c`: the kernel must not unfold `metaSum`). -/
theorem metaValid_poison_not (M : Meta) (c : w64) (hc : c = ~~~ metaSum M) :
    ¬ metaValid ({ M with checksum' := c } : Meta) := by
  intro hv
  have h1 : c = metaSum ({ M with checksum' := c } : Meta) := hv.2.2
  rw [metaSum_checksum, hc] at h1
  exact not_ne_self _ h1

/-- **A poisoned page holds no valid meta** (its checksum is the complement of its sum). -/
theorem poisonImg_invalid (pg : List w8) (h : 80 ≤ pg.length) : ¬ metaValid (metaOf (poisonImg pg)) := by
  rw [metaOf_poisonImg pg h]
  unfold poisonMeta
  exact metaValid_poison_not _ _ rfl

/-- The poisoned page's tail (from byte 80) is the page's. -/
theorem poisonImg_drop80 (pg : List w8) (h : 80 ≤ pg.length) : (poisonImg pg).drop 80 = pg.drop 80 := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_drop, List.getElem?_drop, poisonImg_getElem? pg h, if_neg (by omega)]

theorem poisonImg_tail (pg : List w8) (h : 80 ≤ pg.length) (hz : metaTailZero pg) :
    metaTailZero (poisonImg pg) := by
  unfold metaTailZero at *
  rw [poisonImg_drop80 pg h]; exact hz

/-- **No per-byte mix of an invalid meta page and its poisoned image holds a valid meta**: every
byte of `mix` is `pg`'s or `poisonImg pg`'s. The two agree but on the checksum's eight bytes, and
each of those differs: a mix that validates has the checksum the fields need, which is the
complement of each poisoned byte, so it takes all eight from `pg`, whose meta is then valid. -/
theorem poison_mix_invalid (pg mix : List w8) (hl : 80 ≤ pg.length) (hml : mix.length = pg.length)
    (hinv : ¬ metaValid (metaOf pg))
    (hmix : ∀ i : Nat, mix[i]? = pg[i]? ∨ mix[i]? = (poisonImg pg)[i]?) :
    ¬ metaValid (metaOf mix) := by
  -- the meta `M` of `pg`, its sum `s`, its bytes `P`; the meta bytes `B` of `mix`
  have hP := encode_metaOf pg hl
  have hPM := encode_meta_with (metaOf pg) (~~~ metaSum (metaOf pg))
  have hPs := encode_meta_split (metaOf pg)
  have hBl : (bytesAt mix 16 64).length = 64 := bytesAt_meta_length mix (by omega)
  have hk56 : ((encode (metaOf pg)).take 56).length = 56 := by simp
  -- byte `16 + k` of `mix`, read as `pg`'s or the poisoned meta's
  have hbyte : ∀ k, k < 64 → (bytesAt mix 16 64)[k]? = (encode (metaOf pg))[k]? ∨
      (bytesAt mix 16 64)[k]? = (encode (poisonMeta pg))[k]? := by
    intro k hk
    rw [bytesAt_getElem? _ _ _ _ hk]
    rcases hmix (16 + k) with e | e
    · left; rw [e, hP, bytesAt_getElem? _ _ _ _ hk]
    · right; rw [e, poisonImg_getElem? pg hl, if_pos ⟨by omega, by omega⟩,
        show 16 + k - 16 = k by omega]
  -- the first 56 bytes are `pg`'s
  have htake : (bytesAt mix 16 64).take 56 = (encode (metaOf pg)).take 56 := by
    apply List.ext_getElem?
    intro k
    rw [List.getElem?_take, List.getElem?_take]
    split
    · rcases hbyte k (by omega) with e | e
      · exact e
      · rw [e]; unfold poisonMeta; rw [hPM, List.getElem?_append_left (by rw [hk56]; omega)]
        rw [List.getElem?_take, if_pos (by omega)]
    · rfl
  -- the checksum's bytes: `pg`'s or the complement's
  have hcs : ∀ k, k < 8 → ((bytesAt mix 16 64).drop 56)[k]? = (encode (metaOf pg).checksum')[k]? ∨
      ((bytesAt mix 16 64).drop 56)[k]? = (encode (~~~ metaSum (metaOf pg)))[k]? := by
    intro k hk
    rw [List.getElem?_drop]
    rcases hbyte (56 + k) (by omega) with e | e
    · left; rw [e]
      rw [hPs]
      rw [List.getElem?_append_right (by rw [hk56]; omega), hk56, show 56 + k - 56 = k by omega]
    · right; rw [e]; unfold poisonMeta
      rw [hPM, List.getElem?_append_right (by rw [hk56]; omega), hk56, show 56 + k - 56 = k by omega]
  have hdl : ((bytesAt mix 16 64).drop 56).length = 8 := by simp [hBl]
  -- `mix`'s meta: `pg`'s fields, its own checksum
  have hmeta : metaOf mix =
      ({ metaOf pg with checksum' := decode ((bytesAt mix 16 64).drop 56) } : Meta) := by
    show (decode (bytesAt mix 16 64) : Meta) = _
    have : bytesAt mix 16 64 = encode ({ metaOf pg with
        checksum' := decode ((bytesAt mix 16 64).drop 56) } : Meta) := by
      rw [encode_meta_with, ByteEncoding.encode_decode _ hdl, ← htake, List.take_append_drop]
    generalize (decode ((bytesAt mix 16 64).drop 56) : w64) = cb at this ⊢
    rw [this, ByteEncoding.decode_encode]
  intro hv
  rw [hmeta] at hv
  obtain ⟨hv1, hv2, hv3⟩ := hv
  rw [metaSum_checksum] at hv3
  -- the checksum bytes are the sum's
  have hcb : (bytesAt mix 16 64).drop 56 = encode (metaSum (metaOf pg)) := by
    rw [← hv3, ByteEncoding.encode_decode _ hdl]
  have hceq : encode (metaOf pg).checksum' = encode (metaSum (metaOf pg)) := by
    apply List.ext_getElem?
    intro k
    by_cases hk : k < 8
    · rcases hcs k hk with e | e
      · rw [← e, hcb]
      · rw [hcb] at e; exact absurd e.symm (encode_not_byte_ne _ k hk)
    · rw [List.getElem?_eq_none (by rw [ByteEncoding.encode_length]; omega),
        List.getElem?_eq_none (by rw [ByteEncoding.encode_length]; omega)]
  exact hinv ⟨hv1, hv2, ByteEncoding.encode_inj hceq⟩

/-! ## The poisoned file -/

theorem bytesAt_slot_length (X : List w8) (j : Nat) (h : 4096 * j + 4096 ≤ X.length) :
    (bytesAt X (4096 * j) 4096).length = 4096 := by
  simp [bytesAt]; omega

theorem poisonImg_slot_length (X : List w8) (j : Nat) (h : 4096 * j + 4096 ≤ X.length) :
    (poisonImg (bytesAt X (4096 * j) 4096)).length = 4096 := by
  rw [poisonImg_length _ (by rw [bytesAt_slot_length X j h]; omega), bytesAt_slot_length X j h]

theorem poisonAt_length (X : List w8) (j : Nat) (h : 4096 * j + 4096 ≤ X.length) :
    (poisonAt X j).length = X.length :=
  replaceBytes_length X _ _ (by rw [poisonImg_slot_length X j h]; exact h)

/-- The poisoned slot, read back. -/
theorem poisonAt_slot (X : List w8) (j : Nat) (h : 4096 * j + 4096 ≤ X.length) :
    bytesAt (poisonAt X j) (4096 * j) 4096 = poisonImg (bytesAt X (4096 * j) 4096) := by
  have e := bytesAt_replaceBytes_in X (poisonImg (bytesAt X (4096 * j) 4096)) (4096 * j)
    (by rw [poisonImg_slot_length X j h]; exact h)
  rw [poisonImg_slot_length X j h] at e
  exact e

/-- Bytes outside the poisoned slot are unchanged. -/
theorem poisonAt_out (X : List w8) (j a L : Nat) (h : 4096 * j + 4096 ≤ X.length)
    (hd : a + L ≤ 4096 * j ∨ 4096 * j + 4096 ≤ a) :
    bytesAt (poisonAt X j) a L = bytesAt X a L :=
  bytesAt_replaceBytes_out X _ _ a L (by rw [poisonImg_slot_length X j h]; exact h)
    (by rw [poisonImg_slot_length X j h]; exact hd)

theorem poisonAt_getElem?_hi (X : List w8) (j b : Nat) (h : 4096 * j + 4096 ≤ X.length)
    (hb : 4096 * j + 4096 ≤ b) : (poisonAt X j)[b]? = X[b]? := by
  unfold poisonAt
  rw [replaceBytes_getElem? _ _ _ _ (by rw [poisonImg_slot_length X j h]; exact h),
    if_neg (by rw [poisonImg_slot_length X j h]; omega)]

theorem poisonFile_length (X : List w8) (h : 8192 ≤ X.length) :
    (poisonFile X).length = X.length := by
  unfold poisonFile
  split
  · rfl
  · split
    · exact poisonAt_length X 1 (by omega)
    · exact poisonAt_length X 0 (by omega)

/-- **The poisoning leaves every byte past the two meta slots.** -/
theorem poisonFile_getElem?_hi (X : List w8) (b : Nat) (h : 8192 ≤ X.length) (hb : 8192 ≤ b) :
    (poisonFile X)[b]? = X[b]? := by
  unfold poisonFile
  split
  · rfl
  · split
    · exact poisonAt_getElem?_hi X 1 b (by omega) (by omega)
    · exact poisonAt_getElem?_hi X 0 b (by omega) (by omega)

/-! ## The committed state -/

/-- **Poisoning the slot the current meta is not on keeps `metaOk`.** -/
theorem metaOk_poison (C : CommitSt) (hC : C.metaOk) :
    ({ C with m0 := if C.txid % 2 = 0 then C.m0 else poisonImg C.m0,
              m1 := if C.txid % 2 = 0 then poisonImg C.m1 else C.m1 } : CommitSt).metaOk := by
  obtain ⟨h0, h1, hps, hz0, hz1, hcv, hcm, -⟩ := hC
  have hs0 : C.slot 0 = C.m0 := by simp [CommitSt.slot]
  have hs1 : C.slot 1 = C.m1 := by simp [CommitSt.slot]
  rcases Nat.mod_two_eq_zero_or_one C.txid with he | ho
  · rw [if_pos he, if_pos he]
    have hcur : C.slot C.txid = C.m0 := by simp [CommitSt.slot, he]
    have hoth : C.slot (C.txid + 1) = C.m1 := by
      simp [CommitSt.slot, show (C.txid + 1) % 2 ≠ 0 by omega]
    rw [hcur] at hcv hcm
    generalize hC' : ({ C with m0 := C.m0, m1 := poisonImg C.m1 } : CommitSt) = C'
    have e0 : C'.m0 = C.m0 := by rw [← hC']
    have e1 : C'.m1 = poisonImg C.m1 := by rw [← hC']
    have et : C'.txid = C.txid := by rw [← hC']
    have ei : C'.isMeta = C.isMeta := by rw [← hC']; rfl
    have sl : ∀ i, C'.slot i = if i % 2 = 0 then C.m0 else poisonImg C.m1 := by
      intro i; unfold CommitSt.slot; rw [e0, e1]
    refine ⟨by rw [e0]; exact h0, by rw [e1, poisonImg_length _ (by omega)]; exact h1, ?_,
      by rw [e0]; exact hz0, by rw [e1]; exact poisonImg_tail _ (by omega) hz1, ?_, ?_, ?_⟩
    · intro i hi
      rw [sl] at hi ⊢
      split at hi
      · rename_i hi2; rw [if_pos hi2]; have := hps 0; rw [hs0] at this; exact this hi
      · exact absurd hi (poisonImg_invalid _ (by omega))
    · rw [sl, et, if_pos he]; exact hcv
    · rw [sl, et, if_pos he, ei]; exact hcm
    · rw [sl, et, if_neg (by omega)]; intro hv; exact absurd hv (poisonImg_invalid _ (by omega))
  · have hne : C.txid % 2 ≠ 0 := by omega
    rw [if_neg hne, if_neg hne]
    have hcur : C.slot C.txid = C.m1 := by simp [CommitSt.slot, hne]
    have hoth : C.slot (C.txid + 1) = C.m0 := by
      simp [CommitSt.slot, show (C.txid + 1) % 2 = 0 by omega]
    rw [hcur] at hcv hcm
    generalize hC' : ({ C with m0 := poisonImg C.m0, m1 := C.m1 } : CommitSt) = C'
    have e0 : C'.m0 = poisonImg C.m0 := by rw [← hC']
    have e1 : C'.m1 = C.m1 := by rw [← hC']
    have et : C'.txid = C.txid := by rw [← hC']
    have ei : C'.isMeta = C.isMeta := by rw [← hC']; rfl
    have sl : ∀ i, C'.slot i = if i % 2 = 0 then poisonImg C.m0 else C.m1 := by
      intro i; unfold CommitSt.slot; rw [e0, e1]
    refine ⟨by rw [e0, poisonImg_length _ (by omega)]; exact h0, by rw [e1]; exact h1, ?_,
      by rw [e0]; exact poisonImg_tail _ (by omega) hz0, by rw [e1]; exact hz1, ?_, ?_, ?_⟩
    · intro i hi
      rw [sl] at hi ⊢
      split at hi
      · exact absurd hi (poisonImg_invalid _ (by omega))
      · rename_i hi2; rw [if_neg hi2]; have := hps 1; rw [hs1] at this; exact this hi
    · rw [sl, et, if_neg hne]; exact hcv
    · rw [sl, et, if_neg hne, ei]; exact hcm
    · rw [sl, et, if_pos (by omega)]; intro hv; exact absurd hv (poisonImg_invalid _ (by omega))

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk]

/-- **Poisoning keeps `openOK`**: the file `ys` holding `poisonFile` of an opened file's bytes `xs`
(same length, any `OsMeta` `m'` of the same size) is an image of the same data `D`; its committed
state is `C` with the slots `ys` holds: if both slots validate or neither does (`poisonFile`
changes nothing), `C`'s own; else `C`'s current slot and the other slot poisoned. Its txid, tree,
high-water mark and freelist page are `C`'s. -/
theorem openOK_poison (C : CommitSt) (D : Data) (m m' : OsMeta) (xs ys : List ByteG)
    (h : openOK C D m xs) (hl : xs.length = m.size)
    (hy : ys.map Prod.fst = poisonFile (xs.map Prod.fst)) (hsz : m'.size = m.size) :
    openOK { C with m0 := bytesAt (ys.map Prod.fst) 0 4096,
                    m1 := bytesAt (ys.map Prod.fst) 4096 4096 } D m' ys := by
  have h12 := openOK_size C D m xs h
  unfold openOK at h ⊢
  obtain ⟨himg, hmok, htree, hfl, hhwm, htx1, htx2, hD⟩ := h
  generalize hX : xs.map Prod.fst = X at himg hfl hy
  generalize hY : ys.map Prod.fst = Y at hy ⊢
  have hXl : X.length = m.size := by rw [← hX, List.length_map, hl]
  have hR : RefImg X C := ⟨himg, hmok, htree, hfl, by omega, htx1, htx2⟩
  have hYl : Y.length = X.length := by rw [hy, poisonFile_length X (by omega)]
  have hlen : C.hwm * 4096 ≤ Y.length := by omega
  have hag : ∀ b, protData X C b → Y[b]? = X[b]? := fun b hb => by
    rw [hy]; exact poisonFile_getElem?_hi X b (by omega) (protData_range hR hb).1
  -- the slots
  obtain ⟨h0, h1, -⟩ := himg
  have hm : ({ C with m0 := bytesAt Y 0 4096, m1 := bytesAt Y 4096 4096 } : CommitSt).metaOk := by
    by_cases hv : decide (metaValid (metaOf (bytesAt X 0 4096))) =
        decide (metaValid (metaOf (bytesAt X 4096 4096)))
    · have e : Y = X := by rw [hy]; unfold poisonFile; rw [if_pos hv]
      rw [e, ← h0, ← h1]; exact hmok
    · have hcv := hmok.2.2.2.2.2.1
      by_cases hv0 : metaValid (metaOf (bytesAt X 0 4096))
      · have hv1 : ¬ metaValid (metaOf (bytesAt X 4096 4096)) := by
          intro h'; exact hv (by simp [hv0, h'])
        have e : Y = poisonAt X 1 := by rw [hy]; unfold poisonFile; rw [if_neg hv, if_pos hv0]
        have he : C.txid % 2 = 0 := by
          refine Classical.byContradiction fun hne => ?_
          unfold CommitSt.slot at hcv; rw [if_neg hne, h1] at hcv; exact hv1 hcv
        have := metaOk_poison C hmok
        rw [if_pos he, if_pos he] at this
        have es := poisonAt_slot X 1 (by omega)
        simp only [Nat.mul_one] at es
        rw [e, poisonAt_out X 1 0 4096 (by omega) (by omega), es, ← h0, ← h1]
        exact this
      · have hv1 : metaValid (metaOf (bytesAt X 4096 4096)) := by
          refine Classical.byContradiction fun h' => ?_; exact hv (by simp [hv0, h'])
        have e : Y = poisonAt X 0 := by rw [hy]; unfold poisonFile; rw [if_neg hv, if_neg hv0]
        have ho : C.txid % 2 ≠ 0 := by
          intro he
          unfold CommitSt.slot at hcv; rw [if_pos he, h0] at hcv; exact hv0 hcv
        have := metaOk_poison C hmok
        rw [if_neg ho, if_neg ho] at this
        have es := poisonAt_slot X 0 (by omega)
        simp only [Nat.mul_zero] at es
        rw [e, poisonAt_out X 0 4096 4096 (by omega) (by omega), es, ← h1, ← h0]
        exact this
  refine ⟨⟨rfl, rfl, (treePages_transfer X Y C hR hlen hag).symm⟩, hm, htree, ?_,
    by show C.hwm * 4096 ≤ m'.size; omega, htx1,
    htx2, hD⟩
  intro f hf
  have hf' := hR.fl f hf
  rw [filePage_fl_transfer X Y C hR hlen hag f hf]
  exact hf'

end pure

end bbolt
end EtcdGrove
end Perennial
