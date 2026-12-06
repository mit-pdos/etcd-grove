/-
**What `needsInit` re-initializes, and what it keeps** (#88 B7): `initRedo X` is the converse of
`DB.needsInit.spec`'s condition, the bytes `X` that `Open` initializes again (empty, or `initPartial`
with a meta slot outside the file or invalid).

* `openOK_initPartial_pages` (P1): an opened file (`openOK`) whose bytes `initPartial` accepts is four
  pages, pages 2 and 3 `init`'s: its root is page 3 (page 2's flag bytes, zero or `init`'s, make it
  neither a leaf nor a branch), its freelist page 2 (the current meta's freelist bytes, zero or `init`'s,
  name page 0 or 2), and the header bytes the tree and the freelist page fix are `init`'s.
* `bCsOk_initA_dur` (P3): the init facts (`InitOk`) of a settled durable file of at most four pages of
  zero-or-`init` bytes with the init ordering.
* `fileInit_openOK` (P2): such a file that `needsInit` keeps is `init`'s database: both metas validate,
  so (the init ordering) it is four pages with pages 2 and 3 `init`'s, and (`initMv_mix`) its meta bytes
  are `init`'s; its committed state is `initC` with the file's two slots.
-/
module

public import Proof.go_etcd_io.bbolt.Open.InitPartial
public import Proof.go_etcd_io.bbolt.Open.MetaMix
public import Proof.go_etcd_io.bbolt.Inv.BFileInit

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs
open go_etcd_io.bbolt.internal.common Spill

section
variable [GooseExts]

/-- `needsInit` re-initializes the bytes `X` (not read-only): `DB.needsInit.spec`'s converse condition. -/
def initRedo (X : List w8) : Prop :=
  X.length = 0 ∨ (initPartial X ∧
    ∃ i < 2, ¬ (i < X.length / 4096 ∧ metaValid (metaOf (bytesAt X (4096 * i) 4096))))

namespace InitRedo

/-! ## `init`'s bytes -/

/-- `init`'s header bytes of page `r` (2 or 3) at offset `j`, as `Nat`s: its id, its flags. -/
def pgN (r j : Nat) : Nat := if j = 0 then r else if j = 8 then (if r = 2 then 16 else 2) else 0

/-- `init`'s meta bytes of slot `i` at offset `j` of the meta, as `Nat`s. -/
def metaN (i j : Nat) : Nat := (if i = 0 then MetaMix.initMvN0 else MetaMix.initMvN1).getD j 0

/-- Every byte zero or `init`'s. -/
def ZI (X : List w8) : Prop := ∀ k x, X[k]? = some x → x = 0 ∨ x = initByte k

theorem initImg_getElem (b : Nat) (hb : b < 16384) : initImg[b]? = some (initByte b) := by
  unfold initByte
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [initImg_length]; exact hb)]
  rfl

theorem initByte_of (b : Nat) (x : w8) (h : initImg[b]? = some x) : initByte b = x := by
  unfold initByte
  rw [List.getD_eq_getElem?_getD, h]
  rfl

theorem zi_of_initPartial {X : List w8} (hp : initPartial X) : ZI X := by
  intro k x hk
  rcases hp.2 k x hk with h | h
  · left; rw [h]; rfl
  · right; exact (initByte_of k x h).symm

theorem initPartial_of_zi {X : List w8} (hle : X.length ≤ 16384) (h : ZI X) : initPartial X := by
  refine ⟨hle, fun k x hk => ?_⟩
  have hkl : k < X.length := (List.getElem?_eq_some_iff.1 hk).1
  rcases h k x hk with h0 | h1
  · left; rw [h0]; rfl
  · right; rw [h1]; exact initImg_getElem k (by omega)

omit [GooseExts] in
theorem w8_eq_of_toNat {x y : w8} (h : x.toNat = y.toNat) : x = y := BitVec.eq_of_toNat_eq h

theorem hdr2_bytes :
    (encode (emptyHdr 2 (W16 16))).map BitVec.toNat = [2, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0] := by
  with_unfolding_all rfl

theorem hdr3_bytes :
    (encode (emptyHdr 3 (W16 2))).map BitVec.toNat = [3, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0] := by
  with_unfolding_all rfl

theorem pgN2 : ∀ j < 16, ([2, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0] : List Nat)[j]? = some (pgN 2 j) := by
  decide

theorem pgN3 : ∀ j < 16, ([3, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0] : List Nat)[j]? = some (pgN 3 j) := by
  decide

/-- `initImg`'s byte at offset `j` of page `r`. -/
theorem initImg_pg (r : Nat) (hr : r = 2 ∨ r = 3) (j : Nat) (hj : j < 4096) :
    (initImg[4096 * r + j]?).map BitVec.toNat = some (pgN r j) := by
  have hs : initImg[4096 * r + j]? = (bytesAt initImg (4096 * r) 4096)[j]? :=
    (bytesAt_getElem? initImg _ _ _ hj).symm
  have he : ∀ (id : Nat) (fl : w16) (L : List Nat), (encode (emptyHdr id fl)).map BitVec.toNat = L →
      (∀ j < 16, L[j]? = some (pgN r j)) → ((emptyPg id fl)[j]?).map BitVec.toNat = some (pgN r j) := by
    intro id fl L hL hpg
    unfold emptyPg
    by_cases h16 : j < 16
    · rw [List.getElem?_append_left (by rw [ByteEncoding.encode_length]; exact h16),
        ← List.getElem?_map, hL]
      exact hpg j h16
    · rw [List.getElem?_append_right (by rw [ByteEncoding.encode_length]; omega),
        ByteEncoding.encode_length, List.getElem?_replicate, if_pos (by omega)]
      simp only [Option.map_some]
      unfold pgN
      rw [if_neg (by omega), if_neg (by omega)]
      rfl
  rw [hs]
  rcases hr with rfl | rfl
  · rw [initImg_slot 2 (by omega)]
    exact he 2 (W16 16) _ hdr2_bytes pgN2
  · rw [initImg_slot 3 (by omega)]
    exact he 3 (W16 2) _ hdr3_bytes pgN3

theorem initByte_pg (r : Nat) (hr : r = 2 ∨ r = 3) (j : Nat) (hj : j < 4096) :
    (initByte (4096 * r + j)).toNat = pgN r j := by
  have h := initImg_pg r hr j hj
  rw [initImg_getElem _ (by rcases hr with rfl | rfl <;> omega)] at h
  simpa using h

/-- `initImg`'s meta bytes of slot `i`. -/
theorem initImg_meta (i : Nat) (hi : i < 2) (j : Nat) (hj : j < 64) :
    initImg[4096 * i + 16 + j]? = (encode (metaSummed (initMv i)))[j]? := by
  have hs : initImg[4096 * i + (16 + j)]? = (bytesAt initImg (4096 * i) 4096)[16 + j]? :=
    (bytesAt_getElem? initImg _ _ _ (by omega)).symm
  have he : ∀ mv : Meta, (metaBuf mv)[16 + j]? = (encode (metaSummed mv))[j]? := by
    intro mv
    unfold metaBuf
    rw [List.append_assoc, List.getElem?_append_right (by rw [ByteEncoding.encode_length]; omega),
      ByteEncoding.encode_length, show 16 + j - 16 = j by omega,
      List.getElem?_append_left (by rw [ByteEncoding.encode_length]; exact hj)]
  rw [Nat.add_assoc, hs]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [initImg_slot 0 (by omega)]; exact he _
  · rw [initImg_slot 1 (by omega)]; exact he _

theorem initByte_meta (i : Nat) (hi : i < 2) (j : Nat) (hj : j < 64) :
    (initByte (4096 * i + 16 + j)).toNat = metaN i j := by
  have h := initImg_meta i hi j hj
  rw [initImg_getElem _ (by omega)] at h
  have h2 := congrArg (Option.map BitVec.toNat) h
  rw [← List.getElem?_map] at h2
  unfold metaN
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [MetaMix.initMvN0_eq] at h2
    rw [if_pos rfl, List.getD_eq_getElem?_getD, ← h2]; rfl
  · rw [MetaMix.initMvN1_eq] at h2
    rw [if_neg (by omega), List.getD_eq_getElem?_getD, ← h2]; rfl

/-- `initImg`'s meta tails are zero. -/
theorem initByte_tail (i : Nat) (hi : i < 2) (k : Nat) (hk1 : 80 ≤ k) (hk2 : k < 4096) :
    initByte (4096 * i + k) = 0 := by
  have hs : initImg[4096 * i + k]? = (bytesAt initImg (4096 * i) 4096)[k]? :=
    (bytesAt_getElem? initImg _ _ _ hk2).symm
  have he : ∀ mv : Meta, (metaBuf mv)[k]? = some 0 := by
    intro mv
    have h := congrArg (fun l : List w8 => l[k - 80]?) (metaBuf_drop80 mv)
    simp only [List.getElem?_drop, List.getElem?_replicate] at h
    rw [show 80 + (k - 80) = k by omega, if_pos (by omega)] at h
    exact h
  apply initByte_of
  rw [hs]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [initImg_slot 0 (by omega)]; exact he _
  · rw [initImg_slot 1 (by omega)]; exact he _

/-! ## Reading bytes -/

omit [GooseExts] in
theorem bytesAt_bytesAt (X : List w8) (a L o n : Nat) (h : o + n ≤ L) :
    bytesAt (bytesAt X a L) o n = bytesAt X (a + o) n := by
  unfold bytesAt
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

omit [GooseExts] in
theorem bytesAt_eq_of (X : List w8) (a L : Nat) (l : List w8) (hl : l.length = L)
    (h : ∀ j < L, X[a + j]? = l[j]?) : bytesAt X a L = l := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < L
  · rw [bytesAt_getElem? X a L j hj, h j hj]
  · unfold bytesAt
    rw [List.getElem?_take, if_neg hj, List.getElem?_eq_none (by omega)]

theorem pageFlags_bytes (pg : List w8) : pageFlags pg = (decode (bytesAt pg 8 2) : w16).toNat := by
  have e : ((bytesAt pg 0 16).drop 8).take 2 = bytesAt pg 8 2 := by
    unfold bytesAt
    rw [List.drop_zero, List.drop_take, List.take_take]
    rfl
  show (decode (((bytesAt pg 0 16).drop 8).take 2) : w16).toNat = _
  rw [e]

theorem pageId_bytes (pg : List w8) : pageId pg = (decode (bytesAt pg 0 8) : w64).toNat := by
  have e : (bytesAt pg 0 16).take 8 = bytesAt pg 0 8 := by
    unfold bytesAt
    rw [List.take_take]
    rfl
  show (decode ((bytesAt pg 0 16).take 8) : w64).toNat = _
  rw [e]

theorem flags_read (X : List w8) (a : Nat) (x8 : w8) (h8 : X[a + 8]? = some x8)
    (h9 : X[a + 8 + 1]? = some 0) (L : Nat) (hL : 16 ≤ L) : pageFlags (bytesAt X a L) = x8.toNat := by
  rw [pageFlags_bytes, bytesAt_bytesAt X a L 8 2 (by omega),
    initPartial_bytesAt_two X _ x8 0 h8 h9, decode_w16, BitVec.toNat_ofNat]
  have hz0 : BitVec.toNat (0 : w8) = 0 := rfl
  simp only [bytesNat, hz0]
  have := x8.isLt
  omega

theorem id_read (X : List w8) (a : Nat) (x0 : w8) (h0 : X[a]? = some x0)
    (hz : ∀ k, 1 ≤ k → k < 8 → X[a + k]? = some 0) (L : Nat) (hL : 16 ≤ L) :
    pageId (bytesAt X a L) = x0.toNat := by
  have hb : bytesAt X a 8 = [x0, 0, 0, 0, 0, 0, 0, 0] := by
    apply bytesAt_eq_of X a 8 _ rfl
    intro j hj
    rcases (show j = 0 ∨ (1 ≤ j ∧ j < 8) by omega) with rfl | hj'
    · exact h0
    · rw [hz j hj'.1 hj'.2]
      rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [pageId_bytes, bytesAt_bytesAt X a L 0 8 (by omega), Nat.add_zero, hb, decode_w64,
    BitVec.toNat_ofNat]
  have hz0 : BitVec.toNat (0 : w8) = 0 := rfl
  simp only [bytesNat, hz0]
  have := x0.isLt
  omega

theorem metaOf_freelist (pg : List w8) :
    (metaOf pg).freelist' = BitVec.ofNat 64 (bytesNat (bytesAt pg 48 8)) := by
  unfold metaOf
  show (decode ((((((bytesAt pg 16 64).drop 4).drop 4).drop 4).drop 4).drop 16 |>.take 8) : w64) = _
  rw [decode_w64]
  congr 2
  unfold bytesAt
  simp only [List.drop_drop, List.drop_take, List.take_take]
  rfl

/-! ## Zero-or-`init` pages -/

theorem zi_pg (X : List w8) (hzi : ZI X) (r : Nat) (hr : r = 2 ∨ r = 3) (j : Nat) (hj : j < 4096)
    (hb : 4096 * r + j < X.length) :
    ∃ x, X[4096 * r + j]? = some x ∧ (x.toNat = 0 ∨ x.toNat = pgN r j) := by
  refine ⟨X[4096 * r + j], List.getElem?_eq_getElem hb, ?_⟩
  rcases hzi _ _ (List.getElem?_eq_getElem hb) with h | h
  · left; rw [h]; rfl
  · right; rw [h]; exact initByte_pg r hr j hj

theorem zi_pg0 (X : List w8) (hzi : ZI X) (r : Nat) (hr : r = 2 ∨ r = 3) (j : Nat) (hj : j < 4096)
    (hb : 4096 * r + j < X.length) (h0 : pgN r j = 0) : X[4096 * r + j]? = some 0 := by
  obtain ⟨x, hx, h⟩ := zi_pg X hzi r hr j hj hb
  rw [h0, or_self] at h
  rw [hx, w8_eq_of_toNat (y := 0) h]

theorem pgN_zero (r j : Nat) (h0 : j ≠ 0) (h8 : j ≠ 8) : pgN r j = 0 := by
  unfold pgN; rw [if_neg h0, if_neg h8]

/-- The flags of page `r` of zero-or-`init` bytes: its byte 8. -/
theorem zi_flags (X : List w8) (hzi : ZI X) (r : Nat) (hr : r = 2 ∨ r = 3)
    (hb : 4096 * r + 16 ≤ X.length) (L : Nat) (hL : 16 ≤ L) :
    ∃ x, X[4096 * r + 8]? = some x ∧ (x.toNat = 0 ∨ x.toNat = pgN r 8) ∧
      pageFlags (bytesAt X (4096 * r) L) = x.toNat := by
  obtain ⟨x, hx, h⟩ := zi_pg X hzi r hr 8 (by omega) (by omega)
  refine ⟨x, hx, h, flags_read X _ x hx ?_ L hL⟩
  exact zi_pg0 X hzi r hr 9 (by omega) (by omega) (pgN_zero r 9 (by omega) (by omega))

/-- The id of page `r` of zero-or-`init` bytes: its byte 0. -/
theorem zi_id (X : List w8) (hzi : ZI X) (r : Nat) (hr : r = 2 ∨ r = 3)
    (hb : 4096 * r + 16 ≤ X.length) (L : Nat) (hL : 16 ≤ L) :
    ∃ x, X[4096 * r]? = some x ∧ pageId (bytesAt X (4096 * r) L) = x.toNat := by
  obtain ⟨x, hx, -⟩ := zi_pg X hzi r hr 0 (by omega) (by omega)
  refine ⟨x, hx, id_read X _ x hx (fun k hk1 hk2 => ?_) L hL⟩
  exact zi_pg0 X hzi r hr k (by omega) (by omega) (pgN_zero r k (by omega) (by omega))

/-- **Pages 2 and 3 of zero-or-`init` bytes are `init`'s** once their id and flag bytes are nonzero. -/
theorem zi_pages (X : List w8) (hzi : ZI X) (hl : X.length = 16384)
    (hnz : ∀ r j x, (r = 2 ∨ r = 3) → (j = 0 ∨ j = 8) → X[4096 * r + j]? = some x → x ≠ 0) :
    ∀ b, 8192 ≤ b → b < 16384 → X[b]? = some (initByte b) := by
  intro b hb1 hb2
  obtain ⟨r, j, hr, hj, rfl⟩ : ∃ r j, (r = 2 ∨ r = 3) ∧ j < 4096 ∧ b = 4096 * r + j :=
    ⟨b / 4096, b % 4096, by omega, by omega, by omega⟩
  have hbl : 4096 * r + j < X.length := by omega
  obtain ⟨x, hx, -⟩ := zi_pg X hzi r hr j hj hbl
  rw [hx]
  rcases hzi _ _ hx with h | h
  · subst h
    by_cases hj8 : j = 0 ∨ j = 8
    · exact absurd rfl (hnz r j 0 hr hj8 hx)
    · have := initByte_pg r hr j hj
      rw [pgN_zero r j (by omega) (by omega)] at this
      rw [w8_eq_of_toNat (x := initByte _) (y := 0) this]
  · rw [h]

/-! ## The tree of `initC` -/

theorem treePages_emptyLeaf3 (Y : List w8) (hY : filePage Y 3 = emptyPg 3 (W16 2)) (id : Nat) :
    treePages (filePages Y 4) 3 !! id = if id = 3 then some (emptyPg 3 (W16 2)) else none := by
  have h3 : filePages Y 4 !! 3 = some (emptyPg 3 (W16 2)) := by
    rw [filePages_lookup, if_pos (by omega), hY]
  rw [treePages_lookup]
  by_cases hid : id = 3
  · subst hid
    rw [if_pos (treeHas.root 3 _ h3), if_pos rfl, h3]
  · rw [if_neg hid, if_neg]
    intro hh
    exact hid (treeHas_emptyLeaf _ 3 _ h3 (by rw [emptyPg_flags]; rfl) (emptyPg_count _ _) id hh)

theorem metaOk_of_slots (C C' : CommitSt) (h : C.metaOk) (hl0 : C'.m0.length = 4096)
    (hl1 : C'.m1.length = 4096) (ht0 : metaTailZero C'.m0) (ht1 : metaTailZero C'.m1)
    (h0 : metaOf C'.m0 = metaOf C.m0) (h1 : metaOf C'.m1 = metaOf C.m1) (htx : C'.txid = C.txid)
    (hr : C'.root = C.root) (hh : C'.hwm = C.hwm) (hf : C'.flpg = C.flpg) : C'.metaOk := by
  have hs : ∀ i, metaOf (C'.slot i) = metaOf (C.slot i) := by
    intro i; unfold CommitSt.slot; split
    · exact h0
    · exact h1
  obtain ⟨-, -, h3, -, -, h6, h7, h8⟩ := h
  unfold CommitSt.metaOk CommitSt.isMeta at *
  rw [hs, hs, htx, hr, hh, hf]
  exact ⟨hl0, hl1, fun i => by rw [hs]; exact h3 i, ht0, ht1, h6, h7, h8⟩

end InitRedo

open InitRedo

/-- (P1) An opened file whose bytes `initPartial` accepts is four pages, pages 2 and 3 `init`'s. -/
theorem openOK_initPartial_pages (C : CommitSt) (D : Data) (m : Fs.OsMeta) (xs : List Fs.ByteG)
    (h : openOK C D m xs) (hl : xs.length = m.size) (hp : initPartial (xs.map Prod.fst)) :
    m.size = 16384 ∧ ∀ b, 8192 ≤ b → b < 16384 → (xs.map Prod.fst)[b]? = some (initByte b) := by
  obtain ⟨hI, hM, hT, hF, hH, -, -, -⟩ := h
  have hXl : (xs.map Prod.fst).length = m.size := by rw [List.length_map, hl]
  generalize xs.map Prod.fst = X at hXl hI hF hp ⊢
  have hzi : ZI X := zi_of_initPartial hp
  have hle : X.length ≤ 16384 := hp.1
  obtain ⟨hr2, hrh⟩ := treeOK_root_open C hT
  have hrh' : (C.root + 1) * 4096 ≤ C.hwm * 4096 := Nat.mul_le_mul_right _ hrh
  obtain ⟨⟨hwf, -⟩, -⟩ := hT
  cases hwf with
  | page _ pg _ _ hlk hid _ hptw =>
  have hlk' := Spill.treePages_le _ _ _ _ (hI.2.2 ▸ hlk)
  rw [filePages_lookup, if_pos hrh] at hlk'
  have hpg : pg = filePage X C.root := (Option.some.inj hlk').symm
  subst hpg
  have hfl : pageFlags (filePage X C.root) = 1 ∨ pageFlags (filePage X C.root) = 2 := by
    cases hptw with
    | leaf _ _ hfl _ _ => exact .inr hfl
    | branch _ _ hfl _ _ => exact .inl hfl
  have hrt : C.root = 2 ∨ C.root = 3 := by omega
  -- the root's flag byte
  obtain ⟨x8, hx8, hx8v, hfx⟩ := zi_flags X hzi C.root hrt (by omega)
    ((1 + pageOverflow (bytesAt X (4096 * C.root) 4096)) * 4096) (by omega)
  have hfx' : pageFlags (filePage X C.root) = x8.toNat := hfx
  have hr3 : C.root = 3 := by
    rcases hrt with h2 | h3
    · exfalso
      have hp8 : pgN C.root 8 = 16 := by rw [h2]; rfl
      rw [hp8] at hx8v
      rcases hfl with h | h <;> rcases hx8v with h' | h' <;> omega
    · exact h3
  have hhwm : C.hwm = 4 := by
    have h1 : C.hwm * 4096 ≤ 4 * 4096 := Nat.le_trans hH (hXl ▸ hle)
    have h2 : C.hwm ≤ 4 := Nat.le_of_mul_le_mul_right h1 (by decide)
    have h3 : 3 < C.hwm := by rw [← hr3]; exact hrh
    exact Nat.le_antisymm h2 h3
  have hx8' : X[4096 * 3 + 8]? = some x8 := by rw [← hr3]; exact hx8
  have hf3 : pageFlags (filePage X 3) = x8.toNat := by rw [← hr3]; exact hfx'
  have hfl3 : pageFlags (filePage X 3) = 1 ∨ pageFlags (filePage X 3) = 2 := by rw [← hr3]; exact hfl
  have hsz : m.size = 16384 := by
    have a : m.size ≤ 16384 := hXl ▸ hle
    have b : 4 * 4096 ≤ m.size := by rw [← hhwm]; exact hH
    exact Nat.le_antisymm a b
  have hXl' : X.length = 16384 := hXl.trans hsz
  refine ⟨hsz, ?_⟩
  -- page 3: its id and flag bytes
  have hnz3 : ∀ j x, (j = 0 ∨ j = 8) → X[4096 * 3 + j]? = some x → x ≠ 0 := by
    intro j x hj hx hx0
    subst hx0
    rcases hj with rfl | rfl
    · obtain ⟨x0, hx0, hidx⟩ := zi_id X hzi 3 (by omega) (by omega)
        ((1 + pageOverflow (bytesAt X (4096 * 3) 4096)) * 4096) (by omega)
      have hid' : pageId (filePage X 3) = 3 := hr3 ▸ hid
      have e : pageId (filePage X 3) = x0.toNat := hidx
      rw [Nat.add_zero] at hx
      rw [hx] at hx0
      cases hx0
      rw [e] at hid'
      simp at hid'
    · rw [hx] at hx8'
      cases hx8'
      rw [hf3] at hfl3
      simp at hfl3
  -- the freelist page: page 2
  obtain ⟨-, -, -, -, -, -, hisM, -⟩ := hM
  have hi2 := Nat.mod_lt C.txid (show 0 < 2 by decide)
  have hslot : C.slot C.txid = bytesAt X (4096 * (C.txid % 2)) 4096 := by
    unfold CommitSt.slot
    rcases Nat.mod_two_eq_zero_or_one C.txid with h | h <;> simp only [h] <;> simp [hI.1, hI.2.1]
  have hfp : C.flpg = some 2 := by
    rw [← hisM.2.2.2, hslot]
    have hfr := metaOf_freelist (bytesAt X (4096 * (C.txid % 2)) 4096)
    rw [bytesAt_bytesAt _ _ _ _ _ (by omega)] at hfr
    have hz : ∀ k, 1 ≤ k → k < 8 → X[4096 * (C.txid % 2) + 48 + k]? = some 0 := by
      intro k hk1 hk2
      obtain ⟨x, hx⟩ : ∃ x, X[4096 * (C.txid % 2) + 48 + k]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [hx]
      rcases hzi _ _ hx with h | h
      · rw [h]
      · have hm := initByte_meta (C.txid % 2) hi2 (32 + k) (by omega)
        rw [show 4096 * (C.txid % 2) + 16 + (32 + k) = 4096 * (C.txid % 2) + 48 + k by omega] at hm
        have hm0 : metaN (C.txid % 2) (32 + k) = 0 := by
          unfold metaN
          rcases Nat.mod_two_eq_zero_or_one C.txid with h' | h' <;> rw [h'] <;>
            rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [h, w8_eq_of_toNat (y := 0) (hm.trans hm0)]
    obtain ⟨x, hx⟩ : ∃ x, X[4096 * (C.txid % 2) + 48]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hxv : x.toNat = 0 ∨ x.toNat = 2 := by
      rcases hzi _ _ hx with h | h
      · left; rw [h]; rfl
      · right
        have hm := initByte_meta (C.txid % 2) hi2 32 (by omega)
        rw [show 4096 * (C.txid % 2) + 16 + 32 = 4096 * (C.txid % 2) + 48 by omega] at hm
        rw [h, hm]
        unfold metaN
        rcases Nat.mod_two_eq_zero_or_one C.txid with h' | h' <;> rw [h'] <;> rfl
    have hb8 : bytesAt X (4096 * (C.txid % 2) + 48) 8 = [x, 0, 0, 0, 0, 0, 0, 0] := by
      apply bytesAt_eq_of X _ 8 _ rfl
      intro j hj
      rcases (show j = 0 ∨ (1 ≤ j ∧ j < 8) by omega) with rfl | hj'
      · exact hx
      · rw [hz j hj'.1 hj'.2]
        rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hb8] at hfr
    have hfn : (metaOf (bytesAt X (4096 * (C.txid % 2)) 4096)).freelist'.toNat = x.toNat := by
      rw [hfr, BitVec.toNat_ofNat]
      have hz0 : BitVec.toNat (0 : w8) = 0 := rfl
      simp only [bytesNat, hz0]
      have := x.isLt
      omega
    have hflf : metaFlpg (metaOf (bytesAt X (4096 * (C.txid % 2)) 4096)) = some x.toNat := by
      unfold metaFlpg
      rw [hfn, if_neg (by unfold pgidNoFreelist; have := x.isLt; omega)]
    rw [hflf]
    have hF' := hF x.toNat (by rw [← hisM.2.2.2, hslot, hflf])
    have h2 := hF'.1
    congr 1
    omega
  obtain ⟨-, -, hflag, -, -, -, -, -, hid2⟩ := hF 2 hfp
  have hnz2 : ∀ j x, (j = 0 ∨ j = 8) → X[4096 * 2 + j]? = some x → x ≠ 0 := by
    intro j x hj hx hx0
    subst hx0
    rcases hj with rfl | rfl
    · obtain ⟨x0, hx0, hidx⟩ := zi_id X hzi 2 (by omega) (by omega)
        ((1 + pageOverflow (bytesAt X (4096 * 2) 4096)) * 4096) (by omega)
      have e : pageId (filePage X 2) = x0.toNat := hidx
      rw [Nat.add_zero] at hx
      rw [hx] at hx0
      cases hx0
      rw [e] at hid2
      simp at hid2
    · obtain ⟨y, hy, -, hfy⟩ := zi_flags X hzi 2 (by omega) (by omega)
        ((1 + pageOverflow (bytesAt X (4096 * 2) 4096)) * 4096) (by omega)
      have e : pageFlags (filePage X 2) = y.toNat := hfy
      rw [hx] at hy
      cases hy
      rw [e] at hflag
      simp [freelistPageFlag] at hflag
  refine zi_pages X hzi hXl' fun r j x hr hj hx => ?_
  rcases hr with rfl | rfl
  · exact hnz2 j x hj hx
  · exact hnz3 j x hj hx

/-- (P3) The init facts of a settled durable file of at most four pages. -/
theorem bCsOk_initA_dur [ExtSemantics fsExt] (m : Fs.OsMeta) (bs : List w8) (hsz : m.size = bs.length)
    (hlo : m.lo = bs.length) (hhi : m.hi = bs.length) (hle : bs.length ≤ 16384)
    (hb : ∀ k x, bs[k]? = some x → x = 0 ∨ x = initByte k)
    (hpc : ∀ k, bs.length ≤ k → k < 16384 → ∃ c, m.pc k = some c ∧ ∀ q ∈ c, q.1 = 0 ∨ q.1 = initByte k)
    (hord : (∀ k < 8192, (∀ x, bs[k]? = some x → x = 0) ∧
          (bs.length ≤ k → ∀ c, m.pc k = some c → ∀ q ∈ c, q.1 = 0)) ∨
        (bs.length = 16384 ∧ ∀ k, 8192 ≤ k → k < 16384 → bs[k]? = some (initByte k))) :
    bCsOk initA ⟨m, bs.map durB, 0, 0, .idle⟩ := by
  intro _
  refine (bDur_init_iff initA_phase).2 ⟨⟨by rw [List.length_map, hsz], trivial, by
    show m.lo ≤ m.size; omega, by show m.size ≤ m.hi; omega⟩, ?_⟩
  have hlt : ∀ k (hk : k < bs.length),
      crashCands ⟨m, bs.map durB, 0, 0, .idle⟩ k = some [(bs[k], 0)] := by
    intro k hk
    rw [crashCands_lt _ rfl k (by show k < m.size; omega), List.getElem?_map,
      List.getElem?_eq_getElem hk]
    rfl
  have hge : ∀ k, bs.length ≤ k → crashCands ⟨m, bs.map durB, 0, 0, .idle⟩ k = m.pc k := by
    intro k hk
    show baseCands ⟨m, bs.map durB, 0, 0, .idle⟩ k = _
    unfold baseCands
    rw [if_neg (by show ¬ k < m.size; omega)]
  refine ⟨fun k hk => ?_, fun k x hx => ?_, by show m.hi ≤ 16384; omega, ?_⟩
  · by_cases hkl : k < bs.length
    · refine ⟨_, hlt k hkl, fun q hq => ?_⟩
      simp only [List.mem_singleton] at hq
      subst hq
      exact hb k _ (List.getElem?_eq_getElem hkl)
    · rw [hge k (by omega)]
      exact hpc k (by omega) hk
  · rw [List.getElem?_map] at hx
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact hb k y hy
  · rcases hord with hl | ⟨hlen, hr⟩
    · left
      intro k hk c hc q hq
      by_cases hkl : k < bs.length
      · rw [hlt k hkl] at hc
        cases hc
        simp only [List.mem_singleton] at hq
        subst hq
        exact (hl k hk).1 _ (List.getElem?_eq_getElem hkl)
      · rw [hge k (by omega)] at hc
        exact (hl k hk).2 (by omega) c hc q hq
    · right
      refine ⟨by show 16384 ≤ m.lo; omega, fun k hk1 hk2 => ⟨_, hlt k (by omega), fun q hq => ?_⟩⟩
      simp only [List.mem_singleton] at hq
      subst hq
      have := hr k hk1 hk2
      rw [List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this

/-- (P2) A partly initialized durable file (`fileInitC`'s facts) that `needsInit` keeps is `init`'s
database: both metas validate, so (the init ordering) it is four pages with pages 2 and 3 `init`'s,
and (`initMv_mix`) its meta bytes are `init`'s; its headers may be torn, so its committed state is
`initC` with the file's two slots. -/
theorem fileInit_openOK (m : Fs.OsMeta) (bs : List w8) (hsz : m.size = bs.length) (hle : bs.length ≤ 16384)
    (hb : ∀ k x, bs[k]? = some x → x = 0 ∨ x = initByte k)
    (hord : (∀ k < 8192, (∀ x, bs[k]? = some x → x = 0) ∧
          (bs.length ≤ k → ∀ c, m.pc k = some c → ∀ q ∈ c, q.1 = 0)) ∨
        (bs.length = 16384 ∧ ∀ k, 8192 ≤ k → k < 16384 → bs[k]? = some (initByte k)))
    (hni : ¬ initRedo bs) :
    bs.length = 16384 ∧ ∃ C : CommitSt, openOK C ∅ m (bs.map durB) ∧ C.txid = initC.txid := by
  have hzi : ZI bs := hb
  have hip : initPartial bs := initPartial_of_zi hle hzi
  have hv : ∀ i < 2, i < bs.length / 4096 ∧ metaValid (metaOf (bytesAt bs (4096 * i) 4096)) := by
    intro i hi
    exact Classical.byContradiction fun hc => hni (Or.inr ⟨hip, i, hi, hc⟩)
  have h8 : 8192 ≤ bs.length := by have := (hv 1 (by omega)).1; omega
  -- the init ordering's second case: slot 0's meta validates, so its bytes are not all zero
  obtain ⟨hlen, hpg⟩ : bs.length = 16384 ∧ ∀ k, 8192 ≤ k → k < 16384 → bs[k]? = some (initByte k) := by
    rcases hord with hl | hr
    · exfalso
      apply not_metaValid_zero (bytesAt bs (4096 * 0) 4096) _ (hv 0 (by omega)).2
      rw [bytesAt_bytesAt _ _ _ _ _ (by omega)]
      apply bytesAt_eq_of _ _ _ _ List.length_replicate
      intro j hj
      rw [List.getElem?_replicate, if_pos hj]
      obtain ⟨x, hx⟩ : ∃ x, bs[4096 * 0 + 16 + j]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [hx, (hl _ (by omega)).1 x hx]
      rfl
    · exact hr
  refine ⟨hlen, ?_⟩
  -- the meta bytes are `init`'s
  have hmo : ∀ i < 2, metaOf (bytesAt bs (4096 * i) 4096) = metaSummed (initMv i) := by
    intro i hi
    have hval := (hv i hi).2
    have he : bytesAt (bytesAt bs (4096 * i) 4096) 16 64 = bytesAt bs (4096 * i + 16) 64 :=
      bytesAt_bytesAt _ _ _ _ _ (by omega)
    have hmix := initMv_mix i hi (bytesAt bs (4096 * i + 16) 64)
      (by unfold bytesAt; simp only [List.length_take, List.length_drop]; omega)
      (fun j hj => by
        rw [bytesAt_getElem? _ _ _ _ hj]
        obtain ⟨x, hx⟩ : ∃ x, bs[4096 * i + 16 + j]? = some x :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        rw [hx]
        rcases hzi _ _ hx with h | h
        · left; rw [h]
        · right
          rw [← initImg_meta i hi j hj, initImg_getElem _ (by omega), h])
      (by unfold metaOf at hval; rw [he] at hval; exact hval)
    unfold metaOf
    rw [he, hmix, ByteEncoding.decode_encode]
  have htl : ∀ i < 2, metaTailZero (bytesAt bs (4096 * i) 4096) := by
    intro i hi
    apply metaTailsZero_slot bs _ i hi
    intro j hj k hk1 hk2 v hv
    rcases hzi _ _ hv with h | h
    · exact h
    · rw [h, initByte_tail j hj k hk1 hk2]
  have hl4 : ∀ i < 2, (bytesAt bs (4096 * i) 4096).length = 4096 := by
    intro i hi
    unfold bytesAt; simp only [List.length_take, List.length_drop]; omega
  -- pages 2 and 3 are `init`'s
  have hfp : ∀ k, k = 2 ∨ k = 3 → filePage bs k = filePage initImg k := by
    intro k hk
    have ho : pageOverflow (bytesAt initImg (4096 * k) 4096) = 0 := by
      rw [← cr_filePage_overflow]
      rcases hk with rfl | rfl
      · rw [initImg_page2, emptyPg_overflow]
      · rw [initImg_page3, emptyPg_overflow]
    refine filePage_congr initImg bs k 4096 (by rw [ho]; omega) (by rw [initImg_length]; omega)
      (by omega) fun b hb1 hb2 => ?_
    rw [hpg b (by omega) (by omega), initImg_getElem b (by omega)]
  have hfp2 : filePage bs 2 = filePage initImg 2 := hfp 2 (.inl rfl)
  have hfp3 : filePage bs 3 = emptyPg 3 (W16 2) := by rw [hfp 3 (.inr rfl), initImg_page3]
  have htp : treePages (filePages bs 4) 3 = treePages (filePages initImg 4) 3 := by
    apply GMap.map_eq
    intro id
    rw [treePages_emptyLeaf3 bs hfp3, treePages_emptyLeaf3 initImg initImg_page3]
  have hxf : (bs.map durB).map Prod.fst = bs := by simp [List.map_map, Function.comp_def]
  refine ⟨{ initC with m0 := bytesAt bs 0 4096, m1 := bytesAt bs 4096 4096 }, ?_, rfl⟩
  unfold openOK
  rw [hxf]
  refine ⟨⟨rfl, rfl, htp.symm⟩, ?_, initC_treeOK, ?_, ?_, ?_, ?_, initC_treeData⟩
  · refine metaOk_of_slots initC _ initC_metaOk (hl4 0 (by omega)) (hl4 1 (by omega))
      (htl 0 (by omega)) (htl 1 (by omega)) ?_ ?_ rfl rfl rfl rfl
    · show metaOf (bytesAt bs (4096 * 0) 4096) = metaOf (metaBuf (initMv 0))
      rw [hmo 0 (by omega), metaOf_metaBuf]
    · show metaOf (bytesAt bs (4096 * 1) 4096) = metaOf (metaBuf (initMv 1))
      rw [hmo 1 (by omega), metaOf_metaBuf]
  · intro f hf
    have hf2 : f = 2 := by
      have : (some 2 : Option Nat) = some f := hf
      exact (Option.some.inj this).symm
    subst hf2
    have := initC_flFileOK 2 rfl
    rw [hfp2]
    exact this
  · show 4 * 4096 ≤ m.size; omega
  · show 1 ≤ 1; omega
  · show 1 < 2 ^ 63; omega

end

end bbolt
end EtcdGrove
end Perennial
