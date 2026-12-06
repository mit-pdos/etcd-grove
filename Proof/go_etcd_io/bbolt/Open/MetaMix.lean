/-
**A meta page torn by a crash in `init` either fails to validate or is `init`'s** (#88 B7, step C4,
the #88 lead's option (i)): a 64-byte meta each of whose bytes is zero or the byte of `init`'s meta
`metaSummed (initMv i)` at its offset, and which validates (`metaValid`), is `init`'s meta exactly
(`initMv_mix`). `needsInit` keeps a file of at most four pages of zero-or-`init` bytes whose two metas
validate; this is what makes such a file `init`'s image (with the init ordering).

Proved by a computation the kernel checks (`decide +kernel`, no `native_decide`): validation fixes the
magic and the version, and the checksum must be FNV-64a of the first 56 bytes; so it suffices to
enumerate the zero-subsets of the meta's nonzero bytes among the first 56 (`mixes`, at most `2 ^ 10`
of them), compute FNV-64a of each (`fnvN`, over `Nat`, which the kernel computes with GMP), and check
that no subset but the empty one has the right magic and version and a checksum whose bytes are each
zero or `init`'s (`check`). `check_sound` is the soundness of that check, for any 64-byte meta.
-/
module

public import Proof.go_etcd_io.bbolt.Open.InitImage

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace bbolt

open go_etcd_io.bbolt.internal.common

namespace MetaMix

section
variable [GooseExts]

/-! ## The check, over `Nat` -/

/-- FNV-1a 64 from the state `h`, over bytes as `Nat`s (`hash.fnv.fnv64aFrom`'s `toNat`). -/
def fnvN (h : Nat) : List Nat → Nat
  | [] => h
  | c :: cs => fnvN (((h ^^^ c) * 1099511628211) % 18446744073709551616) cs

/-- The number of little-endian bytes (`bytesNat`'s, over `Nat`s). -/
def bytesN : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * bytesN bs

/-- The `w` little-endian bytes of `n` (`natBytes`', over `Nat`s). -/
def natBytesN : Nat → Nat → List Nat
  | 0, _ => []
  | w + 1, n => n % 256 :: natBytesN w (n / 256)

/-- Every list of the length of `xs` whose every element is zero or `xs`'s at its index. -/
def mixes : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs =>
    if x = 0 then (mixes xs).map (0 :: ·) else (mixes xs).map (0 :: ·) ++ (mixes xs).map (x :: ·)

/-- Each element of `l` zero or `c`'s at its index, the lengths equal. -/
def compat : List Nat → List Nat → Bool
  | [], [] => true
  | x :: l, y :: c => (Bool.or (x == 0) (x == y)) && compat l c
  | _, _ => false

/-- The first 56 bytes `d` of a meta could validate with checksum bytes each zero or `cs`'s: the magic,
the version, and FNV-64a of `d`'s bytes each zero or `cs`'s. -/
def ok (d cs : List Nat) : Bool :=
  bytesN (d.take 4) % 4294967296 == 0xED0CDAED &&
    bytesN ((d.drop 4).take 4) % 4294967296 == 2 &&
    compat (natBytesN 8 (fnvN 14695981039346656037 d)) cs

/-- **The check of a meta `M` (64 bytes as `Nat`s)**: its checksum is FNV-64a of its first 56 bytes,
and no zero-subset of those but `M`'s own could validate with checksum bytes each zero or `M`'s. -/
def check (M : List Nat) : Bool :=
  natBytesN 8 (fnvN 14695981039346656037 (M.take 56)) == M.drop 56 &&
    (mixes (M.take 56)).all fun d => Bool.or (d == M.take 56) (!ok d (M.drop 56))

/-! ## Its soundness -/

theorem fnvN_spec (h : w64) (bs : List w8) :
    (hash.fnv.fnv64aFrom h bs).toNat = fnvN h.toNat (bs.map BitVec.toNat) := by
  induction bs generalizing h with
  | nil => rfl
  | cons c cs ih =>
    show (hash.fnv.fnv64aFrom (hash.fnv.fnv64aStep h c) cs).toNat = _
    rw [ih]
    have hp : hash.fnv.fnv64aPrime.toNat = 1099511628211 := by decide
    have hstep : (hash.fnv.fnv64aStep h c).toNat =
        ((h.toNat ^^^ c.toNat) * 1099511628211) % 18446744073709551616 := by
      unfold hash.fnv.fnv64aStep
      rw [BitVec.toNat_mul, BitVec.toNat_xor, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le c.isLt (by decide)), hp]
    rw [hstep]
    rfl

theorem bytesNat_eq (bs : List w8) : bytesNat bs = bytesN (bs.map BitVec.toNat) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [bytesNat, List.map_cons, bytesN, ih]

theorem natBytes_map (w n : Nat) : (natBytes w n).map BitVec.toNat = natBytesN w n := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    simp only [natBytes, List.map_cons, natBytesN, ih, BitVec.toNat_ofNat]

theorem mem_mixes : ∀ (xs ys : List Nat), ys.length = xs.length →
    (∀ j < xs.length, ys[j]? = some 0 ∨ ys[j]? = xs[j]?) → ys ∈ mixes xs
  | [], ys, hl, _ => by rw [List.length_eq_zero_iff.1 hl]; exact List.mem_singleton.2 rfl
  | x :: xs, [], hl, _ => by simp at hl
  | x :: xs, y :: ys, hl, h => by
    have hl' : ys.length = xs.length := by simpa using hl
    have ih := mem_mixes xs ys hl' (fun j hj => by simpa using h (j + 1) (by simp; omega))
    have hy : y = 0 ∨ y = x := by simpa using h 0 (by simp)
    unfold mixes
    split
    · rename_i hx
      have : y = 0 := by rcases hy with hy | hy <;> omega
      subst this
      exact List.mem_map.2 ⟨ys, ih, rfl⟩
    · rcases hy with rfl | rfl
      · exact List.mem_append_left _ (List.mem_map.2 ⟨ys, ih, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.2 ⟨ys, ih, rfl⟩)

theorem compat_of : ∀ (l c : List Nat), l.length = c.length →
    (∀ j < c.length, l[j]? = some 0 ∨ l[j]? = c[j]?) → compat l c = true
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | x :: l, y :: c, hl, h => by
    have hl' : l.length = c.length := by simpa using hl
    have ih := compat_of l c hl' (fun j hj => by simpa using h (j + 1) (by simp; omega))
    have hx : x = 0 ∨ x = y := by simpa using h 0 (by simp)
    simp only [compat, ih, Bool.and_true, Bool.or_eq_true, beq_iff_eq]
    exact hx

/-- A meta's fields, read off its bytes. -/
theorem decode_magic (pg : List w8) :
    (decode pg : Meta).magic' = BitVec.ofNat 32 (bytesNat (pg.take 4)) := rfl

theorem decode_version (pg : List w8) :
    (decode pg : Meta).version' = BitVec.ofNat 32 (bytesNat ((pg.drop 4).take 4)) := rfl

theorem decode_checksum (pg : List w8) :
    (decode pg : Meta).checksum' = BitVec.ofNat 64 (bytesNat (pg.drop 56)) := by
  show BitVec.ofNat 64 (bytesNat ((((((((pg.drop 4).drop 4).drop 4).drop 4).drop 16).drop 8).drop 8).drop 8)) = _
  simp only [List.drop_drop]

theorem map_toNat_inj {l l' : List w8} (h : l.map BitVec.toNat = l'.map BitVec.toNat) : l = l' := by
  have := congrArg (List.map (BitVec.ofNat 8)) h
  simpa [List.map_map, Function.comp_def, BitVec.ofNat_toNat] using this

/-- **The check's soundness**: a 64-byte meta each of whose bytes is zero or `M`'s, and which
validates, is `M`, for a meta `M` that passes `check`. -/
theorem check_sound (M : List w8) (hM : M.length = 64) (hc : check (M.map BitVec.toNat) = true)
    (pg : List w8) (hl : pg.length = 64) (hmix : ∀ j < 64, pg[j]? = some 0 ∨ pg[j]? = M[j]?)
    (hv : metaValid (decode pg : Meta)) : pg = M := by
  generalize hP : pg.map BitVec.toNat = P
  generalize hMN : M.map BitVec.toNat = MN at hc
  have hPl : P.length = 64 := by rw [← hP, List.length_map, hl]
  have hMl : MN.length = 64 := by rw [← hMN, List.length_map, hM]
  have hmixN : ∀ j < 64, P[j]? = some 0 ∨ P[j]? = MN[j]? := by
    intro j hj
    rw [← hP, ← hMN, List.getElem?_map, List.getElem?_map]
    rcases hmix j hj with h | h
    · left; rw [h]; rfl
    · right; rw [h]
  -- the first 56 bytes are a zero-subset of `M`'s
  have hd : P.take 56 ∈ mixes (MN.take 56) := by
    refine mem_mixes _ _ (by simp [hPl, hMl]) fun j hj => ?_
    simp only [List.length_take, hMl] at hj
    rw [List.getElem?_take_of_lt (show j < 56 by omega), List.getElem?_take_of_lt (show j < 56 by omega)]
    exact hmixN j (by omega)
  obtain ⟨h1, h2, h3⟩ := hv
  -- the magic and the version
  have hmg : bytesN ((P.take 56).take 4) % 4294967296 = 0xED0CDAED := by
    rw [decode_magic, BitVec.toNat_ofNat] at h1
    rw [List.take_take, ← hP, ← List.map_take, ← bytesNat_eq]
    exact h1
  have hvs : bytesN (((P.take 56).drop 4).take 4) % 4294967296 = 2 := by
    rw [decode_version, BitVec.toNat_ofNat] at h2
    rw [List.drop_take, List.take_take, ← hP, ← List.map_drop, ← List.map_take, ← bytesNat_eq]
    exact h2
  -- the checksum bytes: FNV-64a of the first 56, as `encode` lays it out
  have hcs : pg.drop 56 = natBytes 8 (fnv64a (pg.take 56)).toNat := by
    have e1 : pg.drop 56 = encode (decode pg : Meta).checksum' := by
      rw [decode_checksum]
      exact (ByteEncoding.encode_decode (V := w64) (pg.drop 56) (by simp [hl])).symm
    rw [e1, h3]
    unfold metaSum
    rw [ByteEncoding.encode_decode pg hl]
    rfl
  have hcsN : P.drop 56 = natBytesN 8 (fnvN 14695981039346656037 (P.take 56)) := by
    rw [← hP, ← List.map_drop, hcs, natBytes_map]
    unfold fnv64a hash.fnv.fnv64a
    rw [fnvN_spec, List.map_take]
    rfl
  have hcp : compat (P.drop 56) (MN.drop 56) = true := by
    refine compat_of _ _ (by simp [hPl, hMl]) fun j hj => ?_
    simp only [List.length_drop, hMl] at hj
    rw [List.getElem?_drop, List.getElem?_drop]
    exact hmixN (56 + j) (by omega)
  have hok : ok (P.take 56) (MN.drop 56) = true := by
    unfold ok
    rw [hmg, hvs, ← hcsN, hcp]
    rfl
  -- the check
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hc
  obtain ⟨hsum, hall⟩ := hc
  have htk : P.take 56 = MN.take 56 := by
    rcases hall _ hd with h | h
    · exact h
    · rw [hok] at h; cases h
  have hdr : P.drop 56 = MN.drop 56 := by rw [hcsN, htk, hsum]
  apply map_toNat_inj
  rw [hP, hMN, ← List.take_append_drop 56 P, ← List.take_append_drop 56 MN, htk, hdr]

/-! ## `init`'s metas pass it -/

/-- `init`'s meta of slot 0, as `Nat`s (`initMvN_eq`). -/
def initMvN0 : List Nat :=
  [237, 218, 12, 237, 2, 0, 0, 0, 0, 16,
    0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 238, 253, 137, 70, 17, 110, 81, 7]

/-- `init`'s meta of slot 1, as `Nat`s (`initMvN_eq`). -/
def initMvN1 : List Nat :=
  [237, 218, 12, 237, 2, 0, 0, 0, 0, 16,
    0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 15, 72, 121, 81, 26, 53, 76, 38]

end

/-- **The kernel's check of `init`'s two metas.** -/
theorem check_initMvN0 : check initMvN0 = true := by decide +kernel

theorem check_initMvN1 : check initMvN1 = true := by decide +kernel

/-- The first 56 bytes of `init`'s metas (before the checksum), as `Nat`s. -/
def initD (i : Nat) : List Nat :=
  [237, 218, 12, 237, 2, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, i, 0, 0, 0, 0, 0, 0, 0]

theorem initMvN0_summed : initD 0 ++ natBytesN 8 (fnvN 14695981039346656037 (initD 0)) = initMvN0 := by
  decide +kernel

theorem initMvN1_summed : initD 1 ++ natBytesN 8 (fnvN 14695981039346656037 (initD 1)) = initMvN1 := by
  decide +kernel

section
variable [GooseExts]

/-- A meta's last 8 bytes are its checksum's. -/
theorem encode_drop56 (m : Meta) : (encode m).drop 56 = encode m.checksum' := by
  show List.drop 56 (encode (m.magic', m.version', m.pageSize', m.flags', m.root', m.freelist',
      m.pgid', m.txid', m.checksum')) = _
  simp only [ByteEncoding.prod_encode, ← List.append_assoc]
  rw [List.drop_left' (by simp)]

theorem encode_summed_take (mv : Meta) : (encode (metaSummed mv)).take 56 = (encode mv).take 56 := by
  have h : ∀ c : w64, (encode { mv with checksum' := c }).take 56 = (encode mv).take 56 := by
    intro c
    show List.take 56 (encode (mv.magic', mv.version', mv.pageSize', mv.flags', mv.root', mv.freelist',
        mv.pgid', mv.txid', c)) = List.take 56 (encode (mv.magic', mv.version', mv.pageSize',
        mv.flags', mv.root', mv.freelist', mv.pgid', mv.txid', mv.checksum'))
    simp only [ByteEncoding.prod_encode, ← List.append_assoc]
    rw [List.take_left' (by simp), List.take_left' (by simp)]
  unfold metaSummed
  exact h _

theorem fnv64aOffset_toNat : hash.fnv.fnv64aOffset.toNat = 14695981039346656037 := by decide

theorem metaSummed_checksum (mv : Meta) : (metaSummed mv).checksum' = metaSum mv := rfl

theorem encode_summed (mv : Meta) :
    (encode (metaSummed mv)).map BitVec.toNat =
      ((encode mv).take 56).map BitVec.toNat ++
        natBytesN 8 (fnvN 14695981039346656037 (((encode mv).take 56).map BitVec.toNat)) := by
  rw [← List.take_append_drop 56 (encode (metaSummed mv)), List.map_append, encode_summed_take,
    encode_drop56, metaSummed_checksum, encode_w64, natBytes_map]
  unfold metaSum fnv64a hash.fnv.fnv64a
  rw [fnvN_spec, fnv64aOffset_toNat]

/-- A meta's bytes are its fields', in order. -/
theorem encode_split (m : Meta) : encode m = encode m.magic' ++ encode m.version' ++
    encode m.pageSize' ++ encode m.flags' ++ encode m.root' ++ encode m.freelist' ++ encode m.pgid' ++
    encode m.txid' ++ encode m.checksum' := by
  show encode (m.magic', m.version', m.pageSize', m.flags', m.root', m.freelist', m.pgid', m.txid',
    m.checksum') = _
  simp only [ByteEncoding.prod_encode, List.append_assoc]

theorem enc_root0 : (encode (initMv 0).root').map BitVec.toNat = [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  with_unfolding_all rfl
theorem enc_root1 : (encode (initMv 1).root').map BitVec.toNat = [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  with_unfolding_all rfl
theorem enc_fl (i : Nat) : (encode (initMv i).freelist').map BitVec.toNat = [2, 0, 0, 0, 0, 0, 0, 0] := by
  with_unfolding_all rfl
theorem enc_pgid (i : Nat) : (encode (initMv i).pgid').map BitVec.toNat = [4, 0, 0, 0, 0, 0, 0, 0] := by
  with_unfolding_all rfl
theorem enc_txid0 : (encode (initMv 0).txid').map BitVec.toNat = [0, 0, 0, 0, 0, 0, 0, 0] := by
  with_unfolding_all rfl
theorem enc_txid1 : (encode (initMv 1).txid').map BitVec.toNat = [1, 0, 0, 0, 0, 0, 0, 0] := by
  with_unfolding_all rfl
theorem enc_magic (i : Nat) : (encode (initMv i).magic').map BitVec.toNat = [237, 218, 12, 237] := by
  rw [show (initMv i).magic' = W32 0xED0CDAED by with_unfolding_all rfl]; rfl
theorem enc_version (i : Nat) : (encode (initMv i).version').map BitVec.toNat = [2, 0, 0, 0] := by
  with_unfolding_all rfl
theorem enc_psize (i : Nat) : (encode (initMv i).pageSize').map BitVec.toNat = [0, 16, 0, 0] := by
  rw [show (initMv i).pageSize' = W32 4096 by with_unfolding_all rfl]; rfl
theorem enc_flags (i : Nat) : (encode (initMv i).flags').map BitVec.toNat = [0, 0, 0, 0] := by
  with_unfolding_all rfl

theorem initD_eq (i : Nat) (hi : i < 2) : ((encode (initMv i)).take 56).map BitVec.toNat = initD i := by
  rw [encode_split, List.take_left' (by simp)]
  simp only [List.map_append]
  rw [enc_magic, enc_version, enc_psize, enc_flags, enc_fl, enc_pgid]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [enc_root0, enc_txid0]; rfl
  · rw [enc_root1, enc_txid1]; rfl

theorem initMvN0_eq : (encode (metaSummed (initMv 0))).map BitVec.toNat = initMvN0 := by
  rw [encode_summed, initD_eq 0 (by omega), initMvN0_summed]

theorem initMvN1_eq : (encode (metaSummed (initMv 1))).map BitVec.toNat = initMvN1 := by
  rw [encode_summed, initD_eq 1 (by omega), initMvN1_summed]

end

end MetaMix

section
variable [GooseExts]

/-- **A validating zero-or-`init` meta is `init`'s** (see the file header): slot `i`'s 64 meta bytes,
each zero or those of `init`'s meta at its offset, validating, are `init`'s meta. -/
theorem initMv_mix (i : Nat) (hi : i < 2) (pg : List w8) (hl : pg.length = 64)
    (hmix : ∀ j < 64, pg[j]? = some 0 ∨ pg[j]? = (encode (metaSummed (initMv i)))[j]?)
    (hv : metaValid (decode pg : Meta)) : pg = encode (metaSummed (initMv i)) := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact MetaMix.check_sound _ (ByteEncoding.encode_length _) (MetaMix.initMvN0_eq ▸ MetaMix.check_initMvN0) pg hl hmix hv
  · exact MetaMix.check_sound _ (ByteEncoding.encode_length _) (MetaMix.initMvN1_eq ▸ MetaMix.check_initMvN1) pg hl hmix hv

end

end bbolt
end EtcdGrove
end Perennial
