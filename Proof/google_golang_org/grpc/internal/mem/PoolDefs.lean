/-
grpc's `internal/mem` buffer pools (grpc-mem, 2026-12-03, #81 K-a): what a pool serves (`isPoolUpTo`:
`Get(n)` for `n` up to a bound, `Put` of any owned buffer) and the state of each pool type the default
pool is built of: a `sizedBufferPool` (`isSizedPool`), a `SimpleBufferPool` (`isSimplePool`) and the
`BinaryTieredBufferPool` over them (`isBinaryTiered`, with the invariant of its two exponent maps).
-/
module

public import GeneratedProof.google_golang_org.grpc.internal.mem
public import Perennial.Proof.sync.PoolDefs
public import Perennial.Spec.math.bits.Len

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- An owned `*[]byte` of length `n`: the pointer, the slice's elements and its whole capacity
(what a pool's `Get` returns and its `Put` takes). -/
def grpc.internal.mem.ownBuf (d : Loc) (n : Nat) : IProp GF :=
  iprop(∃ (sl : GoSlice) (bs : List w8),
    d ↦ sl ∗ sl ↦* bs ∗ ownSliceCap w8 sl (DFrac.own 1) ∗ ⌜bs.length = n⌝)

/-- **`p` is a buffer pool serving sizes up to `m`** (persistent): `Get(n)`, for `0 ≤ n ≤ m`, returns
a fresh `*[]byte` of length `n` with its whole capacity owned (contents unspecified); `Put` takes any
such pointer back, whatever its slice's length and capacity. Any number of threads may call both. -/
def grpc.internal.mem.isPoolUpTo (p : GoInterfaceOk) (m : Int) : IProp GF :=
  iprop(
    □ (∀ (n : w64), ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ m⌝ -∗
      {{ True }} (App (Val #(methods p.ty go!"Get" p.v)) (Val #n))
      {{ (d : Loc), RET #d; grpc.internal.mem.ownBuf d (sint.nat n) }}) ∗
    □ (∀ (d : Loc) (k : Nat),
      {{ grpc.internal.mem.ownBuf d k }}
        (App (Val #(methods p.ty go!"Put" p.v)) (Val #d))
      {{ RET #(); True }}))

instance grpc.internal.mem.isPoolUpTo_persistent (p : GoInterfaceOk) (m : Int) :
    Persistent (grpc.internal.mem.isPoolUpTo (GF := GF) p m) := by
  unfold grpc.internal.mem.isPoolUpTo; infer_instance

/-- A pool serving sizes up to `m` serves those up to any `m' ≤ m`. -/
theorem grpc.internal.mem.isPoolUpTo_mono (p : GoInterfaceOk) (m m' : Int) (h : m' ≤ m) :
    grpc.internal.mem.isPoolUpTo (GF := GF) p m ⊢ grpc.internal.mem.isPoolUpTo p m' := by
  unfold grpc.internal.mem.isPoolUpTo
  iintro ⟨#HG, #HP⟩
  isplitl
  · imodintro
    iintro %n %Hn
    iapply HG
    ipureintro; exact ⟨Hn.1, Int.le_trans Hn.2 h⟩
  · iexact HP

/-- An element of a `sizedBufferPool`'s `sync.Pool`: an owned `*[]byte` of capacity at least the
pool's size (`Put` drops smaller ones), any length. -/
def grpc.internal.mem.sizedElem (size : w64) (x : GoAny) : IProp GF :=
  iprop(∃ (d : Loc) (sl : GoSlice) (bs : List w8),
    ⌜x = interface.mkOk (go.GoType.PointerType (go.GoType.SliceType go.byte)) #d⌝ ∗
    d ↦ sl ∗ sl ↦* bs ∗ ownSliceCap w8 sl (DFrac.own 1) ∗ ⌜sint.Z size ≤ sint.Z sl.cap⌝)

/-- A `*sizedBufferPool` of size `size` (persistent): its fields, read-only, and its `sync.Pool`
(whose `New` is `nil`) of buffers of capacity at least `size`. -/
def grpc.internal.mem.isSizedPool (l : Loc) (size : w64) : IProp GF :=
  iprop(∃ (z : Bool),
    l.[google_golang_org.grpc.internal.mem.sizedBufferPool, go!"defaultSize"] ↦□ size ∗
    l.[google_golang_org.grpc.internal.mem.sizedBufferPool, go!"shouldZero"] ↦□ z ∗
    isPkgInit (PROP := IProp GF) pkg_id.sync ∗
    sync.isPool (l.[google_golang_org.grpc.internal.mem.sizedBufferPool, go!"pool"]) func.nil iprop(True)
      (grpc.internal.mem.sizedElem size))

instance grpc.internal.mem.isSizedPool_persistent (l : Loc) (size : w64) :
    Persistent (grpc.internal.mem.isSizedPool (GF := GF) l size) := by
  unfold grpc.internal.mem.isSizedPool; infer_instance

/-- An element of a `SimpleBufferPool`'s `sync.Pool`: an owned `*[]byte`. -/
def grpc.internal.mem.simpleElem (x : GoAny) : IProp GF :=
  iprop(∃ (d : Loc) (sl : GoSlice) (bs : List w8),
    ⌜x = interface.mkOk (go.GoType.PointerType (go.GoType.SliceType go.byte)) #d⌝ ∗
    d ↦ sl ∗ sl ↦* bs ∗ ownSliceCap w8 sl (DFrac.own 1))

/-- A `*SimpleBufferPool` (persistent): its field `shouldZero`, read-only, and its `sync.Pool` (whose
`New` is `nil`) of owned buffers. -/
def grpc.internal.mem.isSimplePool (l : Loc) : IProp GF :=
  iprop(∃ (z : Bool),
    l.[google_golang_org.grpc.internal.mem.SimpleBufferPool, go!"shouldZero"] ↦□ z ∗
    isPkgInit (PROP := IProp GF) pkg_id.sync ∗
    sync.isPool (l.[google_golang_org.grpc.internal.mem.SimpleBufferPool, go!"pool"]) func.nil iprop(True)
      grpc.internal.mem.simpleElem)

instance grpc.internal.mem.isSimplePool_persistent (l : Loc) :
    Persistent (grpc.internal.mem.isSimplePool (GF := GF) l) := by
  unfold grpc.internal.mem.isSimplePool; infer_instance

/-- The largest size the fallback pool serves: `SimpleBufferPool.Get` rounds the size up to a page,
`(size + 4095) &^ 4095`, which must not wrap. -/
abbrev grpc.internal.mem.fallbackMax : Int := 2 ^ 63 - 4096

/-- **The exponent maps of a `BinaryTieredBufferPool`** whose sized pools have the sizes `ts`, its
`maxPoolCap` being `mt`: both maps have 63 entries (`uintSize - 2 + 1`); an entry of the
next-largest map (`Get`) is `-1`, and then every size is below half of `2^e`, or the index of a pool
of size at least `2^e`; an entry of the previous-largest map (`Put`) is `-1` or an index; `mt` is
`0` or one of the sizes, and at least all of them. -/
def grpc.internal.mem.tieredMapsOk (u1 u2 : List w64) (ts : List Int) (mt : w64) : Prop :=
  u1.length = 63 ∧ u2.length = 63 ∧
  (∀ e < 63, (sint.Z (u1.getD e 0) = -1 ∧ ∀ t ∈ ts, 2 * t ≤ 2 ^ e) ∨
    (0 ≤ sint.Z (u1.getD e 0) ∧ sint.Z (u1.getD e 0) < ts.length ∧
      2 ^ e ≤ ts.getD (sint.nat (u1.getD e 0)) 0)) ∧
  (∀ e < 63, sint.Z (u2.getD e 0) = -1 ∨
    (0 ≤ sint.Z (u2.getD e 0) ∧ sint.Z (u2.getD e 0) < ts.length)) ∧
  (∀ t ∈ ts, t ≤ sint.Z mt) ∧ (sint.Z mt = 0 ∨ sint.Z mt ∈ ts) ∧ 0 ≤ sint.Z mt ∧ sint.Z mt ≤ 2 ^ 62

/-- A sized pool of a `BinaryTieredBufferPool`: an interface holding a pool serving up to `t`. -/
def grpc.internal.mem.isTier (p : GoInterface) (t : Int) : IProp GF :=
  iprop(∃ pi : GoInterfaceOk, ⌜p = GoInterface.ok pi⌝ ∗ grpc.internal.mem.isPoolUpTo pi t)

instance grpc.internal.mem.isTier_persistent (p : GoInterface) (t : Int) :
    Persistent (grpc.internal.mem.isTier (GF := GF) p t) := by
  unfold grpc.internal.mem.isTier; infer_instance

/-- **A `*BinaryTieredBufferPool` whose fallback pool serves sizes up to `fm`** (persistent): its fields,
read-only; its two exponent maps and its sized pools (each serving up to its size), read-only, with
`tieredMapsOk`; its fallback pool, serving up to `fm` (`fallbackMax` for the `SimpleBufferPool` of
`NewBinaryTieredBufferPool`, once its `Get` is proved: `SimpleBufferPool__Get`); and `math/bits`
initialized (`poolForGet`/`poolForPut` call `bits.Len`). -/
def grpc.internal.mem.isBinaryTiered (l : Loc) (fm : Int) : IProp GF :=
  iprop(□ ∃ (t1 t2 ps : GoSlice) (fb : GoInterface) (mt : w64) (u1 u2 : List w64)
      (pools : List GoInterface) (ts : List Int),
    l ↦□ ({ exponentToNextLargestPoolMap' := t1, exponentToPreviousLargestPoolMap' := t2,
            sizedPools' := ps, fallbackPool' := fb, maxPoolCap' := mt } :
            google_golang_org.grpc.internal.mem.BinaryTieredBufferPool) ∗
    t1 ↦*□ u1 ∗ t2 ↦*□ u2 ∗ ps ↦*□ pools ∗ ⌜pools.length = ts.length⌝ ∗
    ([∗list] i ↦ p ∈ pools, grpc.internal.mem.isTier p (ts.getD i 0)) ∗
    grpc.internal.mem.isTier fb fm ∗
    isPkgInit (PROP := IProp GF) pkg_id.math.bits ∗
    ⌜grpc.internal.mem.tieredMapsOk u1 u2 ts mt⌝)

instance grpc.internal.mem.isBinaryTiered_persistent (l : Loc) (fm : Int) :
    Persistent (grpc.internal.mem.isBinaryTiered (GF := GF) l fm) := by
  unfold grpc.internal.mem.isBinaryTiered; infer_instance

include sem in
/-- A buffer resliced to `[:n]` within its capacity, after `ownSlice_slice_into_capacity` has moved
the whole capacity into its elements (`b[:cap(b)]`): an owned buffer of length `n` (what a pool's
`Get` returns, `*buf = b[:size]`). -/
theorem grpc.internal.mem.ownBuf_reslice (d : Loc) (sl : GoSlice) (zs : List w8) (n : w64)
    (hn : 0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z sl.cap) :
    d ↦ slice.slice sl w8 (W64 0) n ∗ slice.slice sl w8 (W64 0) sl.cap ↦* zs ∗
      ownSliceCap w8 (slice.slice sl w8 (W64 0) sl.cap) (DFrac.own 1) ⊢
    grpc.internal.mem.ownBuf (GF := GF) d (sint.nat n) := by
  iintro ⟨Hd, Hs, Hc⟩
  ihave %Hl := ownSlice_len _ _ _ $$ Hs
  simp only [slice.slice] at Hl
  icases ownSlice_slice_with_cap (W64 0) n (slice.slice sl w8 (W64 0) sl.cap) zs
    ⟨by word, hn.1, by simp only [slice.slice]; word⟩ $$ [$Hs $Hc] with ⟨-, Hs, Hc⟩
  have e : slice.slice (slice.slice sl w8 (W64 0) sl.cap) w8 (W64 0) n = slice.slice sl w8 (W64 0) n := by
    rw [slice_slice sl (W64 0) sl.cap (W64 0) n ⟨by word, by word⟩]; simp
  rw [e]
  ihave %Hl2 := ownSlice_len _ _ _ $$ Hs
  simp only [slice.slice] at Hl2
  unfold grpc.internal.mem.ownBuf
  iexists _, _
  iframe
  ipureintro; word

/-- `poolForGet(n)`'s lookup, for `1 ≤ n ≤ maxPoolCap`: at `e = bits.Len(n - 1)` (`n - 1 < 2^e`, and
`2^e ≤ 2(n - 1)` unless `n = 1`, where `e = 0`), the next-largest map holds the index of a pool of size
at least `n`: an entry `-1` would put every size, `maxPoolCap` included, at most half of `2^e`, below `n`. -/
theorem grpc.internal.mem.tieredMapsOk_get (u1 u2 : List w64) (ts : List Int) (mt n L : w64)
    (hok : grpc.internal.mem.tieredMapsOk u1 u2 ts mt)
    (hn1 : 1 ≤ sint.Z n) (hnm : sint.Z n ≤ sint.Z mt)
    (hL : uint.Z L ≤ 64 ∧ uint.Z (n - W64 1) < 2 ^ uint.nat L ∧
        (n - W64 1 = 0 ∧ L = 0 ∨ 2 ^ uint.nat L ≤ 2 * uint.Z (n - W64 1))) :
    uint.nat L < 63 ∧ 0 ≤ sint.Z (u1.getD (uint.nat L) 0) ∧
      sint.Z (u1.getD (uint.nat L) 0) < ts.length ∧
      sint.Z n ≤ ts.getD (sint.nat (u1.getD (uint.nat L) 0)) 0 := by
  obtain ⟨-, -, h1, -, -, hmt, -, hmt62⟩ := hok
  have hq : uint.Z (n - W64 1) = sint.Z n - 1 := by word
  rw [hq] at hL
  obtain ⟨-, hlt, hcase⟩ := hL
  generalize he : uint.nat L = e at hlt hcase ⊢
  have he63 : e < 63 := by
    rcases hcase with ⟨_, hL0⟩ | h
    · subst hL0; simp at he; omega
    · rcases Nat.lt_or_ge e 63 with hc | hc
      · exact hc
      exfalso
      have hp : (2:Int) ^ 63 ≤ 2 ^ e := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) hc
        exact_mod_cast this
      have h62 : sint.Z n ≤ 2 ^ 62 := Int.le_trans hnm hmt62
      have e63 : (2:Int) ^ 63 = 9223372036854775808 := rfl
      have e62 : (2:Int) ^ 62 = 4611686018427387904 := rfl
      rw [e63] at hp
      rw [e62] at h62
      generalize (2:Int) ^ e = P at hp h
      omega
  refine ⟨he63, ?_⟩
  rcases h1 e he63 with ⟨-, hall⟩ | ⟨hi0, hi1, hge⟩
  · exfalso
    have hmtin : sint.Z mt ∈ ts := by
      rcases hmt with h | h
      · omega
      · exact h
    have hmt2 := hall _ hmtin
    rcases hcase with ⟨_, hL0⟩ | h
    · subst hL0
      have : e = 0 := by simp at he; omega
      subst this
      simp at hmt2
      omega
    · generalize (2:Int) ^ e = P at hmt2 h hlt
      omega
  · refine ⟨hi0, hi1, ?_⟩
    generalize (2:Int) ^ e = P at hge hlt
    omega

/-! ### `newBinaryTiered`'s loops (pure) -/

/-- After the loop over the exponents: each sized pool's size is a power of two of exponent at
most `62`; an entry `e` of the next-largest map is `-1` (and no size is `2^e`) or the index of the
pool of size `2^e`; an entry of the previous-largest map is `-1` or an index. -/
def grpc.internal.mem.tieredLoopInv (u1 u2 : List w64) (ts : List Int) : Prop :=
  u1.length = 63 ∧ u2.length = 63 ∧
  (∀ t ∈ ts, ∃ x : Nat, x ≤ 62 ∧ t = 2 ^ x) ∧
  (∀ e < 63, (sint.Z (u1.getD e 0) = -1 ∧ ∀ t ∈ ts, t ≠ 2 ^ e) ∨
    (0 ≤ sint.Z (u1.getD e 0) ∧ sint.Z (u1.getD e 0) < ts.length ∧
      ts.getD (sint.nat (u1.getD e 0)) 0 = 2 ^ e)) ∧
  (∀ e < 63, sint.Z (u2.getD e 0) = -1 ∨
    (0 ≤ sint.Z (u2.getD e 0) ∧ sint.Z (u2.getD e 0) < ts.length))

theorem grpc.internal.mem.pow2_inj {a b : Nat} (h : (2 : Int) ^ a = 2 ^ b) : a = b := by
  have h' : (2 : Nat) ^ a = 2 ^ b := by exact_mod_cast h
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · have := Nat.pow_lt_pow_right (a := 2) (by decide) hab; omega
  · exact hab
  · have := Nat.pow_lt_pow_right (a := 2) (by decide) hab; omega

theorem grpc.internal.mem.pow2_lt {a b : Nat} (h : a < b) : 2 * (2 : Int) ^ a ≤ 2 ^ b := by
  have h' : 2 * (2 : Nat) ^ a ≤ 2 ^ b := by
    rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) h
  exact_mod_cast h'

theorem grpc.internal.mem.pow2_mono {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ≤ 2 ^ b := by
  have h' : (2 : Nat) ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h
  exact_mod_cast h'

theorem grpc.internal.mem.tieredLoopInv_init :
    grpc.internal.mem.tieredLoopInv (List.replicate 63 (W64 (-1))) (List.replicate 63 (W64 (-1))) [] := by
  refine ⟨by simp, by simp, by simp, ?_, ?_⟩
  · intro e he; left
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [he]
  · intro e he; left
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [he]

theorem grpc.internal.mem.tieredLoopInv_step (u1 u2 : List w64) (ts : List Int) (x : Nat) (i : w64)
    (h : grpc.internal.mem.tieredLoopInv u1 u2 ts) (hx : x ≤ 62)
    (hi : sint.Z i = ts.length) :
    grpc.internal.mem.tieredLoopInv (u1.set x i) (u2.set x i) (ts ++ [2 ^ x]) := by
  obtain ⟨h1l, h2l, hp, h1, h2⟩ := h
  have hlen : (ts ++ [(2:Int) ^ x]).length = ts.length + 1 := by simp
  refine ⟨by simp [h1l], by simp [h2l], ?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact hp t ht
    · exact ⟨x, hx, by simpa using ht⟩
  · intro e he
    by_cases hex : e = x
    · subst hex
      right
      have hg : (u1.set e i).getD e 0 = i := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
      rw [hg, hlen]
      refine ⟨by omega, by omega, ?_⟩
      have : sint.nat i = ts.length := by
        show (sint.Z i).toNat = ts.length; omega
      rw [this, List.getD_eq_getElem?_getD]; simp
    · have hg : (u1.set x i).getD e 0 = u1.getD e 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hex)]
      rw [hg, hlen]
      rcases h1 e he with ⟨hm, hne⟩ | ⟨ha, hb, hc⟩
      · left
        refine ⟨hm, fun t ht => ?_⟩
        rcases List.mem_append.1 ht with ht | ht
        · exact hne t ht
        · simp at ht; subst ht
          intro heq; exact hex (grpc.internal.mem.pow2_inj heq).symm
      · right
        have hna := Int.toNat_of_nonneg ha
        have hnl : sint.nat (u1.getD e 0) < ts.length := by
          show (sint.Z (u1.getD e 0)).toNat < ts.length; omega
        refine ⟨ha, by omega, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hnl, ← List.getD_eq_getElem?_getD]
        exact hc
  · intro e he
    by_cases hex : e = x
    · subst hex
      right
      have hg : (u2.set e i).getD e 0 = i := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
      rw [hg, hlen]; omega
    · have hg : (u2.set x i).getD e 0 = u2.getD e 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hex)]
      rw [hg, hlen]
      rcases h2 e he with h | h
      · left; exact h
      · right; omega

/-- The backward fill of the next-largest map, at loop index `j` (entries above `j` filled). -/
def grpc.internal.mem.fillInv (u1 : List w64) (ts : List Int) (j : Int) : Prop :=
  u1.length = 63 ∧
  ∀ e < 63, (sint.Z (u1.getD e 0) = -1 ∧
      (if j < e then ∀ t ∈ ts, 2 * t ≤ 2 ^ e else ∀ t ∈ ts, t ≠ 2 ^ e)) ∨
    (0 ≤ sint.Z (u1.getD e 0) ∧ sint.Z (u1.getD e 0) < ts.length ∧
      2 ^ e ≤ ts.getD (sint.nat (u1.getD e 0)) 0)

theorem grpc.internal.mem.fillInv_init (u1 u2 : List w64) (ts : List Int)
    (h : grpc.internal.mem.tieredLoopInv u1 u2 ts) : grpc.internal.mem.fillInv u1 ts 61 := by
  obtain ⟨h1l, -, hp, h1, -⟩ := h
  refine ⟨h1l, fun e he => ?_⟩
  rcases h1 e he with ⟨hm, hne⟩ | ⟨ha, hb, hc⟩
  · left
    refine ⟨hm, ?_⟩
    by_cases h61 : (61 : Int) < e
    · rw [if_pos h61]
      have he62 : e = 62 := by omega
      subst he62
      intro t ht
      obtain ⟨x, hx, rfl⟩ := hp t ht
      have hx61 : x < 62 := by
        rcases Nat.lt_or_ge x 62 with h | h
        · exact h
        · exfalso; exact hne _ ht (by rw [show x = 62 by omega])
      exact grpc.internal.mem.pow2_lt hx61
    · rw [if_neg h61]; exact hne
  · right; exact ⟨ha, hb, by rw [hc]; exact Int.le_refl _⟩

theorem grpc.internal.mem.fillInv_keep (u1 : List w64) (ts : List Int) (j : Int)
    (h : grpc.internal.mem.fillInv u1 ts j) (hj : 0 ≤ j) (hj' : j ≤ 61)
    (hne : sint.Z (u1.getD j.toNat 0) ≠ -1) : grpc.internal.mem.fillInv u1 ts (j - 1) := by
  obtain ⟨hl, h⟩ := h
  refine ⟨hl, fun e he => ?_⟩
  rcases h e he with ⟨hm, hc⟩ | hr
  · left
    refine ⟨hm, ?_⟩
    by_cases hej : (e : Int) = j
    · exfalso; apply hne; rw [show j.toNat = e by omega]; exact hm
    · by_cases hlt : j < e
      · rw [if_pos hlt] at hc; rw [if_pos (by omega)]; exact hc
      · rw [if_neg hlt] at hc; rw [if_neg (by omega)]; exact hc
  · right; exact hr

theorem grpc.internal.mem.fillInv_set (u1 : List w64) (ts : List Int) (j : Int)
    (hp : ∀ t ∈ ts, ∃ x : Nat, x ≤ 62 ∧ t = 2 ^ x)
    (h : grpc.internal.mem.fillInv u1 ts j) (hj : 0 ≤ j) (hj' : j ≤ 61)
    (hm : sint.Z (u1.getD j.toNat 0) = -1) :
    grpc.internal.mem.fillInv (u1.set j.toNat (u1.getD (j.toNat + 1) 0)) ts (j - 1) := by
  obtain ⟨hl, h⟩ := h
  refine ⟨by simp [hl], fun e he => ?_⟩
  by_cases hej : e = j.toNat
  · subst hej
    have hg : (u1.set j.toNat (u1.getD (j.toNat + 1) 0)).getD j.toNat 0 = u1.getD (j.toNat + 1) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
    rw [hg]
    have hj1 : j.toNat + 1 < 63 := by omega
    rcases h (j.toNat + 1) hj1 with ⟨hm1, hc1⟩ | ⟨ha, hb, hc⟩
    · left
      refine ⟨hm1, ?_⟩
      rw [if_pos (by omega)]
      rw [if_pos (by omega)] at hc1
      obtain ⟨-, hc0⟩ := (h j.toNat he).resolve_right (by intro ⟨ha, _⟩; omega)
      rw [if_neg (by omega)] at hc0
      intro t ht
      obtain ⟨x, -, rfl⟩ := hp t ht
      have h1 := hc1 _ ht
      have h2 := hc0 _ ht
      have hx : x < j.toNat + 1 := by
        rcases Nat.lt_or_ge x (j.toNat + 1) with h | h
        · exact h
        · exfalso
          have hm := grpc.internal.mem.pow2_mono h
          have hpos : (0:Int) < 2 ^ x := Int.pow_pos (by decide)
          generalize (2:Int) ^ x = P at hm hpos h1
          generalize (2:Int) ^ (j.toNat + 1) = Q at hm h1
          omega
      have hx' : x < j.toNat := by
        rcases Nat.lt_or_ge x j.toNat with h | h
        · exact h
        · exfalso; exact h2 (by rw [show x = j.toNat by omega])
      exact grpc.internal.mem.pow2_lt hx'
    · right
      refine ⟨ha, hb, Int.le_trans (grpc.internal.mem.pow2_mono (by omega)) hc⟩
  · have hg : (u1.set j.toNat (u1.getD (j.toNat + 1) 0)).getD e 0 = u1.getD e 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hej), ← List.getD_eq_getElem?_getD]
    rw [hg]
    rcases h e he with ⟨hm', hc⟩ | hr
    · left
      refine ⟨hm', ?_⟩
      by_cases hlt : j < e
      · rw [if_pos hlt] at hc; rw [if_pos (by omega)]; exact hc
      · rw [if_neg hlt] at hc; rw [if_neg (by omega)]; exact hc
    · right; exact hr

theorem grpc.internal.mem.fill2_set (u2 : List w64) (n : Nat) (j : Nat) (hj : 1 ≤ j) (hj' : j < u2.length)
    (h : ∀ e < 63, sint.Z (u2.getD e 0) = -1 ∨ (0 ≤ sint.Z (u2.getD e 0) ∧ sint.Z (u2.getD e 0) < n)) :
    ∀ e < 63, sint.Z ((u2.set j (u2.getD (j - 1) 0)).getD e 0) = -1 ∨
      (0 ≤ sint.Z ((u2.set j (u2.getD (j - 1) 0)).getD e 0) ∧
        sint.Z ((u2.set j (u2.getD (j - 1) 0)).getD e 0) < n) := by
  intro e he
  by_cases hej : e = j
  · subst hej
    have hg : (u2.set e (u2.getD (e - 1) 0)).getD e 0 = u2.getD (e - 1) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
    rw [hg]; exact h (e - 1) (by omega)
  · have hg : (u2.set j (u2.getD (j - 1) 0)).getD e 0 = u2.getD e 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hej), ← List.getD_eq_getElem?_getD]
    rw [hg]; exact h e he

/-- `1 << exp` for an exponent at most `62` (`newBinaryTiered`'s `tierSize`). -/
theorem grpc.internal.mem.shl_pow (e : w8) (h : uint.Z e ≤ 62) :
    sint.Z (W64 1 <<< W64 (uint.Z e)) = 2 ^ uint.nat e := by
  have hk : (W64 (uint.Z e)).toNat = uint.nat e := by word
  have hk62 : uint.nat e ≤ 62 := by word
  have hpow : 2 ^ uint.nat e < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hn : (W64 1 <<< W64 (uint.Z e)).toNat = 2 ^ uint.nat e := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hk]
    have : (W64 1).toNat = 1 := rfl
    rw [this, Nat.one_shiftLeft]
    exact Nat.mod_eq_of_lt (by omega)
  show (W64 1 <<< W64 (uint.Z e)).toInt = _
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [hn]; omega), hn]
  push_cast; rfl

/-- A new sized pool appended (`pools = append(pools, f(size))`). -/
theorem grpc.internal.mem.isTier_snoc (ps : List GoInterface) (ts : List Int) (pv : GoInterface) (t : Int)
    (hl : ps.length = ts.length) :
    ([∗list] i ↦ p ∈ ps, grpc.internal.mem.isTier (GF := GF) p (ts.getD i 0)) ∗ grpc.internal.mem.isTier pv t ⊢
      [∗list] i ↦ p ∈ ps ++ [pv], grpc.internal.mem.isTier p ((ts ++ [t]).getD i 0) := by
  have hm : ([∗list] i ↦ p ∈ ps, grpc.internal.mem.isTier (GF := GF) p (ts.getD i 0)) ⊢
      [∗list] i ↦ p ∈ ps, grpc.internal.mem.isTier p ((ts ++ [t]).getD i 0) :=
    BigSepL.bigSepL_mono (fun {k x} hk => by
      have hk' : k < ts.length := by have := (List.getElem?_eq_some_iff.mp hk).1; omega
      have e : (ts ++ [t]).getD k 0 = ts.getD k 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk', ← List.getD_eq_getElem?_getD]
      rw [e])
  iintro ⟨H, Hv⟩
  iapply BigSepL.bigSepL_snoc.2
  isplitl [H]
  · iapply hm $$ H
  · have e : (ts ++ [t]).getD ps.length 0 = t := by
      rw [hl, List.getD_eq_getElem?_getD]; simp
    rw [e]; iexact Hv

end defs

end EtcdGrove
end Perennial
