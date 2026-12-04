/-
grpc's `mem` buffers (grpc-mem, 2026-12-03, #81 K-a): the vocabulary of `mem`'s specs
(`/shared/tmp/zeldovich-proving-3/grpc/mm/MEM-SPECS.md`, §3-4). A `BufferPool` (`isBufferPool`); one reference
to a `Buffer` holding `bs`, with `k` credits for further `Ref`s (`memBuf`), whose pooled, reference-counted
case (`memRootBuf`) is sealed; and a `BufferSlice` of references (`memSlice`).

`memRootBuf l k bs`: an invariant per incarnation of the `*buffer` at `l` (ghost names `γa`, `γc`) holds, while
the buffer is live, its counter `refs = r ≥ 1`, its fields `origData`, `pool`, the pool's buffer `d ↦ sl ∗
ownSliceCap sl`, and the share `(2^32 - r) / 2^32` of the fields `data`, `rootBuf`, the bytes `sl ↦* bs` and
an "alive" ghost variable `γa`; each reference holds the share `1/2^32` of the same (`memShare`), so the last
`Free` (`refs` from 1 to 0) gets them whole, takes everything out and leaves the invariant dead (`γa` whole).
Credits: the invariant holds `D/2^31` of a ghost variable `γc` with `r + 1 ≤ D`, a reference with `k` credits
`k/2^31` (`creditTok`), so `D ≤ 2^31 - 1 - k` when a reference with `k ≥ 1` credits `Ref`s: `refs + 1` does not
wrap. A fresh buffer has `memRefMax = 2^31 - 2` credits (`D = 2`).
-/
module

public import GeneratedProof.google_golang_org.grpc.mem
public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Proof.google_golang_org.grpc.internal.mem.PoolDefs
public import Perennial.Ghost.GhostVar
public import Perennial.Proof.sync.atomic.Base

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-! ## Fractions -/

/-- `(n + 1) / M`. -/
def grpc.mem.fracN (M : Nat) (hM : 0 < M) (n : Nat) : Qp :=
  ⟨((n : Rat) + 1) / (M : Rat), by
    have h1 : (0 : Rat) < (n : Rat) + 1 := by grind
    have h2 : (0 : Rat) < (M : Rat) := by exact_mod_cast hM
    exact Rat.div_pos h1 h2⟩

theorem grpc.mem.fracN_add (M : Nat) (hM : 0 < M) (a b : Nat) :
    grpc.mem.fracN M hM a + grpc.mem.fracN M hM b = grpc.mem.fracN M hM (a + b + 1) := by
  apply Subtype.ext
  show ((a : Rat) + 1) / (M : Rat) + ((b : Rat) + 1) / (M : Rat) =
    (((a + b + 1 : Nat) : Rat) + 1) / (M : Rat)
  push_cast
  grind

theorem grpc.mem.fracN_full (M : Nat) (hM : 0 < M) : grpc.mem.fracN M hM (M - 1) = 1 := by
  apply Subtype.ext
  show (((M - 1 : Nat) : Rat) + 1) / (M : Rat) = 1
  have : ((M - 1 : Nat) : Rat) + 1 = (M : Rat) := by
    have e : ((M - 1 : Nat) : Rat) + 1 = ((M - 1 + 1 : Nat) : Rat) := by push_cast; rfl
    rw [e, Nat.sub_add_cancel hM]
  rw [this]
  have h2 : (M : Rat) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hM)
  rw [Rat.div_def]; exact Rat.mul_inv_cancel _ h2

theorem grpc.mem.fracN_le (M : Nat) (hM : 0 < M) (a : Nat) (h : (grpc.mem.fracN M hM a).val ≤ 1) :
    a + 1 ≤ M := by
  have h' : ((a : Rat) + 1) / (M : Rat) ≤ 1 := h
  have h2 : (0 : Rat) < (M : Rat) := by exact_mod_cast hM
  have h3 : ((a : Rat) + 1) / (M : Rat) * (M : Rat) = (a : Rat) + 1 :=
    Rat.div_mul_cancel (Rat.ne_of_gt h2)
  have h4 := Rat.mul_le_mul_of_nonneg_right h' (Rat.le_of_lt h2)
  have : (a : Rat) + 1 ≤ (M : Rat) := by
    rw [h3, Rat.one_mul] at h4; exact h4
  exact_mod_cast this

/-- The share of a buffer's fields and bytes: `(n + 1) / 2^32`. -/
abbrev grpc.mem.fracA (n : Nat) : Qp := grpc.mem.fracN (2 ^ 32) (by decide) n
/-- The credits: `(n + 1) / 2^31`. -/
abbrev grpc.mem.fracC (n : Nat) : Qp := grpc.mem.fracN (2 ^ 31) (by decide) n

theorem grpc.mem.fracA_add (a b : Nat) : grpc.mem.fracA a + grpc.mem.fracA b = grpc.mem.fracA (a + b + 1) :=
  grpc.mem.fracN_add _ _ a b
theorem grpc.mem.fracC_add (a b : Nat) : grpc.mem.fracC a + grpc.mem.fracC b = grpc.mem.fracC (a + b + 1) :=
  grpc.mem.fracN_add _ _ a b
theorem grpc.mem.fracA_full : grpc.mem.fracA (2 ^ 32 - 1) = 1 := grpc.mem.fracN_full _ _

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `2^31 - 2`: the references a fresh buffer may still take (`Ref`) over its life. Its reference counter
is an `atomic.Int32` starting at 1, and `Ref` panics when the increment wraps; a counted credit per `Ref`
keeps the counter at most `MaxInt32`. -/
abbrev grpc.mem.memRefMax : Nat := 2 ^ 31 - 2

/-- **`p` is a `BufferPool`** (persistent): `Get(n)`, for `0 ≤ n ≤ 2^63 - 4096`, returns a fresh `*[]byte`
holding a slice of length `n` with its whole capacity owned (contents unspecified); `Put` takes any such
pointer back, whatever its slice's length and capacity (`internal/mem.isPoolUpTo` at `fallbackMax`: the
bound is the fallback pool's page rounding, `(n + 4095) &^ 4095` must not wrap). -/
def grpc.mem.isBufferPool (p : GoInterfaceOk) : IProp GF :=
  grpc.internal.mem.isPoolUpTo p grpc.internal.mem.fallbackMax

instance grpc.mem.isBufferPool_persistent (p : GoInterfaceOk) :
    Persistent (grpc.mem.isBufferPool (GF := GF) p) := by
  unfold grpc.mem.isBufferPool; infer_instance

/-- `isBufferPool` is `mem`'s package fact's `defaultPoolOk` (#81 K-a1, 2026-12-04). -/
theorem grpc.mem.isBufferPool_iff_defaultPoolOk (p : GoInterfaceOk) :
    grpc.mem.isBufferPool (GF := GF) p ⊣⊢
      _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.mem.defaultPoolOk p := by
  unfold grpc.mem.isBufferPool grpc.internal.mem.isPoolUpTo grpc.internal.mem.ownBuf
    _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.mem.defaultPoolOk
  exact .rfl

/-- A reference's (or the invariant's) share `q` of a live `*buffer` at `l` holding `bs` in `sl`. -/
def grpc.mem.memShare (γa : GName) (l : Loc) (sl : GoSlice) (bs : List w8) (q : Qp) : IProp GF :=
  iprop(ghostVar γa q () ∗
    l.[google_golang_org.grpc.mem.buffer, go!"data"] ↦{DFrac.own q} sl ∗
    l.[google_golang_org.grpc.mem.buffer, go!"rootBuf"] ↦{DFrac.own q} l ∗
    sl ↦*{DFrac.own q} bs)

instance grpc.mem.memShare_timeless (γa : GName) (l : Loc) (sl : GoSlice) (bs : List w8) (q : Qp) :
    Timeless (grpc.mem.memShare (GF := GF) γa l sl bs q) := by
  unfold grpc.mem.memShare; infer_instance

theorem grpc.mem.memShare_split (γa : GName) (l : Loc) (sl : GoSlice) (bs : List w8) (q1 q2 : Qp) :
    grpc.mem.memShare (GF := GF) γa l sl bs (q1 + q2) ⊣⊢
      grpc.mem.memShare γa l sl bs q1 ∗ grpc.mem.memShare γa l sl bs q2 := by
  unfold grpc.mem.memShare
  constructor
  · iintro ⟨Hg, Hd, Hr, Hs⟩
    icases ghostVar_split γa () q1 q2 $$ Hg with ⟨Hg1, Hg2⟩
    icases (typedPointsto_frac_add _ _ q1 q2).1 $$ Hd with ⟨Hd1, Hd2⟩
    icases (typedPointsto_frac_add _ _ q1 q2).1 $$ Hr with ⟨Hr1, Hr2⟩
    icases ((ownSlice_fractional sl bs).fractional q1 q2).1 $$ Hs with ⟨Hs1, Hs2⟩
    iframe
  · iintro ⟨⟨Hg1, Hd1, Hr1, Hs1⟩, ⟨Hg2, Hd2, Hr2, Hs2⟩⟩
    isplitl [Hg1 Hg2]
    · icombine Hg1 Hg2 as Hg; iexact Hg
    isplitl [Hd1 Hd2]
    · iapply (typedPointsto_frac_add _ _ q1 q2).2; iframe
    isplitl [Hr1 Hr2]
    · iapply (typedPointsto_frac_add _ _ q1 q2).2; iframe
    · iapply ((ownSlice_fractional sl bs).fractional q1 q2).2; iframe

/-- A reference's credits, `k / 2^31` of `γc` (nothing for none). -/
def grpc.mem.creditTok (γc : GName) : Nat → IProp GF
  | 0 => iprop(True)
  | k + 1 => ghostVar γc (grpc.mem.fracC k) ()

/-- The invariant of an incarnation of the `*buffer` at `l`: live, or dead (`γa` whole). -/
def grpc.mem.memInv (l : Loc) (γa γc : GName) (sl : GoSlice) (bs : List w8) (d : Loc)
    (p : GoInterfaceOk) : IProp GF :=
  iprop((∃ (r D : Nat),
      sync.atomic.ownInt32 (l.[google_golang_org.grpc.mem.buffer, go!"refs"]) (DFrac.own 1) (W32 r) ∗
      ⌜1 ≤ r ∧ r + 1 ≤ D ∧ D ≤ 2 ^ 31⌝ ∗
      ghostVar γc (grpc.mem.fracC (D - 1)) () ∗
      grpc.mem.memShare γa l sl bs (grpc.mem.fracA (2 ^ 32 - r - 1)) ∗
      l.[google_golang_org.grpc.mem.buffer, go!"origData"] ↦ d ∗
      l.[google_golang_org.grpc.mem.buffer, go!"pool"] ↦ GoInterface.ok p ∗
      d ↦ sl ∗ ownSliceCap w8 sl (DFrac.own 1)) ∨
    ghostVar γa 1 ())

/-- `mem`'s buffers' invariants' namespace. -/
def grpc.mem.memN : Namespace := nroot .@ "grpcMemBuf"

def grpc.mem.memRootBufDef (l : Loc) (k : Nat) (bs : List w8) : IProp GF :=
  iprop(∃ (γa γc : GName) (sl : GoSlice) (d : Loc) (p : GoInterfaceOk),
    ⌜l ≠ null⌝ ∗ inv grpc.mem.memN (grpc.mem.memInv l γa γc sl bs d p) ∗
    grpc.mem.memShare γa l sl bs (grpc.mem.fracA 0) ∗ grpc.mem.creditTok γc k ∗
    grpc.mem.isBufferPool p ∗
    isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.mem ∗
    isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
    isPkgInit (PROP := IProp GF) pkg_id.sync)

/-- **One reference to the pooled `*buffer` at `l`, holding `bs`, with `k` credits for further `Ref`s**
(sealed; `BufDefs.lean`'s header says what it holds). -/
@[irreducible] def grpc.mem.memRootBuf (l : Loc) (k : Nat) (bs : List w8) : IProp GF :=
  grpc.mem.memRootBufDef l k bs
theorem grpc.mem.memRootBuf_unseal : @grpc.mem.memRootBuf = @grpc.mem.memRootBufDef := by
  funext; with_unfolding_all rfl

/-- **`b` is one reference to a `mem.Buffer` holding `bs`, with `k` credits for further `Ref`s.** `Buffer`
has unexported methods, so its dynamic type is one of package `mem`'s: a `SliceBuffer` (any fraction of its
bytes; `Ref`/`Free` no-ops, so any `k`), the `emptyBuffer` (no bytes), or a `*buffer` (a pooled,
reference-counted buffer, `memRootBuf`; only roots are made on the codec path, by `NewBuffer`). The
reference is released by `Free`, after which the bytes may be reused: so not persistent. -/
def grpc.mem.memBuf (b : GoInterfaceOk) (k : Nat) (bs : List w8) : IProp GF :=
  iprop(
    (∃ (sl : GoSlice) (dq : DFrac),
        ⌜b = interface.mk google_golang_org.grpc.mem.SliceBuffer.ty #sl⌝ ∗ sl ↦*{dq} bs) ∨
    (⌜b = interface.mk google_golang_org.grpc.mem.emptyBuffer.ty
        #(google_golang_org.grpc.mem.emptyBuffer.mk) ∧ bs = []⌝) ∨
    (∃ l : Loc, ⌜b = interface.mk (go.GoType.PointerType google_golang_org.grpc.mem.buffer.ty) #l⌝ ∗
        grpc.mem.memRootBuf l k bs))

/-- **`s` is a `mem.BufferSlice` whose buffers hold `cs`**, one reference and `k` credits on each. The
slice's array of interface values is held at some fraction (a `BufferSlice` is passed by value). -/
def grpc.mem.memSlice (s : GoSlice) (k : Nat) (cs : List (List w8)) : IProp GF :=
  iprop(∃ (bufs : List GoInterfaceOk) (dq : DFrac),
    s ↦*{dq} (bufs.map GoInterface.ok) ∗ ⌜bufs.length = cs.length⌝ ∗
    [∗list] i ↦ b ∈ bufs, grpc.mem.memBuf b k (cs.getD i []))

/-! ## Laws -/

/-- A `SliceBuffer` of bytes held at any fraction is a buffer reference with any credits
(`mem.SliceBuffer(buf)`, a conversion). -/
theorem grpc.mem.memBuf_sliceBuffer (sl : GoSlice) (dq : DFrac) (bs : List w8) (k : Nat) :
    sl ↦*{dq} bs ⊢
      grpc.mem.memBuf (GF := GF) (interface.mk google_golang_org.grpc.mem.SliceBuffer.ty #sl) k bs := by
  iintro Hs
  unfold grpc.mem.memBuf
  ileft
  iexists sl, dq
  iframe
  ipureintro; rfl

/-- A slice literal / `append` onto `nil` of buffer references. -/
theorem grpc.mem.memSlice_intro (s : GoSlice) (dq : DFrac) (bufs : List GoInterfaceOk) (k : Nat)
    (cs : List (List w8)) (h : bufs.length = cs.length) :
    s ↦*{dq} (bufs.map GoInterface.ok) ∗
        ([∗list] i ↦ b ∈ bufs, grpc.mem.memBuf (GF := GF) b k (cs.getD i [])) ⊢
      grpc.mem.memSlice s k cs := by
  iintro ⟨Hs, Hb⟩
  unfold grpc.mem.memSlice
  iexists bufs, dq
  iframe
  ipureintro; exact h

/-- Splitting a reference's credits at a `Ref`: one goes to the invariant. -/
theorem grpc.mem.creditTok_split (γc : GName) (k1 k2 : Nat) :
    grpc.mem.creditTok (GF := GF) γc (k1 + k2 + 1) ⊣⊢
      ghostVar γc (grpc.mem.fracC 0) () ∗ grpc.mem.creditTok γc k1 ∗ grpc.mem.creditTok γc k2 := by
  rcases k1 with _ | k1 <;> rcases k2 with _ | k2 <;> simp only [grpc.mem.creditTok]
  · constructor
    · iintro H; isplitl [H]; · iexact H
      isplit <;> itrivial
    · iintro ⟨H, -, -⟩; iexact H
  · rw [show 0 + (k2 + 1) = 0 + k2 + 1 by omega, ← grpc.mem.fracC_add]
    constructor
    · iintro H
      icases ghostVar_split γc () _ _ $$ H with ⟨H1, H2⟩
      iframe
    · iintro ⟨H1, -, H2⟩
      icombine H1 H2 as H; iexact H
  · rw [show k1 + 1 = 0 + k1 + 1 by omega, ← grpc.mem.fracC_add]
    constructor
    · iintro H
      icases ghostVar_split γc () _ _ $$ H with ⟨H1, H2⟩
      iframe
    · iintro ⟨H1, H2, -⟩
      icombine H1 H2 as H; iexact H
  · rw [show k1 + 1 + (k2 + 1) = 0 + (k1 + k2 + 1) + 1 by omega, ← grpc.mem.fracC_add,
      ← grpc.mem.fracC_add]
    constructor
    · iintro H
      icases ghostVar_split γc () _ _ $$ H with ⟨H1, H2⟩
      icases ghostVar_split γc () _ _ $$ H2 with ⟨H2, H3⟩
      iframe
    · iintro ⟨H1, H2, H3⟩
      icombine H2 H3 as H23
      icombine H1 H23 as H; iexact H

/-- A ghost variable at two fractions `(a+1)/M + (b+1)/M`: `a + b + 2 ≤ M`. -/
theorem grpc.mem.ghostVar_fracN_valid (M : Nat) (hM : 0 < M) (γ : GName) (a b : Nat) :
    ghostVar (GF := GF) γ (grpc.mem.fracN M hM a) () ∗ ghostVar γ (grpc.mem.fracN M hM b) () ⊢
      ⌜a + b + 2 ≤ M⌝ := by
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %H
  ipureintro
  obtain ⟨Hq, -⟩ := H
  rw [grpc.mem.fracN_add] at Hq
  have := grpc.mem.fracN_le M hM _ Hq
  omega

theorem grpc.mem.ghostVar_fracC_merge (γc : GName) (a b c : Nat) (h : a + b + 1 = c) :
    ghostVar (GF := GF) γc (grpc.mem.fracC a) () ∗ ghostVar γc (grpc.mem.fracC b) () ⊢
      ghostVar γc (grpc.mem.fracC c) () := by
  subst h
  rw [← grpc.mem.fracC_add]
  iintro ⟨H1, H2⟩
  icombine H1 H2 as H; iexact H

theorem grpc.mem.memShare_fracA_split (γa : GName) (l : Loc) (sl : GoSlice) (bs : List w8) (a b c : Nat)
    (h : a + b + 1 = c) :
    grpc.mem.memShare (GF := GF) γa l sl bs (grpc.mem.fracA c) ⊣⊢
      grpc.mem.memShare γa l sl bs (grpc.mem.fracA a) ∗ grpc.mem.memShare γa l sl bs (grpc.mem.fracA b) := by
  subst h
  rw [← grpc.mem.fracA_add]
  exact grpc.mem.memShare_split γa l sl bs _ _

/-- A fresh buffer's whole share: the invariant's (one reference) and the reference's. -/
theorem grpc.mem.memShare_init (γa : GName) (l : Loc) (sl : GoSlice) (bs : List w8) :
    grpc.mem.memShare (GF := GF) γa l sl bs 1 ⊢
      grpc.mem.memShare γa l sl bs (grpc.mem.fracA (2 ^ 32 - 1 - 1)) ∗
        grpc.mem.memShare γa l sl bs (grpc.mem.fracA 0) := by
  rw [← grpc.mem.fracA_full]
  exact (grpc.mem.memShare_fracA_split γa l sl bs (2 ^ 32 - 1 - 1) 0 (2 ^ 32 - 1) (by decide)).1

/-- A fresh buffer's credits: the invariant's `D = 2` and the reference's `memRefMax`. -/
theorem grpc.mem.credit_init (γc : GName) :
    ghostVar (GF := GF) γc 1 () ⊢
      ghostVar γc (grpc.mem.fracC (2 - 1)) () ∗ grpc.mem.creditTok γc grpc.mem.memRefMax := by
  rw [show grpc.mem.memRefMax = (2 ^ 31 - 3) + 1 from rfl]
  simp only [grpc.mem.creditTok]
  have e : (1 : Qp) = grpc.mem.fracC (2 - 1) + grpc.mem.fracC (2 ^ 31 - 3) := by
    rw [grpc.mem.fracC_add, show 2 - 1 + (2 ^ 31 - 3) + 1 = 2 ^ 31 - 1 from rfl]
    exact (grpc.mem.fracN_full _ _).symm
  rw [e]
  iintro H
  icases ghostVar_split γc () _ _ $$ H with ⟨H1, H2⟩
  iframe

/-- A reference's credits can be dropped. -/
theorem grpc.mem.creditTok_mono (γc : GName) (k k' : Nat) (h : k ≤ k') :
    grpc.mem.creditTok (GF := GF) γc k' ⊢ grpc.mem.creditTok γc k := by
  rcases Nat.eq_or_lt_of_le h with h | h
  · subst h; exact .rfl
  · obtain ⟨j, rfl⟩ : ∃ j, k' = k + j + 1 := ⟨k' - k - 1, by omega⟩
    refine (grpc.mem.creditTok_split γc k j).1.trans ?_
    iintro ⟨-, H, -⟩; iexact H

/-- **Credits can be dropped** (`memBuf_mono`). -/
theorem grpc.mem.memBuf_mono (b : GoInterfaceOk) (k k' : Nat) (bs : List w8) (h : k ≤ k') :
    grpc.mem.memBuf (GF := GF) b k' bs ⊢ grpc.mem.memBuf b k bs := by
  unfold grpc.mem.memBuf
  iintro (H | H | ⟨%l, %Hb, Hr⟩)
  · ileft; iexact H
  · iright; ileft; iexact H
  · iright; iright
    iexists l
    isplitr
    · ipureintro; exact Hb
    rw [grpc.mem.memRootBuf_unseal]
    unfold grpc.mem.memRootBufDef
    icases Hr with ⟨%γa, %γc, %sl, %d, %p, %Hnn, #Hinv, Hsh, Hc, #Hpool, #Hm, #Ha, #Hs⟩
    ihave Hc := grpc.mem.creditTok_mono γc k k' h $$ Hc
    iexists γa, γc, sl, d, p
    isplitr
    · ipureintro; exact Hnn
    iframe
    iframe #

/-- Credits can be dropped, on every buffer of a slice. -/
theorem grpc.mem.memSlice_mono (s : GoSlice) (k k' : Nat) (cs : List (List w8)) (h : k ≤ k') :
    grpc.mem.memSlice (GF := GF) s k' cs ⊢ grpc.mem.memSlice s k cs := by
  unfold grpc.mem.memSlice
  iintro ⟨%bufs, %dq, Hs, %Hl, Hb⟩
  iexists bufs, dq
  iframe Hs
  isplitr
  · ipureintro; exact Hl
  iapply (BigSepL.bigSepL_mono (fun {i b} _ => grpc.mem.memBuf_mono b k k' (cs.getD i []) h)) $$ Hb

end defs

end EtcdGrove
end Perennial
