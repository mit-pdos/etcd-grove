/- Lean-first (no Rocq counterpart).

# The WAL's abstraction relation and crash condition (`notes/wal-fsext-plan.md`, §2.1, §2.2; W1)

Pure. How a WAL directory's ghost state (`WalDur`) sits on the real tree and segment files, over an
abstract codec (`WalCodec`) and marshalling (`WalMarshal`), parameters of the layer (their protobuf
models come with W3).

* **The layout** (`WalLay`): the area directory's inode and the WAL directory's name in it, the WAL
  directory's inode, the cut positions since `Create`, the first segment still named, the named
  segments (`SegG`: name, inode, the invariant's halves of its `OsMeta` and bytes), and of the last
  segment: the bytes under its stream (`old`), how much of its stream is in the page cache (`wr`) and
  synced (`so`), and where the frames found at the generation's start end (`z0`).
* **The intended bytes** of segment `k` (`segStream`): the frames of its records, the encoder's
  chain over all segments (`chainSegs` of `segsDs` of `segsOf H cuts`, `WalEncSegs.lean`).
* **The static relation** (`WalAbsD`): the directory's `.wal` entries are the named segments, in
  name order; the cuts are cut positions, the first named segment starts at `d.cut ≤ d.pur`; every
  segment but the last holds exactly its frames, durable (a cut truncates and fdatasyncs it before
  the next starts: S/wal.go:882-888); the last holds its stream up to `wr` and `old` past it, each
  byte durable below `so`, written once since the sync between `so` and `wr` (`ByteOk`), the first
  `d.m` operations' frames below `so`; past the start's frames `old` is zeros once anything is
  appended (`ZeroToEnd` and F-Z, plan §2.4 item 2).
* **The crash condition** (`CrashOk`, plan §2.2): every crash the invariant's halves allow (the tree
  as `RegionCrashed` of the WAL's claims gives, each segment a `FileCrashedR` of its halves, and W1
  over its candidates, `W1G`) leaves the WAL absent (only if not `named`) or decoding, from the first
  file the crash kept, into the records of an image `I` of the history with `walImg d.H d.m I`
  (`CrashTo`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.W1
public import Proof.go_etcd_io.etcd.server.v3.storage.WalEncSuffix
public import Proof.go_etcd_io.etcd.server.v3.storage.WalDisk
public import Proof.go_etcd_io.etcd.server.v3.storage.WalNormDisk
public import GooseLang.Ext.Fs.NamesGhost
public import GooseLang.Ext.Fs.CrashFiles
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Hex16

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Fs WalEnc

section abs
variable [GooseExts]

/-! ## The layout -/

/-- A named segment file, as the invariant knows it: its name and inode, and the invariant's halves
of its `OsMeta` and of all its bytes. -/
structure SegG where
  name : GoString
  ino : Ino
  om : OsMeta
  bs : List ByteG

-- `hexDigit`, `hex16`: `Hex16.lean`.

/-- **A segment's name** (`walName`, S/util.go: `fmt.Sprintf("%016x-%016x.wal", seq, index)`). -/
def walFileName (sq ix : Nat) : GoString := hex16 sq ++ go!"-" ++ hex16 ix ++ go!".wal"

/-- **A WAL directory's layout.** -/
structure WalLay where
  /-- The area directory's inode, and the WAL directory's name in it. -/
  jr : Ino
  nm : GoString
  /-- The WAL directory's inode. -/
  j : Ino
  /-- The start positions in the history of the segments after the first, since `Create`. -/
  cuts : List Nat
  /-- The index of the first segment still named (the earlier ones purged). -/
  first : Nat
  /-- The named segments, from `first` on, in name order. -/
  segs : List SegG
  /-- The last segment's bytes before this generation's writes on it. -/
  old : List w8
  /-- How much of the last segment's stream is in its page cache, and synced. -/
  wr : Nat
  so : Nat
  /-- Where the frames found at the generation's start end in the last segment (0 for a segment
  this generation created). -/
  z0 : Nat
  /-- The segments removed (purged) since the last sync of the WAL directory, in name order, just
  before `first` (unit `locks`, session 7): a crash may bring back any suffix of them, so the crash
  condition is stated on the layout with them back (`unpurge`), and the invariant keeps their halves
  (`segsAll` lists them). -/
  pg : List SegG := []
  /-- (TORN) The records other than entry records the reader may accept in `old` past the torn head after
  `z0` (`tailStop`'s target, `oldTgt`): the crash's target at its image (`CrashTo`), `[]` for a segment this
  generation created. -/
  tgt : List WalRec := []
  /-- (TORN) The history whose records `tgt` holds past the history's own (`TgtPre`): the pre-crash
  history, `[]` after `Create`. -/
  pre : List (WalOpG WalEnt) := []

/-- The history as the encoding layer has it: as written (`histN`, `WalNorm.lean`: a `Save` of
entries with an empty state carries the state it writes, the torn-`Save` fix). -/
def histM (d : WalDur) : WalHist := histN d.H

/-- The records of each segment, the CRC chained across them. -/
def segRecs (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (cuts : List Nat) : List (List WalRec) :=
  chainSegs C 0#32 (segsDs Mr d.metadata true [] (segsOf (histM d) cuts))

/-- **The intended bytes of segment `k`**: the frames of its records. -/
def segStream (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (cuts : List Nat) (k : Nat) : List w8 :=
  recFrames C ((segRecs C Mr d cuts).getD k [])

/-- The start position of segment `k` in the history. -/
def segStart (cuts : List Nat) (k : Nat) : Nat := ((0 :: cuts).getD k 0)

/-- A byte of the last segment: its intended value `x`, the value under it `y`, whether it is in
the intended stream (`a`), written (`w`) and synced (`s`): durable `x` if synced; else the candidate
`y` (as of the sync) followed by candidates `x` stamped by the writes that announced it (`ex`: each
attempt of a write adds one, `wp_osPWriteStart`), none if it is past the stream; if written, `x` in
the page cache and announced at least once; else `y` in the page cache (a write in flight, or one
that stopped short of it, may have announced it). -/
def ByteOk (x y : w8) (a w s : Bool) (g : ByteG) : Prop :=
  if s then g = durB x
  else ∃ ex : Cands, g.2 = (y, 0) :: ex ∧ (∀ q ∈ ex, q.1 = x ∧ 0 < q.2) ∧ (a = false → ex = []) ∧
    (if w then g.1 = x ∧ ex ≠ [] else g.1 = y)

/-- An unwritten byte, durable: its `ByteOk`. -/
theorem byteOk_durB {x y : w8} {a w s : Bool} (hw : w = false) (hs : s = false) :
    ByteOk x y a w s (durB y) := by
  subst hw hs; exact ⟨[], rfl, by simp, fun _ => rfl, rfl⟩

/-- The value of a byte that is not synced and not written. -/
theorem ByteOk.val_unw {x y : w8} {a : Bool} {g : ByteG} (h : ByteOk x y a false false g) :
    g.1 = y := by
  obtain ⟨ex, -, -, -, h⟩ := h; exact h

/-- The value of a byte that is written. -/
theorem ByteOk.val_w {x y : w8} {a s : Bool} {g : ByteG} (h : ByteOk x y a true s g) : g.1 = x := by
  unfold ByteOk at h
  split at h
  · rw [h]
  · obtain ⟨ex, -, -, -, h, -⟩ := h; exact h

/-- **A byte's `ByteOk` as the stream grows** (`Save`'s commit appends `X`): a byte of the old
stream keeps its intended value; one past it was never written nor announced. -/
theorem ByteOk.snoc {S X : List w8} {y : w8} {w s : Bool} {g : ByteG} {b : Nat}
    (h : ByteOk (S.getD b 0) y (decide (b < S.length)) w s g) (hw : w = true → b < S.length)
    (hs : s = true → b < S.length) :
    ByteOk ((S ++ X).getD b 0) y (decide (b < (S ++ X).length)) w s g := by
  by_cases hb : b < S.length
  · have e1 : (S ++ X).getD b 0 = S.getD b 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hb, ← List.getD_eq_getElem?_getD]
    have e2 : decide (b < (S ++ X).length) = decide (b < S.length) := by
      simp only [List.length_append, decide_eq_decide]; omega
    rw [e1, e2]; exact h
  · have hw' : w = false := by cases w; rfl; exact absurd (hw rfl) hb
    have hs' : s = false := by cases s; rfl; exact absurd (hs rfl) hb
    subst hw' hs'
    obtain ⟨ex, h1, -, h3, h4⟩ := h
    have hex : ex = [] := h3 (by simp; omega)
    subst hex
    exact ⟨[], h1, by simp, fun _ => rfl, h4⟩

/-- A segment's `OsMeta` half bounds a crash's size to its bytes' (no resize window open on it). -/
def SegExact (g : SegG) : Prop := g.om.lo = g.bs.length ∧ g.om.hi = g.bs.length

/-- An `OsMeta` bounds a crash's size to its size (no resize window open on its file): what
`os.truncSup`'s `P` is for the tail's truncate at its write position (`walTail_truncSup`; W6 log,
twenty-second session). -/
def OsExact (m : Fs.OsMeta) : Prop := m.lo = m.size ∧ m.hi = m.size

theorem SegExact.of_os {g : SegG} (hsz : g.om.size = g.bs.length) (h : OsExact g.om) : SegExact g :=
  ⟨h.1.trans hsz, h.2.trans hsz⟩

/-- Every named segment of `lay` but the last is exact (`WalAbsD.metas`); the last too. -/
def TailExact (lay : WalLay) : Prop := ∀ g, lay.segs.getLast? = some g → SegExact g

/-! ## The candidates past a segment's bytes -/

/-- The candidates `m` knows (`OsMeta.pc`) of `k` bytes from `b` on, up to the first it does not
know, as ghost bytes (their value 0: `W1G` reads only the candidates). -/
def pcRunN (m : OsMeta) : Nat → Nat → List ByteG
  | _, 0 => []
  | b, k + 1 => match m.pc b with
    | some c => (0, c) :: pcRunN m (b + 1) k
    | none => []

/-- The candidates `m` knows from byte `b` on, below `m.hi`, up to the first it does not know. -/
def pcRun (m : OsMeta) (b : Nat) : List ByteG := pcRunN m b (m.hi - b)

theorem pcRunN_getElem? {m : OsMeta} : ∀ {b k j : Nat} {y : ByteG}, (pcRunN m b k)[j]? = some y →
    j < k ∧ m.pc (b + j) = some y.2
  | _, 0, _, _, h => by simp [pcRunN] at h
  | b, k + 1, j, y, h => by
    unfold pcRunN at h
    split at h
    · rename_i c hc
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h; exact ⟨by omega, by simpa using hc⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at h
        obtain ⟨h1, h2⟩ := pcRunN_getElem? h
        exact ⟨by omega, by rw [show b + (j + 1) = b + 1 + j by omega]; exact h2⟩
    · simp at h

theorem pcRunN_length_le {m : OsMeta} : ∀ {b k : Nat}, (pcRunN m b k).length ≤ k
  | _, 0 => by simp [pcRunN]
  | b, k + 1 => by
    unfold pcRunN
    split
    · simp only [List.length_cons]; have := pcRunN_length_le (m := m) (b := b + 1) (k := k); omega
    · simp

/-- **A segment's ghost bytes, then the candidates its `OsMeta` knows past them** (W1 past the
bytes, I3b, `wal-tc6`): in a resize window, or after a write past the preallocated size, a crash may
leave the segment longer than the bytes the invariant holds (up to `om.hi`), and its frames there are
as of the candidates `om` knows past the size (`OsMeta.pc`: a truncate's cut-off bytes, `rzMeta`/
`rsPostK true`; known zeros). The bytes of an exact segment (`om.hi ≤ |bs|`). -/
def segBytesX (g : SegG) : List ByteG := g.bs ++ pcRun g.om g.bs.length

theorem segBytesX_of_hi {g : SegG} (h : g.om.hi ≤ g.bs.length) : segBytesX g = g.bs := by
  unfold segBytesX pcRun
  rw [show g.om.hi - g.bs.length = 0 by omega]
  simp [pcRunN]

theorem segBytesX_getElem?_lt {g : SegG} {b : Nat} (hb : b < g.bs.length) :
    (segBytesX g)[b]? = g.bs[b]? := List.getElem?_append_left hb

theorem segBytesX_getD_lt {g : SegG} {b : Nat} (hb : b < g.bs.length) (d : ByteG) :
    (segBytesX g).getD b d = g.bs.getD b d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, segBytesX_getElem?_lt hb]

theorem segBytesX_length_le {g : SegG} : g.bs.length ≤ (segBytesX g).length := by
  simp [segBytesX]

/-- `segBytesX g` stops at `hi` (or at the bytes' end). -/
theorem segBytesX_length_le_max (g : SegG) : (segBytesX g).length ≤ max g.bs.length g.om.hi := by
  have := pcRunN_length_le (m := g.om) (b := g.bs.length) (k := g.om.hi - g.bs.length)
  simp only [segBytesX, pcRun, List.length_append]; omega

/-- A byte of `segBytesX g` past `g.bs` is one `g.om` knows, below `g.om.hi`. -/
theorem segBytesX_getElem?_ge {g : SegG} {b : Nat} {y : ByteG} (hb : g.bs.length ≤ b)
    (h : (segBytesX g)[b]? = some y) : b < g.om.hi ∧ g.om.pc b = some y.2 := by
  unfold segBytesX at h
  rw [List.getElem?_append_right hb] at h
  obtain ⟨h1, h2⟩ := pcRunN_getElem? h
  refine ⟨by omega, ?_⟩
  rw [show b = g.bs.length + (b - g.bs.length) by omega]; exact h2

/-- The candidates of `segBytesX g` are a file's whose candidates are `g.bs`'s and, past the size
(`|g.bs|`), those `g.om` knows. -/
theorem segBytesX_cand {g : SegG} {f : Fs.OsFile} (hsz : g.om.size = g.bs.length)
    (hbs : ∀ b (y : ByteG), g.bs[b]? = some y → f.cand b = y.2)
    (hpc : ∀ b c, g.om.size ≤ b → g.om.pc b = some c → f.cand b = c) :
    ∀ b (y : ByteG), (segBytesX g)[b]? = some y → f.cand b = y.2 := by
  intro b y h
  by_cases hb : b < g.bs.length
  · rw [segBytesX_getElem?_lt hb] at h; exact hbs b y h
  · obtain ⟨-, h2⟩ := segBytesX_getElem?_ge (by omega) h
    exact hpc b y.2 (by omega) h2

/-- **The last segment `g`, no resize window open on it** (`WalAbsD.last`): its stream up to `wr`,
`old` past it, each byte durable below `so`, written once since the sync between `so` and `wr`
(`ByteOk`), `old` zeros past the start's frames once anything is appended. -/
def TailLast (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (lay : WalLay) (g : SegG) : Prop :=
    let S := segStream C Mr d lay.cuts lay.cuts.length
    lay.so ≤ lay.wr ∧ lay.wr ≤ S.length ∧ g.bs.length = lay.old.length ∧ lay.wr ≤ lay.old.length ∧
    (∀ b (x : ByteG), g.bs[b]? = some x →
      ByteOk (S.getD b 0) (lay.old.getD b 0) (decide (b < S.length)) (decide (b < lay.wr))
        (decide (b < lay.so)) x) ∧
    lay.z0 ≤ lay.wr ∧ (S.take lay.z0 = lay.old.take lay.z0) ∧
    (lay.z0 < S.length → ∀ b, lay.z0 ≤ b → b < lay.old.length → lay.old.getD b 0 = 0)

/-- **The shape of a candidate `q` of byte `b` of the last segment, at or past the write position,
in a resize window** (I3b; `TailWin`, W6 log, seventeenth session): the byte under the stream as of
the generation's start (`old`'s, stamp 0; zero past `old`), a known resize's zero (its stamp among
`rz`, W1-K: where the stream's byte is zero, the resize's zeros lying past the stream), or the stream's
byte, stamped by a write (inside the stream). -/
def WinShape (S old : List w8) (rz : List Nat) (b : Nat) (q : w8 × Nat) : Prop :=
  q = (old.getD b 0, 0) ∨ (q.1 = 0 ∧ q.2 ∈ rz ∧ S.getD b 0 = 0) ∨
    (b < S.length ∧ q.1 = S.getD b 0 ∧ 0 < q.2)

theorem WinShape.mono_rz {S old : List w8} {rz rz' : List Nat} {b : Nat} {q : w8 × Nat}
    (h : WinShape S old rz b q) (hrz : ∀ s ∈ rz, s ∈ rz') : WinShape S old rz' b q := by
  rcases h with h | ⟨h1, h2⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨h1, hrz _ h2.1, h2.2⟩)
  · exact .inr (.inr h)

/-- The stream grows (`Save`'s commit): a candidate keeps its shape, inside the stream or with no
resize's zero known (`rz = []`, the commit's). -/
theorem WinShape.snoc {S X old : List w8} {rz : List Nat} {b : Nat} {q : w8 × Nat}
    (h : WinShape S old rz b q) (hb : b < S.length ∨ rz = []) : WinShape (S ++ X) old rz b q := by
  rcases h with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact .inl h
  · rcases hb with hb | hb
    · refine .inr (.inl ⟨h1, h2, ?_⟩)
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hb, ← List.getD_eq_getElem?_getD, h3]
    · subst hb; cases h2
  · refine .inr (.inr ⟨by simp; omega, ?_, h3⟩)
    rw [h2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h1]

/-- A known resize's zero has the shape, where the stream's byte is zero. -/
theorem winShape_rz {S old : List w8} {rz : List Nat} {b n : Nat} (h : n ∈ rz) (hS : S.getD b 0 = 0) :
    WinShape S old rz b ((0 : w8), n) := .inr (.inl ⟨rfl, h, hS⟩)

/-- **The candidates of the last segment `g` past the write position `wr`, in a window** (`TailWin`'s
last conjunct): every byte `g.om` may leave past its bytes is known (`segBytesX g` reaches `hi`), and
each candidate of `segBytesX g` from `wr` on has `WinShape`. -/
def WinCands (S old : List w8) (wr : Nat) (g : SegG) : Prop :=
  g.om.hi ≤ (segBytesX g).length ∧
  ∀ b, wr ≤ b → b < (segBytesX g).length →
    ∀ q ∈ ((segBytesX g).getD b (0, [])).2, WinShape S old g.om.rz b q

/-- The stream grows (`Save`'s commit) over a tail with no resize since the last sync (`g.om.rz = []`,
the handle's `NoRzW` at the commit: `walTail_append`): `WinShape`'s resize case is void. -/
theorem WinCands.snoc {S X old : List w8} {wr : Nat} {g : SegG} (h : WinCands S old wr g)
    (hrz : g.om.rz = []) : WinCands (S ++ X) old wr g :=
  ⟨h.1, fun b hb1 hb2 q hq => (h.2 b hb1 hb2 q hq).snoc (.inr hrz)⟩

/-- **The last segment `g` in a resize window** (I3b; `WalAbsD.last`): `TailLast`'s `ByteOk` below the
least crash size `lo` only (W6 log, twenty-fourth session: was below `wr`; a write past the size from an
exact tail keeps `lo` at the size, so the bytes in `[wr, lo)` it may write next keep their shape; the bytes
from `lo` to `wr`, written in the window, are `WinLow`'s, in `WinLast`); the segment at least `wr` long
(`cut` truncates it to `wr`, `ZeroToEnd` to the start's frames, then grows it back to its size; a write
past the size makes it longer than `old`, whose bytes past its end are zeros: `old.getD`), `z0` within
`old`; its candidates from `wr` on, and those its `OsMeta` knows past its bytes, `old`'s byte, a known
resize's zero or the stream's byte (`WinCands`: a truncate's announced zeros, a growth's bytes with the
candidates the file had past its size, a write's). -/
def TailWin (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (lay : WalLay) (g : SegG) : Prop :=
    let S := segStream C Mr d lay.cuts lay.cuts.length
    lay.so ≤ lay.wr ∧ lay.wr ≤ S.length ∧ lay.z0 ≤ lay.old.length ∧ lay.wr ≤ g.bs.length ∧
    (∀ b (x : ByteG), g.bs[b]? = some x → b < g.om.lo →
      ByteOk (S.getD b 0) (lay.old.getD b 0) (decide (b < S.length)) (decide (b < lay.wr))
        (decide (b < lay.so)) x) ∧
    lay.z0 ≤ lay.wr ∧ (S.take lay.z0 = lay.old.take lay.z0) ∧
    (lay.z0 < S.length → ∀ b, lay.z0 ≤ b → b < lay.old.length → lay.old.getD b 0 = 0) ∧
    WinCands S lay.old lay.wr g

/-- **F-Z**: past the frames found at the generation's start, the tail is zeros (`ReadAll`'s
`ZeroToEnd` and fdatasync; a segment this generation created is zeros past its headers). -/
def TailZeros (lay : WalLay) : Prop :=
  ∀ b, lay.z0 ≤ b → b < lay.old.length → lay.old.getD b 0 = 0

/-- **From `off`, at chain value `c`, the reader accepts a run of entry records, then nothing** (the
torn-`Save` fix, P6): the frames of `chainRecs C c (pendDs Mr es)` are at `off`, and the reader accepts
nothing after them. A crash inside a `Save` leaves such a run after the history's records (its state
record lost); `ReadAll` drops it (`readAllFoldP_append`) and, in write mode, zeroes from `off`.
`es = []`: the reader accepts nothing at `off` (`pendStop_nil`). -/
def PendStop (C : WalCodec) (Mr : WalMarshal) (img : List w8) (off : Nat) (c : w32) : Prop :=
  ∃ es : List EntryM, RecsFit C (chainRecs C c (pendDs Mr es)) ∧
    recFrames C (chainRecs C c (pendDs Mr es)) <+: img.drop off ∧
    ∀ r len c', decStep C true img (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
      (crcAfter C c (pendDs Mr es)) ≠ .accept r len c'

theorem pendStop_nil {C : WalCodec} {Mr : WalMarshal} {img : List w8} {off : Nat} {c : w32}
    (h : ∀ r len c', decStep C true img off c ≠ .accept r len c') : PendStop C Mr img off c :=
  ⟨[], fun _ h => by simp [pendDs, chainRecs] at h, by simp [pendDs, chainRecs, recFrames_nil],
    by simpa [pendDs, chainRecs, recFrames_nil, crcAfter] using h⟩

/-- **A record a WAL writer could have written, as data** (W1 Type bytes, stage 3, design §15.0): an
entry, state, snapshot or drop record's `Data` is the encoding of a value (so `U.Ok Mr` decodes it, and
`validSnapshotEntries`' `Must…` arms do not panic); a record of another type is unconstrained. -/
def RecEnc (Mr : WalMarshal) (r : WalRec) : Prop :=
  (r.typ = entryType → ∃ e, r.data = Mr.encEntry e) ∧
  (r.typ = stateType → ∃ h, r.data = Mr.encState h) ∧
  (r.typ = snapshotType → (∃ m al, r.data = Mr.encSnap m al) ∨ r.data = Mr.snap0) ∧
  (r.typ = snapDropType → ∃ h, r.data = Mr.encDrop h)

/-- **A torn head at `off`** (design §27): the frame of a record the WAL writes (`TypOk`, not a CRC record
without data) whose `Type` byte, the record bytes' second, came back 0. The crash owes it for the
`Type`-0 record a torn tail's reader accepts (W1's bytes 8-9). -/
def TornHead (C : WalCodec) (bs : List w8) (off : Nat) : Prop :=
  ∃ y, TypOk y ∧ ¬ (y.typ = crcType ∧ y.data = []) ∧ (C.encRec y).length < 2 ^ 56 ∧
    frame ((C.encRec y).set 1 0#8) <+: bs.drop off

/-- **A record the reader accepts at `off` is a torn head** (`PendStopW`'s fifth conjunct, design §27.3
item 1). Stage 5 owes it at the crash, with `RestEnc`, from W1's byte-9 tear. -/
def HeadAt (C : WalCodec) (img : List w8) (off : Nat) (c : w32) : Prop :=
  ∀ r len c', decStep C true img off c = .accept r len c' → TornHead C img off

/-- **Where the reader accepts nothing, `HeadAt` holds vacuously.** -/
theorem HeadAt.of_ne {C : WalCodec} {img : List w8} {off : Nat} {c : w32}
    (h : ∀ r len c', decStep C true img off c ≠ .accept r len c') : HeadAt C img off c :=
  fun r len c' ha => absurd ha (h r len c')

/-- **Every record the reader accepts from `off` at `c` is of type 0 or an encoding of its type** (design
§15.0): past a torn `Save`'s `Type`-0 record, the reader may accept that `Save`'s other frames (their
`Data` intact, a `Type` byte torn to the zero under it), and `validSnapshotEntries` reads on past the
head; this says what it reads there: of type 0, or an encoding in the target `T` (the records of the
pre-crash history the tail may hold, `recAny` where it is not tracked). -/
def RestEnc (C : WalCodec) (Mr : WalMarshal) (img : List w8) (off : Nat) (c : w32)
    (T : WalRec → Prop) : Prop :=
  ∀ y ∈ (walDecodeFrom C true img off c).recs, y.typ = 0#64 ∨ (RecEnc Mr y ∧ T y)

/-- **No target**: `RestEnc`'s and `PendStopW`'s target that admits every record (only `RecEnc` is kept). -/
def recAny : WalRec → Prop := fun _ => True

/-- **The target `X`**: an entry record (a pending run's, which `validSnapshotEntries` skips), or one of `X`'s
records (TORN: the pre-crash history's records the tail may hold past the frames found). -/
def walTgt (X : List WalRec) : WalRec → Prop := fun y => y.typ = entryType ∨ y ∈ X

/-- **Nothing appended this generation** (TORN): the last segment's stream ends where the frames found at
the generation's start end (`tailStop`'s guard). -/
def NoAppend (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (lay : WalLay) : Prop :=
  lay.z0 = (segStream C Mr d lay.cuts lay.cuts.length).length

/-- (TORN) **An operation that writes nothing**: `Save` of no entries and an empty state (`opDs` is `[]`,
`notes/torn-wal.md`). -/
def walZeroB : WalOpG WalEnt → Bool
  | .save h es => es.isEmpty && decide (hsEmptyP h)
  | _ => false

/-- (TORN) **A history without the operations that write nothing.** -/
def walNzH (H : List (WalOpG WalEnt)) : List (WalOpG WalEnt) := H.filter (fun o => !walZeroB o)

/-- (TORN, I-W) **`y` is a record of an operation of `H` written after a prefix covering `I`** (codex-1's pinned row,
#92 7677494578): `H = A ++ o :: B` with `I` (up to the operations that write nothing) a prefix of `A`, `o` writing
something, `y` one of `o`'s records normalized at `A`'s own last state (`wop A o`), and `A`'s last state non-empty if
`I`'s is (TORN-6: the state the record names is empty only if `A`'s is, `VseTorn.vseRec_of_normOp`). -/
def pinned (Mr : WalMarshal) (I H : List (WalOpG WalEnt)) (y : WalRec) : Prop :=
  ∃ A B o, H = A ++ o :: B ∧ walNzH I <+: walNzH A ∧ walZeroB o = false ∧
    (y.typ, y.data) ∈ opDs Mr (wop A o) ∧
    (¬ hsEmptyP (walLastHS (I.map WalOpG.toM)) → ¬ hsEmptyP (walLastHS (A.map WalOpG.toM)))

/-- (TORN, I-W) **The old tail's target comes from the pre-crash history** (`WalAbsD.tgtPre`, while nothing is
appended): if `tgt` has a record, `d.H` is, up to the operations that write nothing, a prefix of `lay.pre`,
and each record of `tgt` is a record of one of `lay.pre`'s operations past it, written after its own prefix of
`lay.pre` (`pinned`; ledger 2026-12-13, W06 torn arm). -/
def TgtPre (Mr : WalMarshal) (d : WalDur) (lay : WalLay) : Prop :=
  ∀ y ∈ lay.tgt, walNzH d.H <+: walNzH lay.pre ∧ pinned Mr d.H lay.pre y

open Classical in
/-- **The old tail's target** (TORN, `notes/torn-wal.md`): `lay.tgt`, or nothing if `old` is zeros past `z0`
(F-Z, `TailZeros`: a commit that adds a record runs under it, so `CrashTo`'s target may switch to the
history's records at a commit, `crashTo_snoc`). -/
def oldTgt (lay : WalLay) : List WalRec := if TailZeros lay then [] else lay.tgt

theorem oldTgt_zeros {lay : WalLay} (h : TailZeros lay) : oldTgt lay = [] := by
  unfold oldTgt; rw [if_pos h]

theorem walTgt_nil {X : List WalRec} {y : WalRec} (h : walTgt [] y) : walTgt X y := by
  rcases h with h | h
  · exact .inl h
  · cases h

theorem walTgt_sub {X Y : List WalRec} (hXY : ∀ y ∈ X, y ∈ Y) {y : WalRec} (h : walTgt X y) : walTgt Y y := by
  rcases h with h | h
  · exact .inl h
  · exact .inr (hXY y h)

/-- **`RestEnc` under a weaker target.** -/
theorem RestEnc.mono {C : WalCodec} {Mr : WalMarshal} {img : List w8} {off : Nat} {c : w32}
    {T T' : WalRec → Prop} (hT : ∀ y, T y → T' y) (h : RestEnc C Mr img off c T) :
    RestEnc C Mr img off c T' :=
  fun y hy => (h y hy).imp id (fun ⟨h1, h2⟩ => ⟨h1, hT y h2⟩)

/-! ## W1 type bytes, stage 5: bytes 8-9 on the reader's path (`Typ89`, `PendStopW`'s sixth conjunct) -/

/-- **Bytes 8-9 of the frame at `p` are a writer's or zero** (design §43.3): the length word zero, or byte 8
the tag `0x08` or 0 and byte 9 zero or a non-CRC writer type (1..6 but 4). Stable under zeroing bytes. -/
def Typ89At (img : List w8) (p : Nat) : Prop :=
  (∀ j, j < 8 → img.getD (p + j) 0 = 0#8) ∨
  ((img.getD (p + 8) 0 = 8#8 ∨ img.getD (p + 8) 0 = 0#8) ∧
   (img.getD (p + 9) 0 = 0#8 ∨
     (1 ≤ (img.getD (p + 9) 0).toNat ∧ (img.getD (p + 9) 0).toNat ≤ 6 ∧ img.getD (p + 9) 0 ≠ 4#8)))

omit [GooseExts] in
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

/-- **`enc_head` as a hypothesis** (W1T-41; a `WalCodec.Ok` field in step 3): a writer record's
encoding starts with the `Type` field, tag `0x08` and the type as one byte. -/
def EncHead (C : WalCodec) : Prop :=
  ∀ r, TypOk r → (C.encRec r).take 2 = [8#8, BitVec.ofNat 8 r.typ.toNat]

omit [GooseExts] in
/-- **The reader's path past an accepted frame.** -/
theorem acceptsFrom_accept {C : WalCodec} {last : Bool} {bs : List w8} {off : Nat} {c : w32}
    {r : WalRec} {len : Nat} {c' : w32} (h : decStep C last bs off c = .accept r len c') :
    acceptsFrom C last bs off c = off :: acceptsFrom C last bs (off + len) c' := by
  rw [acceptsFrom_unfold, h]

omit [GooseExts] in
/-- **The frame the reader starts at is on its path.** -/
theorem Typ89.head {C : WalCodec} {bs : List w8} {off : Nat} {c : w32} (h : Typ89 C bs off c) :
    Typ89At bs off := by
  apply h
  cases hd : decStep C true bs off c with
  | stop s => right; rw [walDecodeFrom_unfold, hd]
  | accept r len c' => left; rw [acceptsFrom_accept hd]; exact List.mem_cons_self ..

omit [GooseExts] in
/-- **`Typ89` past an accepted frame.** -/
theorem Typ89.next {C : WalCodec} {bs : List w8} {off : Nat} {c : w32} {r : WalRec} {len : Nat}
    {c' : w32} (hd : decStep C true bs off c = .accept r len c') (h : Typ89 C bs off c) :
    Typ89 C bs (off + len) c' := by
  intro p hp
  apply h
  rcases hp with hp | hp
  · left; rw [acceptsFrom_accept hd]; exact List.mem_cons_of_mem _ hp
  · right; rw [walDecodeFrom_unfold C true bs off, hd]; exact hp

omit [GooseExts] in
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

omit [GooseExts] in
/-- **`Typ89` where the reader stops at once.** -/
theorem Typ89.of_stop {C : WalCodec} {bs : List w8} {p : Nat} {c : w32} {s : WalStop}
    (hd : decStep C true bs p c = .stop s) (h0 : Typ89At bs p) : Typ89 C bs p c := by
  intro q hq
  rw [acceptsFrom_unfold, hd, walDecodeFrom_unfold, hd] at hq
  rcases hq with hq | hq
  · simp at hq
  · subst hq; exact h0

omit [GooseExts] in
/-- **The bytes of a list at `off`, by offset.** -/
theorem getD_of_drop_eq {bs l t : List w8} {off : Nat} (h : bs.drop off = l ++ t) (i : Nat)
    (hi : i < l.length) : bs.getD (off + i) 0 = l[i] := by
  have e := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_drop] at e
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at e
  rw [List.getD_eq_getElem?_getD, e]; rfl

omit [GooseExts] in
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

/-- **`tailStop`'s stage-3 form** (design §15.0): a run of entry records at `off`, then nothing or a
record of type 0 (`StopAt`), and every record the reader accepts from there is of type 0 or an encoding
(`RestEnc`), bytes 8-9 on the reader's path a writer's or zero (`Typ89`). `pendStopW_nil` gives it where
the reader accepts nothing; the crash gives it from the tail's values (`tail_decodeB`). -/
def PendStopW (C : WalCodec) (Mr : WalMarshal) (img : List w8) (off : Nat) (c : w32)
    (T : WalRec → Prop) : Prop :=
  ∃ es : List EntryM, RecsFit C (chainRecs C c (pendDs Mr es)) ∧
    recFrames C (chainRecs C c (pendDs Mr es)) <+: img.drop off ∧
    StopAt C true img (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
      (crcAfter C c (pendDs Mr es)) ∧
    RestEnc C Mr img (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
      (crcAfter C c (pendDs Mr es)) T ∧
    HeadAt C img (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
      (crcAfter C c (pendDs Mr es))
    ∧ Typ89 C img (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
      (crcAfter C c (pendDs Mr es))

/-- **Where the reader accepts nothing, `RestEnc` holds vacuously.** -/
theorem restEnc_of_ne {C : WalCodec} {Mr : WalMarshal} {img : List w8} {off : Nat} {c : w32}
    {T : WalRec → Prop} (h : ∀ r len c', decStep C true img off c ≠ .accept r len c') :
    RestEnc C Mr img off c T := by
  intro y hy
  rw [walDecodeFrom_unfold] at hy
  split at hy
  · simp at hy
  · rename_i r len c' heq
    exact absurd heq (h r len c')

/-- **`PendStopW` with no run, where the reader accepts nothing at `off`** and bytes 8-9 there are a
writer's or zero (`Typ89At`). -/
theorem pendStopW_nil {C : WalCodec} {Mr : WalMarshal} {img : List w8} {off : Nat} {c : w32}
    {T : WalRec → Prop} (h : ∀ r len c', decStep C true img off c ≠ .accept r len c')
    (h0 : Typ89At img off) : PendStopW C Mr img off c T := by
  refine ⟨[], fun _ h => by simp [pendDs, chainRecs] at h, by simp [pendDs, chainRecs, recFrames_nil],
    ?_, ?_, ?_, ?_⟩ <;> simp only [pendDs, chainRecs, recFrames_nil, crcAfter, List.map_nil,
      List.length_nil, Nat.add_zero, List.foldl_nil]
  · exact StopAt.of_ne h
  · exact restEnc_of_ne h
  · exact HeadAt.of_ne h
  · cases hd : decStep C true img off c with
    | stop s => exact Typ89.of_stop hd h0
    | accept r len c' => exact absurd hd (h r len c')

/-- **The reader from `off` reads the image from `off` on only** (`decStep` at `p ≥ off` reads
`bs.drop p` and `bs.length`). -/
theorem walDecodeFrom_congr_ge (C : WalCodec) (last : Bool) {img img' : List w8} (off : Nat) (c : w32)
    (hlen : img'.length = img.length) (hq : ∀ q, off ≤ q → img'.drop q = img.drop q) :
    walDecodeFrom C last img' off c = walDecodeFrom C last img off c := by
  have e : decStep C last img' off c = decStep C last img off c := by
    unfold decStep; rw [hq off (Nat.le_refl _), hlen]
  rw [walDecodeFrom_unfold, walDecodeFrom_unfold C last img, e]
  split
  · rfl
  · rename_i r len c' h
    have hb := decStep_rec_bound h
    rw [walDecodeFrom_congr_ge C last (off + len) c' hlen (fun q hq' => hq q (by omega))]
termination_by img.length - off
decreasing_by omega

/-- **`PendStop` depends on the image from `off` on only** (`decStep` at `p ≥ off` reads `bs.drop p` and
`bs.length`). -/
theorem pendStop_congr {C : WalCodec} {Mr : WalMarshal} {img img' : List w8} {off : Nat} {c : w32}
    (hd : img'.drop off = img.drop off) (hl : off ≤ img.length) (hl' : off ≤ img'.length)
    (h : PendStop C Mr img off c) : PendStop C Mr img' off c := by
  obtain ⟨es, hfit, hpre, hst⟩ := h
  have hlen : img'.length = img.length := by
    have h1 := congrArg List.length hd
    simp only [List.length_drop] at h1; omega
  refine ⟨es, hfit, by rw [hd]; exact hpre, fun r len c' => ?_⟩
  have hq : ∀ q, off ≤ q → img'.drop q = img.drop q := fun q hq => by
    have e1 : img'.drop q = (img'.drop off).drop (q - off) := by
      rw [List.drop_drop]; congr 1; omega
    have e2 : img.drop q = (img.drop off).drop (q - off) := by
      rw [List.drop_drop]; congr 1; omega
    rw [e1, e2, hd]
  have e : decStep C true img' (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
      (crcAfter C c (pendDs Mr es)) = decStep C true img (off + (recFrames C (chainRecs C c
        (pendDs Mr es))).length) (crcAfter C c (pendDs Mr es)) := by
    unfold decStep; rw [hq _ (Nat.le_add_right _ _), hlen]
  rw [e]; exact hst r len c'

/-- **`Typ89At` at `p` reads the image from `p` on only.** -/
theorem Typ89At.congr {img img' : List w8} {p : Nat} (hq : img'.drop p = img.drop p)
    (h : Typ89At img p) : Typ89At img' p := by
  have e : ∀ j, img'.getD (p + j) 0 = img.getD (p + j) 0 := fun j => by
    have := congrArg (fun l => l.getD j 0) hq
    simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using this
  unfold Typ89At at h ⊢
  simp only [e]
  exact h

/-- **`Typ89` from `off` reads the image from `off` on only** (as `walDecodeFrom_congr_ge`). -/
theorem typ89_congr_ge {C : WalCodec} {img img' : List w8} (off : Nat) (c : w32)
    (hlen : img'.length = img.length) (hq : ∀ q, off ≤ q → img'.drop q = img.drop q)
    (h : Typ89 C img off c) : Typ89 C img' off c := by
  have e : decStep C true img' off c = decStep C true img off c := by
    unfold decStep; rw [hq off (Nat.le_refl _), hlen]
  have h0 : Typ89At img' off := Typ89At.congr (hq off (Nat.le_refl _)) h.head
  cases hd : decStep C true img off c with
  | stop s => exact Typ89.of_stop (e.trans hd) h0
  | accept r len c' =>
    have hb := decStep_rec_bound hd
    exact Typ89.cons (e.trans hd) h0
      (typ89_congr_ge (off + len) c' hlen (fun q hq' => hq q (by omega)) (h.next hd))
termination_by img.length - off
decreasing_by omega

/-- **`PendStopW` depends on the image from `off` on only** (as `pendStop_congr`; `RestEnc` through
`walDecodeFrom_congr_ge`). -/
theorem pendStopW_congr {C : WalCodec} {Mr : WalMarshal} {img img' : List w8} {off : Nat} {c : w32}
    {T : WalRec → Prop}
    (hd : img'.drop off = img.drop off) (hl : off ≤ img.length) (hl' : off ≤ img'.length)
    (h : PendStopW C Mr img off c T) : PendStopW C Mr img' off c T := by
  obtain ⟨es, hfit, hpre, hst, hre, hhd, h89⟩ := h
  have hlen : img'.length = img.length := by
    have h1 := congrArg List.length hd
    simp only [List.length_drop] at h1; omega
  have hq : ∀ q, off ≤ q → img'.drop q = img.drop q := fun q hq => by
    have e1 : img'.drop q = (img'.drop off).drop (q - off) := by
      rw [List.drop_drop]; congr 1; omega
    have e2 : img.drop q = (img.drop off).drop (q - off) := by
      rw [List.drop_drop]; congr 1; omega
    rw [e1, e2, hd]
  have e : decStep C true img' (off + (recFrames C (chainRecs C c (pendDs Mr es))).length)
      (crcAfter C c (pendDs Mr es)) = decStep C true img (off + (recFrames C (chainRecs C c
        (pendDs Mr es))).length) (crcAfter C c (pendDs Mr es)) := by
    unfold decStep; rw [hq _ (Nat.le_add_right _ _), hlen]
  refine ⟨es, hfit, by rw [hd]; exact hpre, fun r len c' h => hst r len c' (e ▸ h), ?_, ?_, ?_⟩
  · unfold RestEnc
    rw [walDecodeFrom_congr_ge C true _ _ hlen (fun q hq' => hq q (by omega))]
    exact hre
  · intro r len c' h
    obtain ⟨y, h1, h2, h3, h4⟩ := hhd r len c' (e ▸ h)
    exact ⟨y, h1, h2, h3, by rw [hq _ (Nat.le_add_right _ _)]; exact h4⟩
  · exact typ89_congr_ge _ _ hlen (fun q hq' => hq q (by omega)) h89

/-- **`PendStopW` under a weaker target.** -/
theorem PendStopW.mono {C : WalCodec} {Mr : WalMarshal} {img : List w8} {off : Nat} {c : w32}
    {T T' : WalRec → Prop} (hT : ∀ y, T y → T' y) (h : PendStopW C Mr img off c T) :
    PendStopW C Mr img off c T' := by
  obtain ⟨es, hfit, hpre, hst, hre, hhd, h89⟩ := h
  exact ⟨es, hfit, hpre, hst, hre.mono hT, hhd, h89⟩

/-- **The length word at the write position is zero** (`old`'s 8 bytes from `wr`; zero past `old`;
`TailCrashPend.lean`, `wal-tc16`). -/
def LenZ (lay : WalLay) : Prop := ∀ j, j < 8 → lay.old.getD (lay.wr + j) 0 = 0

/-- **A pending tail lent to `ZeroToEnd`** (`ReadAll`'s, its reader stopped at `wr` with `io.EOF`, after a
run of entry records or none: P6 item 2, `notes/wal-p6-handoff.md`): nothing written past the start's
frames (`wr = z0`), and from `wr` on each byte the segment may leave lies within `old` and reads `old`'s
byte as of the last sync (a crash image's reader then accepts a prefix of `old`'s pending run and stops,
`crashTo_tailR`). This is `RepOld` (`Inv.lean`); until P6 it was `wr = z0 ∧ LenZ` (the length word at `wr`
zero), which a pending run does not have. -/
def TailPend (lay : WalLay) : Prop :=
  lay.wr = lay.z0 ∧ ∀ g, lay.segs.getLast? = some g → ∀ b, lay.wr ≤ b → b < (segBytesX g).length →
    b < lay.old.length ∧ valAt ((segBytesX g).getD b (0, [])).2 0 = lay.old.getD b 0

/-- **The last segment's bytes past the write position are zero-valued** (in a resize window, I3b:
finding 2, W6 log, sixteenth session; nineteenth session): `cut`'s truncate leaves none past `wr`, a write
past the size ends at `wr`, `ZeroToEnd`'s growth zeros them (the cut-off bytes of its in-flight truncate
are the exact tail's, zero by F-Z, `TailZeros`). The window's fdatasync needs it: the synced tail's
bytes past `wr` are then `old`'s, the layout's `old` zeros past `wr` (`syncLayW`). -/
def WinZero (lay : WalLay) (g : SegG) : Prop :=
  ∀ b (x : ByteG), lay.wr ≤ b → g.bs[b]? = some x → x.1 = 0

/-- **A crash may leave a zero at each byte of the last segment from the write position on** (in a
resize window, I3b; W6 log, twentieth and twenty-first sessions; in place of `lo ≤ wr`, which a write
past the size from an exact tail falsifies: it keeps `lo` at the size it found, above the write position
until it completes): each byte of `segBytesX g` from `wr` on is at or past the least size a crash may
leave (`lo`), or has a zero candidate (an exact tail's `(old b, 0)` with `old b = 0` by F-Z, a truncate's
announced zero, the zeros past `zf`; candidates are only appended, so every step keeps it), or has a
stamp-0 candidate (P6: `Repair`'s truncate past `wr`, to the end of a pending run, keeps the durable bytes
between, below the new `lo`; the image as of the last sync is then a candidate, `valAt_mem0`). -/
def WinHead (lay : WalLay) (g : SegG) : Prop :=
  ∀ b, lay.wr ≤ b → b < (segBytesX g).length →
    g.om.lo ≤ b ∨ (∃ s, ((0 : w8), s) ∈ ((segBytesX g).getD b (0, [])).2) ∨
      ∃ q ∈ ((segBytesX g).getD b (0, [])).2, q.2 = 0

/-- `lo ≤ wr` (a window opened by a truncate to `wr`) gives `WinHead`. -/
theorem WinHead.of_lo {lay : WalLay} {g : SegG} (h : g.om.lo ≤ lay.wr) : WinHead lay g :=
  fun _ hb _ => .inl (Nat.le_trans h hb)

/-- **A crash leaves the last segment at least `max so z0` long, in a window** (W6 log, twenty-third
session): a window opens by a truncate to `wr` (`cut`'s, `ZeroToEnd`'s: `so, z0 ≤ wr`) or by a write past
the size from an exact tail (`lo` its size, past `wr`); writes do not lower `lo` (`announce`'s `min lo tg`
with `tg` at least the size), a growth neither. The window's crash decoding needs it: a zero a crash
leaves at or past `lo` is past the synced bytes and the frames found (`TailVals`). -/
def WinLo (lay : WalLay) (g : SegG) : Prop := max lay.so lay.z0 ≤ g.om.lo

/-- **A byte written in a resize window, from its least crash size on** (`WinLow`; W6 log,
twenty-fourth session): the stream's byte, each candidate `WinShape` (a byte written past a truncate keeps
the truncate's zero, `cut`'s flush after its truncate; a byte grown over by a write past the size, the
candidates the file had there). Weaker than `ByteOk`'s written case, which has no resize's zero. -/
def WinW (S old : List w8) (rz : List Nat) (b : Nat) (x : ByteG) : Prop :=
  x.1 = S.getD b 0 ∧ ∀ q ∈ x.2, WinShape S old rz b q

theorem WinW.mono_rz {S old : List w8} {rz rz' : List Nat} {b : Nat} {x : ByteG}
    (h : WinW S old rz b x) (hrz : ∀ s ∈ rz, s ∈ rz') : WinW S old rz' b x :=
  ⟨h.1, fun q hq => (h.2 q hq).mono_rz hrz⟩

/-- The stream grows (`Save`'s commit): a byte inside the stream keeps `WinW`. -/
theorem WinW.snoc {S X old : List w8} {rz : List Nat} {b : Nat} {x : ByteG}
    (h : WinW S old rz b x) (hb : b < S.length) : WinW (S ++ X) old rz b x := by
  refine ⟨?_, fun q hq => (h.2 q hq).snoc (.inl hb)⟩
  rw [h.1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hb]

/-- **The bytes of the last segment written in a resize window** (`WinLast`; W6 log, twenty-fourth
session): from the least crash size `lo` to `wr`, `WinW`. Empty when the window opened by a truncate to
`wr` (`lo ≤ wr`, nothing written yet); a write past the size, or `cut`'s flush after its truncate, writes
there. -/
def WinLow (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (lay : WalLay) (g : SegG) : Prop :=
  ∀ b (x : ByteG), g.bs[b]? = some x → g.om.lo ≤ b → b < lay.wr →
    WinW (segStream C Mr d lay.cuts lay.cuts.length) lay.old g.om.rz b x

/-- **The last segment in a resize window** (`WalAbsD.last`'s window branch): `TailWin`, a zero a
crash may leave at each byte from `wr` on (`WinHead`; until the twenty-second session of the W6 log,
`lo ≤ wr`, which a write past the size from an exact tail falsifies; the truncate at `wr`, which
needed it of the size, gets it from the handle instead: `os.truncSup`'s `P`), `WinZero` given F-Z
(`TailZeros lay → WinZero lay g`, `wal-tc17`, finding A of the W1 log's twenty-sixth session: a pending
tail's truncate keeps `old`'s torn values past `wr`; the window's fdatasync takes `WinZero` as a
premise), and `old`
no longer than the largest size a crash may leave (a window opens from an exact tail, `hi = |bs| =
|old|`, and no step before the fdatasync lowers `hi`; `wal-tc12`'s option (b)), `WinLo`, and the bytes
written from `lo` to `wr` (`WinLow`, W6 log, twenty-fourth session). -/
def WinLast (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (lay : WalLay) (g : SegG) : Prop :=
  TailWin C Mr d lay g ∧ WinHead lay g ∧ (TailZeros lay → WinZero lay g) ∧ lay.old.length ≤ g.om.hi ∧
    WinLo lay g ∧ WinLow C Mr d lay g

/-- An exact tail's bytes past `wr` are `old`'s (unwritten), so zero where `old` is (F-Z). -/
theorem TailLast.winZero {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {g : SegG}
    (h : TailLast C Mr d lay g)
    (hZ : ∀ b, lay.z0 ≤ b → b < lay.old.length → lay.old.getD b 0 = 0) : WinZero lay g := by
  obtain ⟨h1, -, h3, -, h5, h6, -⟩ := h
  intro b x hb hx
  have hbl : b < g.bs.length := (List.getElem?_eq_some_iff.1 hx).1
  have hw : decide (b < lay.wr) = false := by simp; omega
  have hs : decide (b < lay.so) = false := by simp; omega
  have hB := h5 b x hx
  rw [hw, hs] at hB
  rw [hB.val_unw]; exact hZ b (by omega) (by omega)

/-- A byte at or past the write position, not synced: its candidates have the window's shape. -/
theorem ByteOk.winShape {S old : List w8} {rz : List Nat} {w s : Bool} {b : Nat} {g : ByteG}
    (h : ByteOk (S.getD b 0) (old.getD b 0) (decide (b < S.length)) w s g) (hs : s = false) :
    ∀ q ∈ g.2, WinShape S old rz b q := by
  subst hs
  obtain ⟨ex, h1, h2, h3, -⟩ := h
  intro q hq
  rw [h1] at hq
  rcases List.mem_cons.1 hq with rfl | hq
  · exact .inl rfl
  · have hb : b < S.length := by
      rcases Nat.lt_or_ge b S.length with hb | hb
      · exact hb
      · have := h3 (by simp; omega)
        subst this; simp at hq
    exact .inr (.inr ⟨hb, (h2 q hq).1, (h2 q hq).2⟩)

/-- A written, unsynced byte's `ByteOk` gives `WinW`. -/
theorem ByteOk.winW {S old : List w8} {rz : List Nat} {s : Bool} {b : Nat} {x : ByteG}
    (h : ByteOk (S.getD b 0) (old.getD b 0) (decide (b < S.length)) true s x) (hs : s = false) :
    WinW S old rz b x :=
  ⟨h.val_w, fun q hq => ByteOk.winShape (w := true) h hs q hq⟩

/-- `TailLast` gives `TailWin`, the segment exact (no candidates past its bytes). -/
theorem TailLast.win {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {g : SegG}
    (h : TailLast C Mr d lay g) (hx : SegExact g) : TailWin C Mr d lay g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hX : segBytesX g = g.bs := segBytesX_of_hi (Nat.le_of_eq hx.2)
  refine ⟨h1, h2, by omega, by omega, fun b x hb _ => h5 b x hb, h6, h7, h8, ?_, ?_⟩
  · rw [hX]; exact Nat.le_of_eq hx.2
  · intro b hb1 hb2 q hq
    rw [hX] at hb2 hq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb2, Option.getD_some] at hq
    exact (h5 b _ (List.getElem?_eq_getElem hb2)).winShape (by simp; omega) q hq

/-- The reader accepts nothing on zeros. -/
theorem decStep_zeros_any (C : WalCodec) (last : Bool) {bs : List w8} {off z : Nat} {c : w32}
    (hbs : bs.drop off = List.replicate z (0#8)) (r : WalRec) (len : Nat) (c' : w32) :
    decStep C last bs off c ≠ .accept r len c' := by
  by_cases hz : z = 0 ∨ 8 ≤ z
  · rw [decStep_zeros C last hz hbs]; intro h; cases h
  · unfold decStep
    simp only [hbs, List.length_replicate]
    rw [if_neg (by omega), if_pos (by omega)]
    intro h; cases h

/-- **Zeros from `off`: the length word there is zero** (`Typ89At`'s first disjunct). -/
theorem typ89At_zeros {bs : List w8} {off z : Nat} (hbs : bs.drop off = List.replicate z (0#8)) :
    Typ89At bs off := by
  refine .inl fun j _ => ?_
  have := congrArg (fun l => l.getD j 0) hbs
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_replicate] at this
  rw [List.getD_eq_getElem?_getD, this]
  split <;> rfl

/-- **Zeros from `off`: `PendStopW` with no run.** -/
theorem pendStopW_zeros {C : WalCodec} {Mr : WalMarshal} {bs : List w8} {off z : Nat} {c : w32}
    {T : WalRec → Prop} (hbs : bs.drop off = List.replicate z (0#8)) : PendStopW C Mr bs off c T :=
  pendStopW_nil (decStep_zeros_any C true hbs) (typ89At_zeros hbs)

theorem drop_eq_replicate_of_zeros {old : List w8} {z : Nat}
    (h : ∀ b, z ≤ b → b < old.length → old.getD b 0 = 0) :
    old.drop z = List.replicate (old.length - z) (0#8) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_drop] at h1
    simp only [List.getElem_drop, List.getElem_replicate]
    have hb := h (z + i) (by omega) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hb
    exact hb

/-- **`tailStop`'s target from the layout's own** (`oldTgt`: nothing to read in zeros). -/
theorem pendStopW_oldTgt {C : WalCodec} {Mr : WalMarshal} {lay : WalLay} {c : w32}
    (h : PendStopW C Mr lay.old lay.z0 c (walTgt lay.tgt)) : PendStopW C Mr lay.old lay.z0 c (walTgt (oldTgt lay)) := by
  unfold oldTgt
  split
  · rename_i hz
    exact pendStopW_zeros (drop_eq_replicate_of_zeros hz)
  · exact h

/-- **The static relation of the WAL `d` and its layout `lay`**, the WAL directory's entries being
`ents` (plan §2.1). -/
structure WalAbsD (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (lay : WalLay) (ents : Ents) :
    Prop where
  /-- The directory's `.wal` entries are the named segments, in name order. -/
  names : walInos ents = lay.segs.map (·.ino) ∧ (lay.segs.map (·.name)).Pairwise (fun a b => go.GoStringLt a b)
  /-- The cuts: increasing cut positions (`walCutPos`) of the history; the last named segment is
  the last segment. -/
  cuts : (∀ b ∈ lay.cuts, walCutPos (histM d) b) ∧ lay.cuts.Pairwise (· < ·) ∧
    lay.first + lay.segs.length = lay.cuts.length + 1
  /-- The name bound (W4a.2): a segment starting at `b` is named with an index above every entry
  index before `b`; the index a `uint64` (`walFileName` keeps it modulo `2^64`: `Create` names its
  segment with 0, a cut with `max(w.enti, w.snapi) + 1`, below `2^64` by the handle's bound). -/
  nameBound : ∀ k (g : SegG), lay.segs[k]? = some g → ∃ sq ix : Nat,
    g.name = walFileName sq ix ∧ ix < 2 ^ 64 ∧ (0 < lay.first + k → walLastIdx ((histM d).take (segStart lay.cuts (lay.first + k))) + 1 ≤ ix)
  /-- What `Open` reads from, and what was purged. -/
  cut : d.cut = segStart lay.cuts lay.first ∧ (0 < lay.first → d.cut ≤ d.pur)
  /-- Each segment's `OsMeta` half: its size is its bytes', no sync cut, a crash leaves it with
  a size around it (`lo ≤ |bs| ≤ hi`); exactly its size (`SegExact`) but for the last segment, whose
  resizes (`cut`'s truncate, `ReadAll`'s `ZeroToEnd`) announce other sizes until the fdatasync after
  them (I3b). -/
  metas : ∀ g ∈ lay.segs, g.om.size = g.bs.length ∧ g.om.cut = none ∧ g.om.lo ≤ g.bs.length ∧
    g.bs.length ≤ g.om.hi ∧ (lay.segs.getLast? = some g ∨ SegExact g)
  /-- Every named segment but the last holds exactly its frames, durable. -/
  intact : ∀ k (g : SegG), k + 1 < lay.segs.length → lay.segs[k]? = some g →
    g.bs = (segStream C Mr d lay.cuts (lay.first + k)).map durB
  /-- The last segment: its stream up to `wr`, `old` past it, durable below `so`; while a resize
  window is open on it (`¬ SegExact g`, I3b: from a resize's first step to the fdatasync after it),
  only the bytes below `wr`, the segment no longer than `old` and at least `wr` long
  (`TailWin`), a zero a crash may leave from `wr` on (`WinHead`), the bytes from `wr` on zero given F-Z
  (`WinZero`) and `|old| ≤ hi` (`WinLast`). -/
  last : ∀ g, lay.segs.getLast? = some g →
    (SegExact g → TailLast C Mr d lay g) ∧ (¬ SegExact g → WinLast C Mr d lay g)
  /-- The synced operations' frames, in the last segment, are synced. -/
  synced : d.m ≤ d.H.length ∧
    (recFrames C ((segRecs C Mr { d with H := d.H.take d.m } lay.cuts).getD lay.cuts.length [])).length
      ≤ lay.so
  /-- Every segment but the last is synced (`cut` fdatasyncs a segment before it starts the next). -/
  lastSynced : segStart lay.cuts lay.cuts.length ≤ d.m
  /-- Every record fits a frame. -/
  fit : RecsFit C (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts))
  /-- Nothing appended this generation: the reader of the last file, after its frames (at the
  chain's CRC after all the WAL's records), accepts at most a run of entry records (a torn `Save`'s),
  then nothing or a record of type 0 (a torn `Type` byte), every record after it of type 0 or an
  encoding (`PendStopW`, W1 Type bytes §15.0). -/
  tailStop : lay.z0 = (segStream C Mr d lay.cuts lay.cuts.length).length →
    PendStopW C Mr lay.old lay.z0
      (WalEnc.chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts))) (walTgt (oldTgt lay))
  /-- There is a segment (`Create` makes the first; a purge keeps the last). -/
  nonempty : lay.segs ≠ []
  /-- Every cut past the history's start (`walCutPos` allows 0): a cut follows a `Save` that wrote a
  record (`cut.spec`'s `0 < |H|`), and a crash keeps the cuts. `ReadAll` from a cut file reads past a
  nonempty prefix (`readAll_success`). -/
  cutPos : ∀ b ∈ lay.cuts, 0 < b
  /-- The sequence numbers (`notes/bounds-plan.md`, "The WAL's segment sequence"): segment `k` is named
  with sequence `lay.first + k` (`Create` names its segment `0`, `cut` `w.seq() + 1`, a crash drops a
  prefix and raises `first` as much); so the last segment's is `|lay.cuts|` (`cuts`), at most the
  history's length (`cutPos`), which the invariant's step bound bounds (`walStepsLb`). -/
  seqName : ∀ k (g : SegG), lay.segs[k]? = some g → ∃ ix : Nat, g.name = walFileName (lay.first + k) ix
  /-- (TORN) While nothing is appended this generation, the old tail's target comes from the pre-crash
  history (`TgtPre`). -/
  tgtPre : NoAppend C Mr d lay → TgtPre Mr d lay
  /-- The first segment, while not purged, is `Create`'s: named with index 0 (`walName(0, 0)`, `wal.go:159`;
  `cut` appends at `k ≥ 1`, a purge raises `first`; hNS H7 N1 Gap 1, what `Unsaved`'s `index != 0` test reads). -/
  nameZero : lay.first = 0 → ∀ g, lay.segs[0]? = some g → ∃ sq, g.name = walFileName sq 0

/-- `WalAbsD` does not read the removed segments (`pg`). -/
theorem WalAbsD.setPg {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (h : WalAbsD C Mr d lay ents) (x : List SegG) : WalAbsD C Mr d { lay with pg := x } ents :=
  ⟨h.names, h.cuts, h.nameBound, h.cut, h.metas, h.intact, h.last, h.synced, h.lastSynced, h.fit,
    h.tailStop, h.nonempty, h.cutPos, h.seqName, h.tgtPre, h.nameZero⟩

/-- `WalAbsD` reads the read position only through `cut`. -/
theorem WalAbsD.setCut {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (h : WalAbsD C Mr d lay ents) {c : Nat} (hc : c = segStart lay.cuts lay.first)
    (hp : 0 < lay.first → c ≤ d.pur) : WalAbsD C Mr { d with cut := c } lay ents :=
  ⟨h.names, h.cuts, h.nameBound, ⟨hc, hp⟩, h.metas, h.intact, h.last, h.synced, h.lastSynced, h.fit,
    h.tailStop, h.nonempty, h.cutPos, h.seqName, h.tgtPre, h.nameZero⟩

/-- **The last segment's facts, no resize window open on it.** -/
theorem WalAbsD.lastEx {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (h : WalAbsD C Mr d lay ents) (hex : TailExact lay) (g : SegG) (hg : lay.segs.getLast? = some g) :
    TailLast C Mr d lay g :=
  (h.last g hg).1 (hex g hg)

/-- A strictly increasing list of numbers in `(m, N]` has at most `N - m` elements. -/
theorem length_le_of_pairwise_lt : ∀ {l : List Nat} {m N : Nat}, m ≤ N → l.Pairwise (· < ·) →
    (∀ b ∈ l, m < b ∧ b ≤ N) → l.length + m ≤ N
  | [], _, _, hmN, _, _ => by simp; omega
  | a :: t, m, N, _, hp, hb => by
    have ha := hb a (List.mem_cons_self ..)
    have ih := length_le_of_pairwise_lt (m := a) (N := N) ha.2 (List.pairwise_cons.1 hp).2
      (fun b hbt => ⟨(List.pairwise_cons.1 hp).1 b hbt, (hb b (List.mem_cons_of_mem _ hbt)).2⟩)
    simp only [List.length_cons]
    omega

/-- **The cuts are at most the history's length** (positive, increasing cut positions). -/
theorem WalAbsD.cuts_le {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (h : WalAbsD C Mr d lay ents) : lay.cuts.length ≤ d.H.length := by
  have := length_le_of_pairwise_lt (m := 0) (N := d.H.length) (Nat.zero_le _) h.cuts.2.1 (fun b hb => by
    refine ⟨h.cutPos b hb, ?_⟩
    rcases h.cuts.1 b hb with h0 | ⟨hh, es, hb', -⟩ | ⟨m, al, hb'⟩
    · omega
    · rcases Nat.lt_or_ge (b - 1) (histM d).length with h1 | h1
      · simp only [histM, histN_length] at h1; omega
      · rw [List.getElem?_eq_none h1] at hb'; cases hb'
    · rcases Nat.lt_or_ge (b - 1) (histM d).length with h1 | h1
      · simp only [histM, histN_length] at h1; omega
      · rw [List.getElem?_eq_none h1] at hb'; cases hb')
  omega

/-- **The last segment's sequence number is the number of cuts** (`seqName`), at most the history's
length. -/
theorem WalAbsD.tailSeq {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (h : WalAbsD C Mr d lay ents) (g : SegG) (hg : lay.segs.getLast? = some g) :
    (∃ ix, g.name = walFileName lay.cuts.length ix) ∧ lay.cuts.length ≤ d.H.length := by
  refine ⟨?_, h.cuts_le⟩
  have hne : lay.segs ≠ [] := h.nonempty
  have hk : lay.segs[lay.segs.length - 1]? = some g := by
    rw [List.getLast?_eq_getElem?] at hg; exact hg
  obtain ⟨ix, hix⟩ := h.seqName _ g hk
  refine ⟨ix, ?_⟩
  have hl := h.cuts.2.2
  have hpos : 0 < lay.segs.length := List.length_pos_iff.2 hne
  rw [hix]; congr 1; omega

/-- **The last segment's facts below `wr`**, a resize window open on it or not. -/
theorem WalAbsD.lastWin {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (h : WalAbsD C Mr d lay ents) (g : SegG) (hg : lay.segs.getLast? = some g) :
    TailWin C Mr d lay g := by
  by_cases hx : SegExact g
  · exact ((h.last g hg).1 hx).win hx
  · exact ((h.last g hg).2 hx).1

/-- **A crash may leave a zero from the write position on, in a window** (`WalAbsD.last`'s `WinHead`). -/
theorem WalAbsD.winHead {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (h : WalAbsD C Mr d lay ents) (g : SegG) (hg : lay.segs.getLast? = some g) (hx : ¬ SegExact g) :
    WinHead lay g :=
  ((h.last g hg).2 hx).2.1

/-- **`old` is no longer than a window's `hi`** (`WalAbsD.last`'s window branch). -/
theorem WalAbsD.oldHi {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (h : WalAbsD C Mr d lay ents) (g : SegG) (hg : lay.segs.getLast? = some g) (hx : ¬ SegExact g) :
    lay.old.length ≤ g.om.hi :=
  ((h.last g hg).2 hx).2.2.2.1

/-- **A window's least crash size is past the synced bytes and the frames found** (`WinLo`). -/
theorem WalAbsD.winLo {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (h : WalAbsD C Mr d lay ents) (g : SegG) (hg : lay.segs.getLast? = some g) (hx : ¬ SegExact g) :
    WinLo lay g :=
  ((h.last g hg).2 hx).2.2.2.2.1

/-- **The bytes written in a window, from `lo` to `wr`** (`WalAbsD.last`'s `WinLow`). -/
theorem WalAbsD.winLow {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (h : WalAbsD C Mr d lay ents) (g : SegG) (hg : lay.segs.getLast? = some g) (hx : ¬ SegExact g) :
    WinLow C Mr d lay g :=
  ((h.last g hg).2 hx).2.2.2.2.2

/-- **The last segment's bytes below the write position**, window or not (W6 log, twenty-fourth
session): below the least crash size `lo`, `ByteOk`; from `lo` on (in a window only: an exact tail's `lo`
is its length), past the synced bytes and the frames found, `WinW`. -/
theorem WalAbsD.low {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (h : WalAbsD C Mr d lay ents) (g : SegG) (hg : lay.segs.getLast? = some g) (b : Nat) (x : ByteG)
    (hb : g.bs[b]? = some x) (hbw : b < lay.wr) :
    (b < g.om.lo ∧ ByteOk ((segStream C Mr d lay.cuts lay.cuts.length).getD b 0) (lay.old.getD b 0)
        (decide (b < (segStream C Mr d lay.cuts lay.cuts.length).length)) (decide (b < lay.wr))
        (decide (b < lay.so)) x) ∨
      (g.om.lo ≤ b ∧ max lay.so lay.z0 ≤ b ∧
        WinW (segStream C Mr d lay.cuts lay.cuts.length) lay.old g.om.rz b x) := by
  by_cases hx : SegExact g
  · have hbl : b < g.bs.length := (List.getElem?_eq_some_iff.1 hb).1
    exact .inl ⟨by rw [hx.1]; exact hbl, ((h.last g hg).1 hx).2.2.2.2.1 b x hb⟩
  · by_cases hlo : b < g.om.lo
    · exact .inl ⟨hlo, (h.lastWin g hg).2.2.2.2.1 b x hb hlo⟩
    · have hwl := h.winLo g hg hx
      unfold WinLo at hwl
      exact .inr ⟨by omega, by omega, h.winLow g hg hx b x hb (by omega) hbw⟩

/-- **A byte below the write position, past the synced bytes, has `WinW`** (any stamps known
`rz'` above the tail's): `WalAbsD.low`'s two cases. What a step that lowers `lo` below the write position
(a truncate to `wr`) or writes there gives `WinLow` from. -/
theorem WalAbsD.lowW {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (h : WalAbsD C Mr d lay ents) (g : SegG) (hg : lay.segs.getLast? = some g) (b : Nat) (x : ByteG)
    (hb : g.bs[b]? = some x) (hbw : b < lay.wr) (hso : lay.so ≤ b) {rz' : List Nat}
    (hrz : ∀ s ∈ g.om.rz, s ∈ rz') :
    WinW (segStream C Mr d lay.cuts lay.cuts.length) lay.old rz' b x := by
  rcases h.low g hg b x hb hbw with ⟨-, hB⟩ | ⟨-, -, hW⟩
  · rw [show decide (b < lay.wr) = true from decide_eq_true hbw,
      show decide (b < lay.so) = false from decide_eq_false (by omega)] at hB
    exact ByteOk.winW (rz := rz') hB rfl
  · exact hW.mono_rz hrz

/-- **The tail's least crash size is past the synced bytes and the frames found**, window or not (an
exact tail's is its length, at least `wr`). -/
theorem WalAbsD.winLo_any {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (h : WalAbsD C Mr d lay ents) (g : SegG) (hg : lay.segs.getLast? = some g) : WinLo lay g := by
  by_cases hx : SegExact g
  · obtain ⟨h1, -, h3, h4, -, h6, -⟩ := (h.last g hg).1 hx
    unfold WinLo; rw [hx.1]; omega
  · exact h.winLo g hg hx

/-- **`old` is no longer than the tail's `hi`**, window or not (an exact tail is as long as `old`). -/
theorem WalAbsD.oldHi_any {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (h : WalAbsD C Mr d lay ents) (g : SegG) (hg : lay.segs.getLast? = some g) :
    lay.old.length ≤ g.om.hi := by
  by_cases hx : SegExact g
  · obtain ⟨-, -, h3, -⟩ := (h.last g hg).1 hx
    rw [← h3, hx.2]; exact Nat.le_refl _
  · exact h.oldHi g hg hx

/-- **A window's bytes past the write position are zero-valued**, given F-Z (`WalAbsD.last`'s
`WinZero`). -/
theorem WalAbsD.winZero {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (h : WalAbsD C Mr d lay ents) (g : SegG) (hg : lay.segs.getLast? = some g) (hx : ¬ SegExact g)
    (hZ : TailZeros lay) : WinZero lay g :=
  ((h.last g hg).2 hx).2.2.1 hZ

/-- **The last segment's bytes past the write position are zero-valued**, given F-Z (`TailZeros`). -/
theorem WalAbsD.zeroPast {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (h : WalAbsD C Mr d lay ents) (g : SegG) (hg : lay.segs.getLast? = some g)
    (hZ : ∀ b, lay.z0 ≤ b → b < lay.old.length → lay.old.getD b 0 = 0) : WinZero lay g := by
  by_cases hx : SegExact g
  · exact ((h.last g hg).1 hx).winZero hZ
  · exact h.winZero g hg hx hZ

/-- **Every segment's `OsMeta` half exact**, no resize window open on the last (the form of
`metas` before I3b). -/
theorem WalAbsD.metasEx {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (h : WalAbsD C Mr d lay ents) (hex : TailExact lay) (g : SegG) (hg : g ∈ lay.segs) :
    g.om.size = g.bs.length ∧ g.om.cut = none ∧ g.om.lo = g.bs.length ∧ g.om.hi = g.bs.length := by
  obtain ⟨h1, h2, -, -, h5⟩ := h.metas g hg
  have : SegExact g := by rcases h5 with h5 | h5; exact hex g h5; exact h5
  exact ⟨h1, h2, this.1, this.2⟩

/-- The last segment's `OsMeta` and bytes decide whether a window is open: two layouts with the same
last segment are exact together. -/
theorem tailExact_of_last {lay lay' : WalLay} (h : lay'.segs.getLast? = lay.segs.getLast?)
    (hex : TailExact lay) : TailExact lay' := fun g hg => hex g (h ▸ hg)

/-- A segment whose `OsMeta` half is exact satisfies `metas`' last clause. -/
theorem segExact_metas {g : SegG} {lay : WalLay} (h : SegExact g) :
    lay.segs.getLast? = some g ∨ SegExact g := Or.inr h

/-! ## W1 over the ghost candidates -/

/-- **The bytes of a frame core `[o, o + len)` the proof uses W1 of**: all but bytes 8-9 (in every frame
the WAL writes, the record's `Type` field: its tag and one-byte varint; a torn type is handled by the
proof, `TailCrashPure.lean`'s `tail_decodeB`). The proof's own copy of the byte set of W1's narrower
clause (design §43.1, `W1Bytes`), not trusted: `w1G_of_W1` alone reads W1. -/
def W1BytesG (o len b : Nat) : Prop := o ≤ b ∧ b < o + len ∧ b ≠ o + 8 ∧ b ≠ o + 9

/-- W1's moment clause (`W1.lean`) over a set of bytes `B`: the values `v` of the bytes in `B` are those of the candidates `cs`
as of one moment (the last sync, or a change `n > 0` by which each of them had been changed). -/
def AsOfWB (cs : Nat → Cands) (v : Nat → w8) (B : Nat → Prop) : Prop :=
  (∀ b, B b → v b = valAt (cs b) 0) ∨
  ∃ n, 0 < n ∧ ∀ b, B b → ∃ p, latestAt (cs b) n = some p ∧ v b = p.1 ∧ 0 < p.2

omit [GooseExts] in
/-- `AsOfWB` reads `cs` and `v` only on `B`. -/
theorem AsOfWB.congr {cs cs' : Nat → Cands} {v v' : Nat → w8} {B : Nat → Prop}
    (hcs : ∀ b, B b → cs b = cs' b) (hv : ∀ b, B b → v b = v' b)
    (h : AsOfWB cs v B) : AsOfWB cs' v' B := by
  rcases h with h | ⟨n, hn, h⟩
  · left; intro b hb; rw [← hcs b hb, ← hv b hb]; exact h b hb
  · right; refine ⟨n, hn, fun b hb => ?_⟩
    obtain ⟨p, hp, hvp, hp0⟩ := h b hb
    exact ⟨p, hcs b hb ▸ hp, hv b hb ▸ hvp, hp0⟩

omit [GooseExts] in
/-- **`AsOfWB`'s weak form**: as of the last sync, or each byte `valAt (cs b) n` with some candidate
stamped in `(0, n]`. -/
theorem AsOfWB.weak {cs : Nat → Cands} {v : Nat → w8} {B : Nat → Prop}
    (h : AsOfWB cs v B) :
    (∀ b, B b → v b = valAt (cs b) 0) ∨
    ∃ n, 0 < n ∧ ∀ b, B b → v b = valAt (cs b) n ∧ ∃ q ∈ cs b, 0 < q.2 ∧ q.2 ≤ n := by
  rcases h with h | ⟨n, hn, h⟩
  · exact Or.inl h
  · right; refine ⟨n, hn, fun b hb => ?_⟩
    obtain ⟨p, hp, hvp, hp0⟩ := h b hb
    obtain ⟨hpm, hpn⟩ := latestAt_mem hp
    exact ⟨by rw [valAt_latestAt, hp, hvp]; rfl, p, hpm, hp0, hpn⟩

/-- W1's clause over the ghost candidates: the image bytes `img` of `[o, o + len)` but bytes 8-9 (`W1BytesG`)
against the bytes `bs`' candidates. -/
def AsOfOneG (bs : List ByteG) (img : List w8) (o len : Nat) : Prop :=
  AsOfWB (fun b => (bs.getD b (0, [])).2) (fun b => img.getD b 0) (W1BytesG o len)

/-- **W1 over a crashed WAL directory**, from the ghost candidates: its `.wal` files `js` (in name
order), their images `img`, read from any of them on with a fresh reader; a file that is a segment
the invariant knows (`bsOf i = some bs`) has every accepted frame whose core lies in `bs` (`wal-tc3`;
was: the whole image no longer than `bs`) as of one change of `bs`' candidates, but bytes 8-9 of the
core (`AsOfOneG`). (The image may be longer
than the bytes the invariant knows in a resize window, I3b: a frame past them is the state's, which the
ghost state does not see.) -/
def W1G (C : WalCodec) (js : List Ino) (img : Ino → List w8) (bsOf : Ino → Option (List ByteG)) :
    Prop :=
  ∀ k, ∀ p ∈ acceptsFiles C ((js.drop k).map img) 0#32, ∀ i bs, (js.drop k)[p.1]? = some i →
    bsOf i = some bs → p.2 + frameCore (img i) p.2 ≤ bs.length →
      AsOfOneG bs (img i) p.2 (frameCore (img i) p.2)

/-- The ghost bytes of the segment of inode `i`, if it is one of the layout's, with the candidates
its `OsMeta` knows past them (`segBytesX`). -/
def segBytesOf (lay : WalLay) (i : Ino) : Option (List ByteG) :=
  (lay.segs.find? (fun g => decide (g.ino = i))).map segBytesX

/-- The image of a file a crash left (empty if none). -/
def imgOf (fo : Option Fs.OsFile) : List w8 := (fo.map Fs.OsFile.contents).getD []

theorem segBytesOf_some {lay : WalLay} {i : Ino} {bs : List ByteG} (h : segBytesOf lay i = some bs) :
    ∃ g ∈ lay.segs, g.ino = i ∧ segBytesX g = bs := by
  unfold segBytesOf at h
  cases hf : lay.segs.find? (fun g => decide (g.ino = i)) with
  | none => simp [hf] at h
  | some g =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    exact ⟨g, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, h⟩

/-- `segBytesOf_some` for a layout whose segments are exact (`om.hi ≤ |bs|`). -/
theorem segBytesOf_some_ex {lay : WalLay} {i : Ino} {bs : List ByteG}
    (hex : ∀ g ∈ lay.segs, g.om.hi ≤ g.bs.length) (h : segBytesOf lay i = some bs) :
    ∃ g ∈ lay.segs, g.ino = i ∧ g.bs = bs := by
  obtain ⟨g, hg, hi, he⟩ := segBytesOf_some h
  exact ⟨g, hg, hi, by rw [← he, segBytesX_of_hi (hex g hg)]⟩

theorem contents_getD (f : Fs.OsFile) (b : Nat) (hb : b < f.size) : f.contents.getD b 0 = f.cache b := by
  simp [Fs.OsFile.contents, List.getD_eq_getElem?_getD, hb]

/-- **W1 over the state gives W1 over the ghost candidates** of a WAL directory's segments: the
crashed tree is the state's, each segment's image no larger than its bytes the invariant knows, its
candidates in the old state the ghost ones. -/
theorem w1G_of_W1 (C : WalCodec) (st st' : Fs.OsState) (m' : Tree) (lay : WalLay)
    (hw1 : W1 C st st') (htree : st'.fs.treeDur = m')
    (hsegs : ∀ g ∈ lay.segs,
      ∃ f, st.fs.files !! g.ino = some f ∧
        ∀ b (y : ByteG), (segBytesX g)[b]? = some y → f.cand b = y.2) :
    W1G C (walInos (entsOf m' lay.j)) (fun i => imgOf (st'.fs.files !! i)) (segBytesOf lay) := by
  intro k p hp i bs hi hbs hsz
  obtain ⟨g, hg, rfl, rfl⟩ := segBytesOf_some hbs
  obtain ⟨f, hf, hcand⟩ := hsegs g hg
  obtain ⟨x, hx, hb⟩ := acceptsFiles_bound C _ _ p hp
  rw [List.getElem?_map, hi] at hx
  simp only [Option.map_some, Option.some.injEq] at hx
  subst hx
  cases hm : m' !! lay.j with
  | none =>
    have : walInos (entsOf m' lay.j) = [] := by
      simp [entsOf, hm, walInos, walNames, GMap.toList]
    rw [this] at hi; simp at hi
  | some d =>
    have hent : entsOf m' lay.j = d := by simp [entsOf, hm]
    rw [hent] at hp hi
    cases hf' : st'.fs.files !! g.ino with
    | none =>
      simp only [hf', imgOf, Option.map_none, Option.getD_none, List.length_nil] at hb
      unfold frameCore at hb; omega
    | some f' =>
      have hfun : (fun i => imgOf (st'.fs.files !! i)) = contentsOf st'.fs.files := rfl
      have h1 := hw1 lay.j d (by rw [htree]; exact hm) k p (by rw [← hfun]; exact hp)
        g.ino f f' hi hf hf'
      have hfs : ((((walInos d).drop k).map (contentsOf st'.fs.files)).getD p.1 []) =
          imgOf (st'.fs.files !! g.ino) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, hi]; rfl
      rw [hfs] at h1
      simp only [hf', imgOf, Option.map_some, Option.getD_some] at hb h1 ⊢
      have hlen : f'.contents.length = f'.size := by simp [Fs.OsFile.contents]
      have hbyte : ∀ b, p.2 ≤ b → b < p.2 + frameCore f'.contents p.2 →
          f'.contents.getD b 0 = f'.cache b ∧ ((segBytesX g).getD b (0, [])).2 = f.cand b := by
        intro b h1 h2
        have hbs : b < f'.size := by omega
        refine ⟨contents_getD f' b hbs, ?_⟩
        have hbl : b < (segBytesX g).length := by
          simp only [hf', imgOf, Option.map_some, Option.getD_some] at hsz; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbl]
        exact (hcand b _ (List.getElem?_eq_getElem hbl)).symm
      have h1' : AsOfWB f.cand f'.cache (W1BytesG p.2 (frameCore f'.contents p.2)) := h1
      exact AsOfWB.congr (fun b hb => (hbyte b hb.1 hb.2.1).2.symm)
        (fun b hb => (hbyte b hb.1 hb.2.1).1.symm) h1'

/-! ## The layout as of the last directory sync (unit `locks`, session 7) -/

/-- **The layout as of the last directory sync**: `lay` with the removed-not-durable segments `pg` put
back in front (nothing removed since: `pg := []`). -/
def unpurge (pg : List SegG) (lay : WalLay) : WalLay :=
  { lay with first := lay.first - pg.length, segs := pg ++ lay.segs, pg := [] }

/-- The WAL with its read position at the full layout's first segment. -/
def walFullD (d : WalDur) (pg : List SegG) (lay : WalLay) : WalDur :=
  { d with cut := segStart lay.cuts (lay.first - pg.length) }

@[simp] theorem unpurge_cuts (pg : List SegG) (lay : WalLay) : (unpurge pg lay).cuts = lay.cuts := rfl
@[simp] theorem unpurge_segs (pg : List SegG) (lay : WalLay) : (unpurge pg lay).segs = pg ++ lay.segs := rfl
@[simp] theorem unpurge_first (pg : List SegG) (lay : WalLay) :
    (unpurge pg lay).first = lay.first - pg.length := rfl
@[simp] theorem unpurge_jr (pg : List SegG) (lay : WalLay) : (unpurge pg lay).jr = lay.jr := rfl
@[simp] theorem unpurge_nm (pg : List SegG) (lay : WalLay) : (unpurge pg lay).nm = lay.nm := rfl
@[simp] theorem unpurge_j (pg : List SegG) (lay : WalLay) : (unpurge pg lay).j = lay.j := rfl
@[simp] theorem unpurge_old (pg : List SegG) (lay : WalLay) : (unpurge pg lay).old = lay.old := rfl
@[simp] theorem unpurge_wr (pg : List SegG) (lay : WalLay) : (unpurge pg lay).wr = lay.wr := rfl
@[simp] theorem unpurge_so (pg : List SegG) (lay : WalLay) : (unpurge pg lay).so = lay.so := rfl
@[simp] theorem unpurge_z0 (pg : List SegG) (lay : WalLay) : (unpurge pg lay).z0 = lay.z0 := rfl
@[simp] theorem unpurge_pg (pg : List SegG) (lay : WalLay) : (unpurge pg lay).pg = [] := rfl

theorem unpurge_nil {lay : WalLay} (h : lay.pg = []) : unpurge [] lay = lay := by
  cases lay; simp only [unpurge] at h ⊢; subst h; simp

/-- The full layout's last segment is the layout's (it has one). -/
theorem unpurge_getLast? (pg : List SegG) {lay : WalLay} (hne : lay.segs ≠ []) :
    (unpurge pg lay).segs.getLast? = lay.segs.getLast? := by
  simp only [unpurge_segs]
  rw [List.getLast?_append]
  cases h' : lay.segs.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 h') hne
  | some _ => simp

@[simp] theorem walFullD_H (d : WalDur) (pg : List SegG) (lay : WalLay) : (walFullD d pg lay).H = d.H := rfl
@[simp] theorem walFullD_m (d : WalDur) (pg : List SegG) (lay : WalLay) : (walFullD d pg lay).m = d.m := rfl
@[simp] theorem walFullD_pur (d : WalDur) (pg : List SegG) (lay : WalLay) :
    (walFullD d pg lay).pur = d.pur := rfl
@[simp] theorem walFullD_unl (d : WalDur) (pg : List SegG) (lay : WalLay) :
    (walFullD d pg lay).unl = d.unl := rfl
@[simp] theorem walFullD_metadata (d : WalDur) (pg : List SegG) (lay : WalLay) :
    (walFullD d pg lay).metadata = d.metadata := rfl
@[simp] theorem walFullD_named (d : WalDur) (pg : List SegG) (lay : WalLay) :
    (walFullD d pg lay).named = d.named := rfl
@[simp] theorem walFullD_sized (d : WalDur) (pg : List SegG) (lay : WalLay) :
    (walFullD d pg lay).sized = d.sized := rfl

theorem walFullD_nil {d : WalDur} {lay : WalLay} (h : d.cut = segStart lay.cuts lay.first) :
    walFullD d [] lay = d := by
  cases d; simp only [walFullD, List.length_nil, Nat.sub_zero] at h ⊢; rw [h]

/-- The crash does not read the read position. -/
theorem walCrash_walFullD (d : WalDur) (pg : List SegG) (lay : WalLay) (o : Option WalDur) :
    walCrash (walFullD d pg lay) o ↔ walCrash d o := Iff.rfl

/-! ## The crash condition -/

/-- The last segment's records. -/
def lastSegRecs (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (cuts : List Nat) : List WalRec :=
  (segRecs C Mr d cuts).getD cuts.length []

/-- **The crash target of a tail written this generation** (TORN): past the image `I`'s frames, the records of
the last segment's intended records `d` has past `I`'s; none if nothing was appended this generation (the
reader then reads only type-0 records past the torn head, `crashTo_tailL`). -/
def crashTgtL (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (lay : WalLay) (I : List (WalOpG WalEnt)) :
    List WalRec :=
  if lay.z0 = (segStream C Mr d lay.cuts lay.cuts.length).length then []
  else (lastSegRecs C Mr d lay.cuts).drop (lastSegRecs C Mr { d with H := I } lay.cuts).length

open Classical in
/-- **The records a crash may leave past the torn head** (TORN, `CrashTo`'s target), at the image `I`: the old
tail's (`oldTgt`) while nothing was appended this generation, else `d`'s last-segment records past `I`'s. -/
def crashTgtR (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (lay : WalLay) (I : List (WalOpG WalEnt)) :
    List WalRec :=
  if NoAppend C Mr d lay then oldTgt lay else crashTgtL C Mr d lay I

theorem crashTgtR_noApp {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {I : List (WalOpG WalEnt)}
    (h : NoAppend C Mr d lay) : crashTgtR C Mr d lay I = oldTgt lay := by
  unfold crashTgtR; simp [h]

theorem crashTgtR_app {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {I : List (WalOpG WalEnt)}
    (h : ¬ NoAppend C Mr d lay) : crashTgtR C Mr d lay I = crashTgtL C Mr d lay I := by
  unfold crashTgtR; simp [h]

/-- `crashTgtR` as a target. -/
def crashTgt (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (lay : WalLay) :
    List (WalOpG WalEnt) → WalRec → Prop :=
  fun I => walTgt (crashTgtR C Mr d lay I)

/-- `crashTgt` reads the layout through `z0`, `old`, `tgt` and the cuts. -/
theorem crashTgt_congr {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay lay' : WalLay}
    (hz0 : lay'.z0 = lay.z0) (hold : lay'.old = lay.old) (htgt : lay'.tgt = lay.tgt)
    (hcuts : lay'.cuts = lay.cuts) : crashTgt C Mr d lay' = crashTgt C Mr d lay := by
  have e : oldTgt lay' = oldTgt lay := by unfold oldTgt TailZeros; rw [hz0, hold, htgt]
  funext I
  unfold crashTgt crashTgtR NoAppend crashTgtL lastSegRecs segStream
  rw [e, hz0, hcuts]

/-- **Nothing appended: the crash target is the old tail's.** -/
theorem crashTgt_of_old {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {I : List (WalOpG WalEnt)}
    (h : NoAppend C Mr d lay) (y : WalRec) (hy : walTgt (oldTgt lay) y) : crashTgt C Mr d lay I y := by
  unfold crashTgt; rw [crashTgtR_noApp h]; exact hy

/-- **What a crash of the WAL `d` with the layout `lay` must leave** (plan §2.2), the crashed tree
being `m'` and the files `fo`: the WAL directory absent, only if `d` is not `named`; or present, its
`.wal` files the named segments from the `q`-th on, and an image `I` of the history
(`walImg d.H d.m I`, at least the last segment's start, so the cuts stay) such that, the WAL being
`d` with history `I` (`d'`): each kept segment but the last holds exactly `d'`'s frames of it; the
last starts with `d'`'s frames of it, and the reader stops after them (at the chain's CRC after
`d'`'s records); the first kept segment starts at most at `min d.pur |I|`. (So a fresh reader from
the first kept file reads `d'`'s records after the purged ones: `crashTo_decode`.) -/
def CrashTo (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (lay : WalLay) (m' : Tree)
    (fo : Ino → Option Fs.OsFile) (T : List (WalOpG WalEnt) → WalRec → Prop := crashTgt C Mr d lay) : Prop :=
  (d.named = false ∧ m'.entry lay.jr lay.nm = none) ∨
  ∃ (q : Nat) (I : List (WalOpG WalEnt)),
    m'.entry lay.jr lay.nm = some (.dir lay.j) ∧ q < lay.segs.length ∧
    walInos (entsOf m' lay.j) = (lay.segs.drop q).map (·.ino) ∧
    walImgS d.H d.m I ∧ segStart lay.cuts lay.cuts.length ≤ I.length ∧
    segStart lay.cuts (lay.first + q) ≤ min d.pur I.length ∧
    (∀ k (g : SegG), (lay.segs.drop q)[k]? = some g → lay.first + q + k < lay.cuts.length →
      imgOf (fo g.ino) = segStream C Mr { d with H := I } lay.cuts (lay.first + q + k)) ∧
    (∀ g, lay.segs.getLast? = some g →
      let S := segStream C Mr { d with H := I } lay.cuts lay.cuts.length
      S <+: imgOf (fo g.ino) ∧ PendStopW C Mr (imgOf (fo g.ino)) S.length
        (WalEnc.chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM { d with H := I }) lay.cuts)))
        (T I))

/-- **`CrashTo` under a weaker target.** -/
theorem CrashTo.mono {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {m' : Tree}
    {fo : Ino → Option Fs.OsFile} {T T' : List (WalOpG WalEnt) → WalRec → Prop}
    (hT : ∀ I y, T I y → T' I y) (h : CrashTo C Mr d lay m' fo T) : CrashTo C Mr d lay m' fo T' := by
  rcases h with h | ⟨q, I, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · exact .inl h
  · exact .inr ⟨q, I, h1, h2, h3, h4, h5, h6, h7, fun g hg => ⟨(h8 g hg).1, (h8 g hg).2.mono (hT I)⟩⟩

/-- **The crash condition** (plan §2.2): for every crashed tree the WAL's claims allow
(`RegionCrashed` of the claims `cl` with the commit bound `n`) and every image of each segment its
halves allow (`FileCrashedR`), there if the crashed tree lists it among the WAL directory's `.wal`
files (a weaker premise than its being named anywhere: so the condition carries across a change of
any other name, `Create`'s drop of `nm.tmp`), on which W1 holds (`W1G`),
`CrashTo`. -/
def CrashOk (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (lay : WalLay) (cl : List Claim)
    (n : Nat) : Prop :=
  ∀ (m' : Tree) (fo : Ino → Option Fs.OsFile), RegionCrashed cl n m' →
    (∀ g ∈ lay.segs, FileCrashedR g.om [(0, DFrac.own (1 : Qp).half, g.bs)] (fo g.ino)) →
    (∀ g ∈ lay.segs, g.ino ∈ walInos (entsOf m' lay.j) → (fo g.ino).isSome) →
    W1G C (walInos (entsOf m' lay.j)) (fun i => imgOf (fo i)) (segBytesOf lay) →
    CrashTo C Mr d lay m' fo

end abs

end WalFs
end EtcdGrove
end Perennial

end
