/-
Lean-first (no Rocq counterpart).

# The WAL robustness tester's model (the part's; WAL W4c step 2, W4c U1)

The part `LinuxFs/`'s copy of the pure half of the main tree's `Defs.lean` (W4c U1, 2026-11-14,
`notes/wal-fsext-w4c-plan.md`; the main tree's is frozen until U8 deletes it). The tester
(`examples/etcd/wal`) keeps its reference state, the oracle (`oracle.go`), in a durable file beside
the WAL; its pure vocabulary (`ref.go`) transliterates the WAL spec's (`WalHist.lean`). This file holds:

* **the tester's records as Lean values** (`TOp`, `TContents`, `TCand`, `TOracle`), over the Go
  structs that are already pure (`hardState`, `entry`);
* **the transliteration of `ref.go`** (`tLastHS`, `tRead`, `tReadFrom`, `tReadCut`, `tImgs`,
  `tLastIdx`, `tCutPos`, `tNameBound`, `tOpenBound`): each a Lean function of the Go one's shape, in
  its own arithmetic (`w64` where Go uses `uint64`), so that the specs of the Go functions return
  them; `RefLemmas.lean` relates them to `WalHist`'s;
* **the oracle's encoding** (`encodeOracle`, `oracle.go`'s `putU64`/`putOps`/...);
* **the abstraction into the model** (`absOp`: the tester's operation as the history's);
* **the tester's paths** (`tOrPath`, `tWalDir`).

Not here (U5, over the `fsExt` WAL specs and `lib/durable`'s part predicates): the main tree's
`tOracleFile` (over `durableExt`'s `DurableState`) and its crash invariant `TInvBody`/`TInv`/`TBoot`
(over `absDiskExt`'s `walDirIs`/`walArea`/`dirDurable` and `durableExt`'s `durableOwnM`).
-/
module

public import WalTester.Proof.github_com.mit_pdos.etcd_grove.examples.etcd.wal.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.storage.WalHistLemmas
public import WalTester.Proof.github_com.mit_pdos.etcd_grove.examples.etcd.wal.ReadsBack

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_wal

open Iris Iris.BI go_etcd_io.raft.v3 WalEnc

/-! ## The tester's records -/

section pure
variable [GooseExts]

/-- `hardState` (`ref.go`), a pure Go struct. -/
abbrev THs := github_com.mit_pdos.etcd_grove.examples.etcd.wal.hardState
/-- `entry` (`ref.go`), a pure Go struct: an entry whose data is `entData` of its fields. -/
abbrev TEnt := github_com.mit_pdos.etcd_grove.examples.etcd.wal.entry

/-- The empty hard state. -/
def tHs0 : THs := ⟨W64 0, W64 0, W64 0⟩

/-- `walOp` (`ref.go`): `Save(hs, ents)`, or, when `snap`, `SaveSnapshot(idx, term)`, or, when `drop`,
a restart's `SnapDropType` record of the hard state `hs` it read (R3-38). -/
structure TOp where
  snap : Bool
  drop : Bool
  hs : THs
  ents : List TEnt
  idx : w64
  term : w64

/-- `contents` (`ref.go`): what a restart read. -/
structure TContents where
  hs : THs
  baseIdx : w64
  baseTerm : w64
  ents : List TEnt

/-- `cand` (`oracle.go`): a candidate history with its bounds on the model's `unl` and `pur`. -/
structure TCand where
  h : List TOp
  unl : w64
  pur : w64

/-- `oracle` (`oracle.go`). Candidate `c`'s history is `c.h ++ since`, its synced mark
`|c.h| + synced`. -/
structure TOracle where
  created : Bool
  cands : List TCand
  since : List TOp
  synced : w64
  lastHS : THs
  opens : List w64

/-! Injective encodings, for the ghost variable of the oracle. -/

instance : Pos.Countable THs :=
  .ofInjective (fun h => Pos.Countable.encode (h.term', h.vote', h.commit'))
    (by intro a b h; cases a; cases b; simp_all)

instance : Pos.Countable TEnt :=
  .ofInjective (fun e => Pos.Countable.encode (e.index', e.term', e.size', e.salt'))
    (by intro a b h; cases a; cases b; simp_all)

instance : Pos.Countable TOp :=
  .ofInjective (fun o => Pos.Countable.encode (o.snap, o.drop, o.hs, o.ents, o.idx, o.term))
    (by intro a b h; cases a; cases b; simp_all)

instance : Pos.Countable TCand :=
  .ofInjective (fun c => Pos.Countable.encode (c.h, c.unl, c.pur))
    (by intro a b h; cases a; cases b; simp_all)

instance : Pos.Countable TOracle :=
  .ofInjective (fun o => Pos.Countable.encode (o.created, o.cands, o.since, o.synced, o.lastHS, o.opens))
    (by intro a b h; cases a; cases b; simp_all)

/-- `freshOracle()` (`oracle.go`): one candidate, the empty history. -/
def tFreshOracle : TOracle := ⟨false, [⟨[], W64 0, W64 0⟩], [], W64 0, tHs0, []⟩

instance : Inhabited TOracle := ⟨tFreshOracle⟩

/-! ## `ref.go`, transliterated -/

/-- `hsEmpty`. -/
def tHsEmpty (h : THs) : Bool :=
  decide (h.term' = W64 0) && decide (h.vote' = W64 0) && decide (h.commit' = W64 0)

/-- `phsNext`. -/
def tPhsNext (p h : THs) : THs := if tHsEmpty h then p else h

/-- `walLastHS`. -/
def tLastHS (h : List TOp) : THs :=
  h.foldl (fun p (o : TOp) => if o.snap || o.drop then p else tPhsNext p o.hs) tHs0

/-- `walMustSync`. -/
def tMustSync (last h : THs) (nents : Nat) : Bool :=
  Bool.or (decide (0 < nents))
    (!tHsEmpty h && Bool.or (!decide (h.vote' = last.vote')) (!decide (h.term' = last.term')))

/-- `walSaveSnap`. -/
def tSaveSnap (s : TContents) (idx term : w64) : TContents :=
  if uint.nat idx < uint.nat s.baseIdx then s else
  { hs := s.hs, baseIdx := idx, baseTerm := term,
    ents := if uint.nat idx ≤ uint.nat s.hs.commit' then s.ents.drop (uint.nat (idx - s.baseIdx))
      else [] }

/-- `readEnt` (`none` for its `false`), with ReadAll's flag `discarded` (`readEnt`, `WalHist.lean`):
past the end, the entry is dropped while the flag is set. -/
def tReadEnt (b : w64) (st : List TEnt × Bool) (e : TEnt) : Option (List TEnt × Bool) :=
  if uint.nat e.index' ≤ uint.nat b then some ([], false)
  else if st.1.length < uint.nat (e.index' - b - W64 1) then (if st.2 then some st else none)
  else some (st.1.take (uint.nat (e.index' - b - W64 1)) ++ [e], st.2)

/-- `walSnapDisc`: the flag after a snapshot record of index `idx`, from the contents before it. -/
def tSnapDisc (s : TContents) (d : Bool) (idx : w64) : Bool :=
  if uint.nat idx < uint.nat s.baseIdx then d
  else decide (uint.nat s.hs.commit' < uint.nat idx) || (decide (idx = s.baseIdx) && d)

/-- The fold of `walFoldChk`, from `s` with the flag `d` (`false`, `ReadAll`'s initial value, by
default). -/
def tFoldChkFrom (s : TContents) (h : List TOp) (d : Bool := false) : Option TContents :=
  match h with
  | [] => some s
  | o :: h =>
    if o.drop then tFoldChkFrom s h d else
    if o.snap then tFoldChkFrom (tSaveSnap s o.idx o.term) h (tSnapDisc s d o.idx)
    else do
      let st ← o.ents.foldlM (tReadEnt s.baseIdx) (s.ents, d)
      tFoldChkFrom { s with hs := tPhsNext s.hs o.hs, ents := st.1 } h st.2

/-- The zero `contents`. -/
def tC0 : TContents := ⟨tHs0, W64 0, W64 0, []⟩

/-- `walFoldChk`. -/
def tFoldChk (h : List TOp) : Option TContents := tFoldChkFrom tC0 h

/-- Whether a restart keeps the operation (a snapshot record only at or below the commit `c`). -/
def tKeep (c : w64) (o : TOp) : Bool := !(o.snap && uint.nat c < uint.nat o.idx)

/-- (R3-38) Some operation of `r` is a drop record whose commit is below `idx`. -/
def tDropsAfter (idx : w64) (r : List TOp) : Bool :=
  r.any (fun p => p.drop && decide (uint.nat p.hs.commit' < uint.nat idx))

/-- (R3-38) `dropped`: the operation at position `i` is dropped by a later drop record (its index above
the drop's commit). -/
def tDropped (h : List TOp) (i : Nat) : Bool :=
  match h[i]? with
  | some o => tDropsAfter o.idx (h.drop (i + 1))
  | none => false

/-- The operations of `h` at the positions `i < n` that `keep i` keeps, in order (the loops of `walRead`
and `walReadFrom`). -/
def tFiltIdx (h : List TOp) (keep : Nat → TOp → Bool) (n : Nat) : List TOp :=
  (List.range n).filterMap (fun i => (h[i]?).bind (fun o => if keep i o then some o else none))

/-- `walRead`'s skip: a snapshot record above the commit `c`, or dropped. -/
def tReadSkip (h : List TOp) (c : w64) (i : Nat) (o : TOp) : Bool :=
  o.snap && (decide (uint.nat c < uint.nat o.idx) || tDropped h i)

/-- `walRead`. -/
def tRead (h : List TOp) : Option TContents :=
  tFoldChk (tFiltIdx h (fun i o => !tReadSkip h (tLastHS h).commit' i o) h.length)

/-- The newest snapshot record of `walReadFrom`'s loop (highest index, the last of equal ones). -/
def tNewest (f : List TOp) : Option (w64 × w64) :=
  f.foldl (fun acc o => if o.snap then
      (match acc with
        | none => some (o.idx, o.term)
        | some b => if uint.nat b.1 ≤ uint.nat o.idx then some (o.idx, o.term) else acc)
    else acc) none

/-- `walReadFrom`'s kept operations of the suffix `s = h[k:]` (`dropped(h, k+i)` is `tDropped s i`,
`tDropped_drop`). -/
def tFromKeep (s : List TOp) (c : w64) (i : Nat) (o : TOp) : Bool :=
  !tReadSkip s c i o && !o.drop

/-- `walReadFrom`. -/
def tReadFrom (h : List TOp) (k : Nat) : Option TContents :=
  let f := tFiltIdx (h.drop k) (tFromKeep (h.drop k) (tLastHS h).commit') (h.drop k).length
  match tNewest f with
  | none => none
  | some (i, t) => tFoldChkFrom ⟨tLastHS (h.take k), i, t, []⟩ f

/-- `walReadCut`. -/
def tReadCut (h : List TOp) (k : w64) : Option TContents :=
  if k = W64 0 then tRead h else tReadFrom h (uint.nat k)

/-- An image operation: the first `k` entries of a `Save`, with no state record. -/
def tTornOp (es : List TEnt) : TOp := ⟨false, false, tHs0, es, W64 0, W64 0⟩

/-- (R3-38) The drop record `checkRestart` appends: `walOp{drop: true, hs: walLastHS(im)}`. -/
def tDropOp (h : List TOp) : TOp := ⟨false, true, tLastHS h, [], W64 0, W64 0⟩

/-- (R3-38) `needsDrop`: after the last drop record, a snapshot record above the last commit. -/
def tNeedsDrop (h : List TOp) : Bool :=
  (h.reverse.takeWhile (fun o => !o.drop)).any
    (fun o => o.snap && decide (uint.nat (tLastHS h).commit' < uint.nat o.idx))

/-- (R3-38) The restart's history: the image, then its drop record when one is pending (`checkRestart`'s
`if needsDrop(im) { im = append(copyOps(im), walOp{drop: true, hs: walLastHS(im)}) }`). -/
def tRestartHist (h : List TOp) : List TOp := if tNeedsDrop h then h ++ [tDropOp h] else h

/-- The torn images of `walImgs` at position `j` (empty unless operation `j` is a `Save`): the
first `k` entries of it, for `k ≤ |ents|`, but `k = |ents|` when its hard state is empty (that image
is the next prefix). -/
def tTornImgs (h : List TOp) (j : Nat) : List (List TOp) :=
  match h[j]? with
  | some o =>
    if o.snap || o.drop then [] else
    (List.range (if tHsEmpty o.hs then o.ents.length else o.ents.length + 1)).map
      (fun k => h.take j ++ [tTornOp (o.ents.take k)])
  | none => []

/-- `walImgs`. -/
def tImgs (h : List TOp) (n : Nat) : List (List TOp) :=
  (List.range' n (h.length + 1 - n)).flatMap (fun j => h.take j :: tTornImgs h j)

/-- `lastIdx`. -/
def tLastIdx (h : List TOp) : w64 :=
  let e := h.foldl (fun x o => if o.snap then x else (o.ents.getLast?.map (·.index')).getD x) (W64 0)
  let sn := h.foldl (fun x o => if o.snap ∧ uint.nat x < uint.nat o.idx then o.idx else x) (W64 0)
  if uint.nat e < uint.nat sn then sn else e

/-- `cutPos`. -/
def tCutPos (h : List TOp) (b : Nat) : Bool :=
  Bool.or (decide (b = 0)) (match h[b - 1]? with
    | some o => !o.drop && (o.snap || !(tHsEmpty o.hs && o.ents.isEmpty))
    | none => false)

/-- `nameBound`. -/
def tNameBound (h : List TOp) (a : w64) : w64 :=
  W64 (((List.range (h.length + 1)).filter (fun b =>
    tCutPos h b && decide (uint.nat (tLastIdx (h.take b) + W64 1) ≤ uint.nat a))).getLast?.getD 0)

/-- `openBound`. -/
def tOpenBound (imgs : List (List TOp)) (a : w64) : w64 :=
  imgs.foldl (fun best i => if uint.nat best < uint.nat (tNameBound i a) then tNameBound i a else best)
    (W64 0)

/-! ## The oracle's encoding (`oracle.go`) -/

/-- `putU64`'s bytes: `x`, little-endian. -/
def tU64 (x : w64) : List w8 := (List.range 8).map (fun i : Nat => W8 (uint.Z (x >>> W64 (8 * (i : Int)))))

/-- `putHS`'s bytes. -/
def tHsBytes (h : THs) : List w8 := tU64 h.term' ++ tU64 h.vote' ++ tU64 h.commit'

/-- (shared by `DecRep` and `OrLen`, which both declared it) -/
theorem tU64_length (x : w64) : (tU64 x).length = 8 := by simp [tU64]

/-- (shared by `DecRep` and `OrLen`) -/
theorem tHsBytes_length (h : THs) : (tHsBytes h).length = 24 := by
  simp [tHsBytes, tU64_length]

/-- An entry's bytes in `putOps`. -/
def tEntBytes (e : TEnt) : List w8 := tU64 e.index' ++ tU64 e.term' ++ tU64 e.size' ++ tU64 e.salt'

/-- An operation's bytes in `putOps`. -/
def tOpBytes (o : TOp) : List w8 :=
  tU64 (if o.drop then W64 2 else if o.snap then W64 1 else W64 0) ++ tHsBytes o.hs ++ tU64 o.idx ++ tU64 o.term ++
    tU64 (W64 o.ents.length) ++ (o.ents.flatMap tEntBytes)

/-- `putOps`'s bytes. -/
def tOpsBytes (h : List TOp) : List w8 := tU64 (W64 h.length) ++ h.flatMap tOpBytes

/-- `encodeOracle`. -/
def tEncodeOracle (o : TOracle) : GoString :=
  tU64 (if o.created then W64 1 else W64 0) ++ tU64 (W64 o.cands.length) ++
    o.cands.flatMap (fun c => tOpsBytes c.h ++ tU64 c.unl ++ tU64 c.pur) ++
    tOpsBytes o.since ++ tU64 o.synced ++ tHsBytes o.lastHS ++ tU64 (W64 o.opens.length) ++
    o.opens.flatMap tU64

/-! ## The abstraction into the model -/

/-- `entData` (`wal.go`): the salt's 8 bytes, then a pattern of the index, term and position. -/
def tEntData (e : TEnt) : List w8 :=
  (List.range (min 8 (uint.nat e.size'))).map
    (fun i : Nat => W8 (uint.Z (e.salt' >>> W64 (8 * (i : Int))))) ++
  (List.range' 8 (uint.nat e.size' - 8)).map
    (fun i : Nat => W8 (uint.Z ((e.index' + W64 3 * e.term' + W64 (i : Int)) % W64 251)))

/-- The hard state as the model's (`toHS`). -/
def absHs (h : THs) : HardStateM := ⟨h.term', h.vote', h.commit'⟩

/-- The entry as the model's (`toRaft`: `EntryNormal`, data `entData`). -/
def absEnt (e : TEnt) : EntryM := ⟨e.term', e.index', W32 0, tEntData e⟩

/-- The snapshot record the tester saves at `(idx, term)` (`saveSnap`, wal.go: `ConfState:
&raftpb.ConfState{Voters: []uint64{1}}`): the model of the object it passes (`SaveSnapshot`'s
`walSnapAt` requires the object's model to be the record's, `c.model = md`; W4c U5). The model reads
a nil `AutoLeave` and a set `false` alike (`AutoLeave' = false`), so this record fits the tester's
object whichever form it takes; whether the object's encoding is the marshaller's canonical one
(`snapEnc c = Mr.encSnap md`, U4's `walCsCanon` with `AutoLeave` set) is a fact of the object, proved
at the call (`saveSnap`), not a choice of this record (`notes/wal-fsext-w4c-plan.md`, W4c U1 log,
mismatch 3). -/
def absSnapMd (idx term : w64) : SnapshotMetadataM := ⟨⟨[W64 1], [], [], [], false⟩, idx, term⟩

/-- The operation as the history's. -/
def absOp (o : TOp) : WalOp :=
  if o.drop then .drop (absHs o.hs) else
  if o.snap then .snap (absSnapMd o.idx o.term) true else .save (absHs o.hs) (o.ents.map absEnt)

/-- The read as the model's components (the tester compares the hard state, the base and the
entries; the snapshot's conf state is not read back). -/
def absC (c : TContents) : HardStateM × w64 × w64 × List EntryM :=
  (absHs c.hs, c.baseIdx, c.baseTerm, c.ents.map absEnt)

/-- The model's read, by the same components. -/
def projC (σ : StorContents) : HardStateM × w64 × w64 × List EntryM :=
  (σ.hs, σ.base.index', σ.base.term', σ.ents)

/-- **The tester's entries are well formed**: at least the salt's 8 bytes (so `fromRaft` reads the
entry back), at most 140000 (`member.size`; sized: `Save`'s `entSizeOk`), and every index and term
below `2^63` (the guards of T-4: `maxIndex = 2^62`, plus the few entries an operation adds; so no
index is `2^64-1`, `Save`'s premise, and `nameBound`'s `+1` does not wrap). -/
def tEntWf (e : TEnt) : Prop :=
  8 ≤ uint.nat e.size' ∧ uint.nat e.size' ≤ 140000 ∧ uint.nat e.index' < 2 ^ 63 ∧
    uint.nat e.term' < 2 ^ 63

/-- **The tester's operations are well formed**: entries well formed, a snapshot's index and term
below `2^63`, a save's hard state's term below `2^63` (the member's term: so a restart's read term is,
`tMemFields` after `restart`; W4c U5, eighth session). -/
def tOpWf (o : TOp) : Prop :=
  (o.drop = true → o.snap = false ∧ o.ents = []) ∧
  (o.snap = true → uint.nat o.idx < 2 ^ 63 ∧ uint.nat o.term < 2 ^ 63) ∧
  (o.snap = false → ∀ e ∈ o.ents, tEntWf e) ∧
  (o.snap = false → uint.nat o.hs.term' < 2 ^ 63)

/-- Every operation of `h` is well formed. -/
def tHistWf (h : List TOp) : Prop := ∀ o ∈ h, tOpWf o

/-- (R3-38) **The oracle's operations have the encoding's shape**: no drop record is also a snapshot
record (the encoding's tag says one of the three; `decoder.ops`'s premise). -/
def tOrShape (o : TOracle) : Prop :=
  (∀ c ∈ o.cands, ∀ op ∈ c.h, op.drop = true → op.snap = false) ∧
    (∀ op ∈ o.since, op.drop = true → op.snap = false)

/-! ## The relation between the oracle and the WAL -/

/-- Candidate `c`'s history (`c.h ++ since`). -/
def tCandHist (o : TOracle) (c : TCand) : List TOp := c.h ++ o.since

/-- Candidate `c`'s synced mark (`|c.h| + synced`). -/
def tCandMark (o : TOracle) (c : TCand) : Nat := c.h.length + uint.nat o.synced

/-- The unlock bound the pending `Open`s give candidate `c` (`checkRestart`'s raise): the largest
`openBound` at an opened snapshot over the images of `c`'s history. -/
def tOpensBound (o : TOracle) (c : TCand) : Nat :=
  (o.opens.map (fun s => uint.nat (tOpenBound (tImgs (tCandHist o c) (tCandMark o c)) s))).foldl max 0

/-- (R3-38) **`J` is an image of `H` at the mark `n`, or such an image `I` with the restart's drop record**
(`walRestartHist I`): the WAL between a restart's `RecordSnapshotDrop` and the store of the restart's oracle
(and after a crash there), whose history is the image the restart read, its drop record appended; `ReadAll`
read it, so it reads back. -/
def tImgR (H : WalHist) (n : Nat) (J : WalHist) : Prop :=
  ∃ I, walImg H n I ∧ (J = I ∨ (walReadsBack I ∧ J = walRestartHist I))

theorem tImgR_of_img {H J : WalHist} {n : Nat} (h : walImg H n J) : tImgR H n J := ⟨J, h, Or.inl rfl⟩

/-- (R3-38) **A restart history needs no second drop record** (`walRestartHist` is idempotent). -/
theorem walNeedsDrop_restartHist (I : WalHist) : walNeedsDrop (walRestartHist I) = false := by
  unfold walRestartHist
  split
  · simp [walNeedsDrop, walNeedsDropFrom]
  · rename_i h; simpa using h

theorem walRestartHist_idem (I : WalHist) : walRestartHist (walRestartHist I) = walRestartHist I := by
  rw [show walRestartHist (walRestartHist I) = if walNeedsDrop (walRestartHist I) then
      walRestartHist I ++ [.drop (walLastHS (walRestartHist I))] else walRestartHist I from rfl,
    walNeedsDrop_restartHist]
  rfl

/-- (R3-38) **A crash image of an accounted history is accounted for** (at the same mark): an image of an
image is an image (`walImg_trans`); an image of `I ++ [drop]` is an image of `I` or the whole of it. -/
theorem tImgR_crash {H J I' : WalHist} {n : Nat} (h : tImgR H n J) (hI : walImg J n I') : tImgR H n I' := by
  obtain ⟨I, hI0, rfl | ⟨hrb, rfl⟩⟩ := h
  · exact tImgR_of_img (walImg_trans hI0 hI)
  · unfold walRestartHist at hI
    split at hI
    · rename_i hnd
      rcases walImg_snoc_cases hI with h | h | ⟨h, es, k, ho, -, -⟩
      · exact tImgR_of_img (walImg_trans hI0 h)
      · exact ⟨I, hI0, Or.inr ⟨hrb, by rw [walRestartHist, if_pos hnd]; exact h⟩⟩
      · cases ho
    · exact tImgR_of_img (walImg_trans hI0 hI)

theorem walCutPos_snoc_drop {I : WalHist} {h : HardStateM} {b : Nat} (hb : b ≤ I.length) :
    walCutPos (I ++ [.drop h]) b ↔ walCutPos I b := by
  unfold walCutPos
  rcases Nat.eq_zero_or_pos b with rfl | hpos
  · simp
  · rw [List.getElem?_append_left (by omega)]

theorem walCutPos_snoc_drop_end {I : WalHist} {h : HardStateM} :
    ¬ walCutPos (I ++ [.drop h]) (I.length + 1) := by
  unfold walCutPos
  simp

theorem walHasMaxIdx_snoc_drop {I : WalHist} {h : HardStateM} :
    walHasMaxIdx (I ++ [.drop h]) ↔ walHasMaxIdx I := by
  constructor
  · rintro ⟨o, ho, hm⟩
    rcases List.mem_append.1 ho with ho | ho
    · exact ⟨o, ho, hm⟩
    · simp only [List.mem_singleton] at ho; subst ho; exact hm.elim
  · rintro ⟨o, ho, hm⟩
    exact ⟨o, List.mem_append_left _ ho, hm⟩

/-- (R3-38) **A drop record moves no name bound** (it is no cut position and names no index). -/
theorem walNameBound_snoc_drop {I : WalHist} (h : HardStateM) (hmax : ¬ walHasMaxIdx I) (a : Nat)
    (s : Bool) : walNameBound (I ++ [.drop h]) a s = walNameBound I a s := by
  unfold walNameBound
  rw [if_neg (fun hc => hmax (walHasMaxIdx_snoc_drop.1 hc)), if_neg hmax]
  simp only [List.length_append, List.length_singleton]
  rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
    if_neg (by intro hc; simp only [decide_eq_true_eq] at hc; exact walCutPos_snoc_drop_end hc.1),
    List.append_nil]
  congr 2
  apply List.filter_congr
  intro b hb
  have hb' : b ≤ I.length := by simp at hb; omega
  rw [List.take_append_of_le_length hb']
  exact decide_eq_decide.2 (and_congr_left' (walCutPos_snoc_drop hb'))

theorem walNameBound_restartHist {I : WalHist} (hmax : ¬ walHasMaxIdx I) (a : Nat) (s : Bool) :
    walNameBound (walRestartHist I) a s = walNameBound I a s := by
  unfold walRestartHist; split
  · exact walNameBound_snoc_drop _ hmax a s
  · rfl

theorem walHasMaxIdx_restartHist {I : WalHist} : walHasMaxIdx (walRestartHist I) ↔ walHasMaxIdx I := by
  unfold walRestartHist; split
  · exact walHasMaxIdx_snoc_drop
  · rfl

theorem walReadsBack_restartHist (I : WalHist) :
    WalEnc.walReadsBack (walRestartHist I) ↔ WalEnc.walReadsBack I := by
  unfold WalEnc.walReadsBack; rw [walCommitLe_restartHist, walRead_restartHist]

/-- **The WAL state `d` is accounted for by candidate `c`** (plan §2.3): its history is an image of
`c`'s at `c`'s mark (or one with the restart's drop record, `tImgR`) (one shape for the running history, a pending `Save` not yet applied, and a
crash image); its purge and read positions at most `c.pur`; its unlock position at most `c.unl` or
what the pending `Open`s raise it to; sized; `c`'s history well formed and disciplined since its last
restart (`tSim`, `ReadsBack.lean`: so every image at the mark reads back where `ReadAll` succeeds). -/
def tCandOk (o : TOracle) (c : TCand) (d : WalDur) : Prop :=
  tImgR ((tCandHist o c).map absOp) (tCandMark o c) (d.H.map WalOpG.toM) ∧
  d.pur ≤ uint.nat c.pur ∧ d.cut ≤ uint.nat c.pur ∧ d.unl ≤ max (uint.nat c.unl) (tOpensBound o c) ∧
  d.sized = true ∧ tHistWf (tCandHist o c) ∧ tSim ((tCandHist o c).map absOp) (tCandMark o c)

/-- The fresh oracle's one candidate (`freshOracle`: `cand{h: []}`). -/
def tCand0 : TCand := ⟨[], W64 0, W64 0⟩

/-- **The fresh oracle up to its pending opens**: what the oracle is before `Create` returned, or
during a restart that began from the fresh oracle (`Boot`'s `restart()` with a WAL that `Create`
committed and a crash kept before `created` was stored: `restartRead` appends the opens and stores it). -/
def tPre (o : TOracle) : Prop := { o with opens := [] } = tFreshOracle

theorem tPre_fresh : tPre tFreshOracle := rfl

/-- **Before `Create` returned** (`¬ created`): the oracle is fresh up to its pending opens (its file is
written only once `created` holds, or by a restart's `restartRead` before an `Open`), and the WAL is
absent or accounted for by the fresh oracle's candidate (`Create`'s fresh WAL, which a crash between
`Create`'s commit and the store of `created` leaves; its unlock position raised by the opens). -/
def tPreOk (o : TOracle) (od : Option WalDur) : Prop :=
  tPre o ∧ (od = none ∨ ∃ d, od = some d ∧ tCandOk o tCand0 d)

theorem tPre_cands {o : TOracle} (h : tPre o) : o.cands = [tCand0] := by
  have := congrArg TOracle.cands h; simpa [tFreshOracle, tCand0] using this

theorem tPre_synced {o : TOracle} (h : tPre o) : o.synced = W64 0 := by
  have := congrArg TOracle.synced h; simpa [tFreshOracle] using this

theorem tPre_created {o : TOracle} (h : tPre o) : o.created = false := by
  have := congrArg TOracle.created h; simpa [tFreshOracle] using this

theorem tPre_mark {o : TOracle} (h : tPre o) : tCandMark o tCand0 = 0 := by
  simp [tCandMark, tCand0, tPre_synced h]

/-! ## (R3-38) The tester's saved commits are monotone (`ReadAll`'s `walCommitMono` premise) -/

theorem walCommitMono_nil : walCommitMono ([] : WalHist) := fun j hj => by simp at hj

theorem walCommitMono_snoc {I : WalHist} {o : WalOp} (h : walCommitMono I)
    (ho : match o with
      | .save hs _ => hsEmptyP hs ∨ uint.nat (walLastHS I).Commit' ≤ uint.nat hs.Commit'
      | .drop hs => hs.Commit' = (walLastHS I).Commit'
      | .snap _ _ => True) : walCommitMono (I ++ [o]) := by
  intro j hj
  simp only [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_or_ge j I.length with hlt | hge
  · have := h j hlt
    rw [List.getElem_append_left hlt, List.take_append_of_le_length (Nat.le_of_lt hlt)]
    exact this
  · have hjl : j = I.length := by omega
    subst hjl
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero,
      List.take_left']
    exact ho

theorem walCommitMono_take {I : WalHist} (h : walCommitMono I) (k : Nat) : walCommitMono (I.take k) := by
  intro j hj
  simp only [List.length_take] at hj
  have hjI : j < I.length := by omega
  have hjk : j ≤ k := by omega
  have := h j hjI
  rw [List.getElem_take, List.take_take, Nat.min_eq_left hjk]
  exact this

/-- An image of a history with monotone commits has them (a torn `Save`'s state is empty). -/
theorem walCommitMono_img {H I : WalHist} {n : Nat} (h : walCommitMono H) (hI : walImg H n I) :
    walCommitMono I := by
  obtain ⟨j, -, -, rfl | ⟨hs, es, k, -, -, rfl⟩⟩ := hI
  · exact walCommitMono_take h j
  · exact walCommitMono_snoc (walCommitMono_take h j) (Or.inl ⟨rfl, rfl, rfl⟩)

theorem walLastHS_snoc_save' (H : WalHist) (h : HardStateM) (es : List EntryM) :
    walLastHS (H ++ [WalOpG.save h es]) = phsNext (walLastHS H) h := by
  unfold walLastHS; rw [List.foldl_append]; rfl

theorem walLastHS_snoc_snap' (H : WalHist) (m : SnapshotMetadataM) (al : Bool) :
    walLastHS (H ++ [WalOpG.snap m al]) = walLastHS H := by
  unfold walLastHS; rw [List.foldl_append]; rfl

theorem tDSave_hs {σ1 σ2 : StorContents} {h : HardStateM} {es : List EntryM} (hd : tDSave σ1 h es σ2) :
    σ2.hs = phsNext σ1.hs h := by
  have := walFoldChkFrom_hs hd.1
  simpa [walHsStep] using this

theorem tDSave_mono {I : WalHist} {σ1 σ2 : StorContents} {h : HardStateM} {es : List EntryM}
    (hd : tDSave σ1 h es σ2) (hI : σ1.hs = walLastHS I) :
    hsEmptyP h ∨ uint.nat (walLastHS I).Commit' ≤ uint.nat h.Commit' := by
  by_cases he : hsEmptyP h
  · exact Or.inl he
  · right
    have hc := hd.2.2.1
    unfold StorContents.commit at hc
    rw [tDSave_hs hd, phsNext_ne _ _ he, hI] at hc
    exact hc

/-- A disciplined history after one with monotone commits keeps them, its fold's hard state the last. -/
theorem walCommitMono_disc {σ σ' : StorContents} {B : WalHist} (hD : TDisc σ B σ') :
    ∀ {A : WalHist}, walCommitMono A → σ.hs = walLastHS A →
      walCommitMono (A ++ B) ∧ σ'.hs = walLastHS (A ++ B) := by
  induction hD with
  | nil => intro A hA hs; simpa using ⟨hA, hs⟩
  | @save σ1 σ2 B h es hD hd ih =>
    intro A hA hs
    obtain ⟨h1, h2⟩ := ih hA hs
    rw [← List.append_assoc]
    refine ⟨walCommitMono_snoc h1 (tDSave_mono hd h2), ?_⟩
    rw [walLastHS_snoc_save', ← h2, tDSave_hs hd]
  | @own σ1 B m al hD hm ih =>
    intro A hA hs
    obtain ⟨h1, h2⟩ := ih hA hs
    rw [← List.append_assoc]
    refine ⟨walCommitMono_snoc h1 trivial, ?_⟩
    rw [walLastHS_snoc_snap', walSaveSnap_hs, h2]
  | @recv σ1 σ2 B m al h es hD hl hd hm hes ih =>
    intro A hA hs
    obtain ⟨h1, h2⟩ := ih hA hs
    have e : A ++ (B ++ [WalOpG.snap m al, WalOpG.save h es]) =
        (A ++ B ++ [WalOpG.snap m al]) ++ [WalOpG.save h es] := by simp
    rw [e]
    have h1' := walCommitMono_snoc (o := WalOpG.snap m al) h1 trivial
    have h2' : (walSaveSnap σ1 m).hs = walLastHS (A ++ B ++ [WalOpG.snap m al]) := by
      rw [walLastHS_snoc_snap', walSaveSnap_hs, h2]
    refine ⟨walCommitMono_snoc h1' (tDSave_mono hd h2'), ?_⟩
    rw [walLastHS_snoc_save', ← h2', tDSave_hs hd]

/-- **Every reached restart's history has monotone commits.** -/
theorem Reach.commitMono {A : WalHist} {σA : StorContents} (h : Reach A σA) : walCommitMono A := by
  induction h with
  | nil => exact walCommitMono_nil
  | @restart A B I σA σ σI n hR hA hD hI hb hr ih =>
    have := (walCommitMono_disc hD ih hR.facts.2.2.2.2).1
    exact walCommitMono_restartHist (walCommitMono_img this hI)
  | @restartT A B I σA σ σI n m al hR hA hD hl hI hb hr ih =>
    have := (walCommitMono_disc hD ih hR.facts.2.2.2.2).1
    exact walCommitMono_restartHist (walCommitMono_img (walCommitMono_snoc this trivial) hI)

theorem tSimAt_commitMono {H : WalHist} {n : Nat} {σ : StorContents} (h : tSimAt H n σ) :
    walCommitMono H := by
  obtain ⟨A, B, σA, rfl, -, hR, hD⟩ := h
  exact (walCommitMono_disc hD hR.commitMono hR.facts.2.2.2.2).1

theorem tSim_commitMono {H : WalHist} {n : Nat} (h : tSim H n) : walCommitMono H := by
  rcases h with ⟨σ, h⟩ | ⟨H0, σ, m, al, rfl, h, -⟩
  · exact tSimAt_commitMono h
  · exact walCommitMono_snoc (tSimAt_commitMono h) trivial

/-- **The WAL a candidate accounts for has monotone commits** (`ReadAll`'s premise). -/
theorem tCandOk_commitMono {o : TOracle} {c : TCand} {d : WalDur} (h : tCandOk o c d) :
    walCommitMono (d.H.map WalOpG.toM) := by
  obtain ⟨⟨I0, hI0, hJ⟩, -, -, -, -, -, hs⟩ := h
  have hm := walCommitMono_img (tSim_commitMono hs) hI0
  rcases hJ with hJ | ⟨-, hJ⟩
  · rw [hJ]; exact hm
  · rw [hJ]; exact walCommitMono_restartHist hm

/-! ## Paths -/

/-- The oracle file (`Boot`: `orDir + "/state"`; `Boot` takes the oracle's directory `orDir`). -/
def tOrPath (orDir : GoString) : GoString := orDir ++ go!"/state"
/-- The WAL directory (`Boot`: `area + "/wal"`; `Boot` takes the WAL area `area`). -/
def tWalDir (area : GoString) : GoString := area ++ go!"/wal"

end pure

end etcd_wal
end EtcdGrove
end Perennial
