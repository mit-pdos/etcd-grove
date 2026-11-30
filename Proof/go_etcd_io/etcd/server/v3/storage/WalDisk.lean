/-
**The WAL's resources over its history** (WAL W4a, 2026-11-11; the approved W4 Draft's §1.2, §1.4,
§1.5; `notes/decisions.md`, "WAL W4a"). Lean-first. The vocabulary of the WAL's trust-boundary specs
(`Spec/go_etcd_io/etcd/server/v3/storage/wal/`): the abstract-disk extension's points-to read over
`WalHist` (`walDisk`), the read path's snapshot lists, the `walpb.Snapshot` pointer predicate, and
the purge law (proved from the extension's purge step; the tester's `purgeRound` model performs it,
W4c).

Until C6 nothing links this model to the server's (`walRecs`, `walFiles`): the server's WAL is
described by `storage.WalRecs`, the tester's (W4c) by this (option B of Q-W4a-1).
-/
module

public import GooseLang.Ext.AbsDisk.Specs
public import GooseLang.Ext.Durable.Specs
public import Proof.go_etcd_io.etcd.server.v3.storage.WalHist
public import GeneratedProof.go_etcd_io.etcd.server.v3.storage.wal.walpb
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshot

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- The (index, term) pairs `ValidSnapshotEntries` returns from a WAL whose history is `I` read from
position `k` on: `Create`'s `⟨0, 0⟩` if nothing is purged, then the snapshot records of `I.drop k`
at or below the history's last commit, in record order. -/
def walValidSnaps (I : WalHist) (k : Nat) : List (w64 × w64) :=
  (if k = 0 then [(W64 0, W64 0)] else []) ++
  (walLive (I.drop k)).filterMap (fun o => match o with
    | .snap m _ => if uint.nat m.Index' ≤ uint.nat (walLastHS I).Commit' then some (m.Index', m.Term')
      else none
    | _ => none)

/-- The newest of a list of (index, term) snapshot pairs: the highest index, the last of equal ones
(bootstrap's `newestSnapshotEntry`, as `walNewest`). -/
def walNewestPair (l : List (w64 × w64)) : Option (w64 × w64) :=
  l.foldl (fun acc p => match acc with
    | none => some p
    | some q => if uint.nat q.1 ≤ uint.nat p.1 then some p else some q) none

/-- The last position of a snapshot record of index `a` in `H` (0 if none): the records before it
are in files `ReleaseLockTo(a)` (and a restart's `Open` at `a`) unlocks. -/
def walLastSnapPos {E : Type} (H : List (WalOpG E)) (a : w64) : Nat :=
  ((List.range H.length).filter (fun i => match H[i]? with
    | some (WalOpG.snap m _) => decide (m.Index' = a)
    | _ => false)).getLast?.getD 0

/-- **The highest index a cut at the end of `P` names its file above** (WAL W4a.2): the larger of
the last entry record's index and the highest snapshot record's index of `P` (0 if none). A cut
names its file `max(w.enti, w.snapi) + 1`, `w.enti` the last entry saved or read (raised by a
snapshot), `w.snapi` the highest snapshot index saved or read (the fork's `0b50f0426`); `walLastIdx`
of the prefix before a cut is at most that maximum, across restarts (`walNameBound`). -/
def walLastIdx (P : WalHist) : Nat :=
  max
    (P.foldl (fun x o => match o with
      | .save _ es => (es.getLast?.map (fun e => uint.nat e.Index')).getD x
      | .snap _ _ => x
      | .drop _ => x) 0)
    (P.foldl (fun x o => match o with
      | .save _ _ => x
      | .snap m _ => max x (uint.nat m.Index')
      | .drop _ => x) 0)

/-- **Some record of `H` has index `2^64-1`** (WAL W4a.2, F-W4a2-1): then `max(w.enti, w.snapi)` may
be `2^64-1` at a cut, whose file name, that plus one, wraps to 0. Unreachable since WAL W4a.2
revision 1 (`Save` and `SaveSnapshot` take indices below `2^64-1`; histories start empty at `Create`
and grow only by them); the bounds keep their fallbacks under it as a defense. -/
def walHasMaxIdx (H : WalHist) : Prop :=
  ∃ o ∈ H, match o with
    | .save _ es => ∃ e ∈ es, uint.nat e.Index' = 2 ^ 64 - 1
    | .snap m _ => uint.nat m.Index' = 2 ^ 64 - 1
    | .drop _ => False

/-- **A WAL file can start at position `b` of `H`** (WAL W4a.2): 0 (`Create`'s), or right after a
`Save` that writes a record (a cut ends such a `Save`, S/wal.go:1111; an empty `Save` returns first,
S/wal.go:1079), or right after a snapshot record (`SaveSnapshot` cuts as `Save` does since the fork's
fix 0007, `notes/wal-fsext-fork/README.md`). -/
def walCutPos (H : WalHist) (b : Nat) : Prop :=
  b = 0 ∨ (∃ h es, H[b-1]? = some (WalOpG.save h es) ∧ ¬ (hsEmptyP h ∧ es = [])) ∨
    ∃ m al, H[b-1]? = some (WalOpG.snap m al)

/-- **Every file a cut names after `H`'s last snapshot record of index `a` (position `p`) is named
above `a`** (a sufficient condition, by the Go code; M1 of the Freeze review; clause 4 in WAL W4a.2):
every saved commit from `p` on is at least `a` (so `a` is a valid snapshot of every image holding
`p`, and a restart starts at or above it); every entry record after a snapshot record of index
`≥ a` has index `> a`; every snapshot record after `p` has index `≥ a`; no record of `H` has index
`2^64-1` (`walHasMaxIdx`: a cut names its file `max(w.enti, w.snapi) + 1` in `uint64`, which wraps
to 0 there, finding F-W4a2-1). Then `w.enti ≥ a` at every cut after `p`, across restarts
(`SaveSnapshot` and a successful `ReadAll` raise it to the snapshot's index, S/wal.go:1158, :578; a
write-mode `ReadAll` succeeds only when its start record matched, the fork's `1aaca041c`, finding
F-W4a2-2), and the file names (`max(w.enti, w.snapi) + 1`) exceed `a`. -/
def walRelGuard (H : WalHist) (a : w64) (p : Nat) : Prop :=
  (∀ j, p < j → j ≤ H.length → uint.nat a ≤ uint.nat (walLastHS (H.take j)).Commit') ∧
  (∀ (q j : Nat) (m : SnapshotMetadataM) (al : Bool) (h : HardStateM) (es : List EntryM) (e : EntryM),
     H[q]? = some (WalOpG.snap m al) → uint.nat a ≤ uint.nat m.Index' → q < j →
     H[j]? = some (WalOpG.save h es) → e ∈ es → uint.nat a < uint.nat e.Index') ∧
  (∀ (j : Nat) (m : SnapshotMetadataM) (al : Bool), p < j → H[j]? = some (WalOpG.snap m al) → uint.nat a ≤ uint.nat m.Index') ∧
  ¬ walHasMaxIdx H

open Classical in
/-- **The guard's position** (the landed `walReleasePos`, with clause 4): the history's length when
an index may wrap (`walHasMaxIdx`; WAL W4a.2 revision 1, the review's M1: a wrapped file is named 0
too, so `Open` at 0 may lock from it); otherwise 0 for `a = 0` (file 0 is named 0, every later file
higher); the last snapshot record of index `a` under `walRelGuard`; otherwise the history's length
(the tail file is never released). -/
def walGuardPos (H : WalHist) (a : w64) : Nat :=
  if walHasMaxIdx H then H.length
  else if a = W64 0 then 0
  else if (∃ (i : Nat) (m : SnapshotMetadataM) (al : Bool), H[i]? = some (WalOpG.snap m al) ∧ m.Index' = a) ∧ walRelGuard H a (walLastSnapPos H a)
    then walLastSnapPos H a else H.length

open Classical in
/-- **The last position that can start a WAL file whose name may be below `a` (`strict`) or at most
`a`** (WAL W4a.2, R1): a file starts at a `walCutPos`, and is named `max(w.enti, w.snapi) + 1`
(`Create`'s file 0, named 0, starts at 0, which the default covers); `walLastIdx` of the prefix before
it bounds that maximum from below; so every file named below (at most) `a` starts at a position of
the filter set, and at or before its last element. `|H|` when an index may wrap (`walHasMaxIdx`,
unreachable since WAL W4a.2 revision 1). The lower bound, by induction on the files, with every
successful restart matched (the fork's `1aaca041c`) and no index wrapping. `Create`'s file starts at
0 with nothing before it (`walLastIdx [] = 0`, nothing to bound). For a cut: a snapshot record saved,
or read by a restart's `ReadAll`, raises `w.snapi` to its index (the fork's `0b50f0426`), and the last
entry record before the cut sets `w.enti` (later snapshot records only raise it); a record before the
file `F` a restart's `Open` at `s` opened is a snapshot record below `F`'s name, or the last entry
record before `F`, below it too (induction; for `Create`'s file, there is none), and that name is at
most `s`, which the matched start record put in `w.snapi`. So every file is named above every
snapshot record before it and above the last entry record before it (not above every entry record:
an entry truncated by a later, lower one may exceed the name), and `Open` at a snapshot of the history
starts at or before its last record. -/
def walNameBound (H : WalHist) (a : Nat) (strict : Bool) : Nat :=
  if walHasMaxIdx H then H.length else
  ((List.range (H.length + 1)).filter (fun b => decide (walCutPos H b ∧
      (if strict then walLastIdx (H.take b) + 1 < a else walLastIdx (H.take b) + 1 ≤ a)))).getLast?.getD 0

/-- **A position before which `ReleaseLockTo(a)` may leave records unlocked, and from which every
record stays locked** (WAL W4a.2: the guard's position and the name bound, strict: `ReleaseLockTo`
keeps locked from the lock before the first one named `≥ a`, S/wal.go:984-1026). -/
def walReleasePos (H : WalHist) (a : w64) : Nat :=
  min (walGuardPos H a) (walNameBound H (uint.nat a) true)

/-- **A position before which a restart's `Open` at `a` leaves records unlocked, and from which
every record is locked** (WAL W4a.2: the guard's position and the name bound, not strict: `Open`
locks from the last file named `≤ a`, `searchIndex`, S/util.go:47-60). -/
def walOpenPos (H : WalHist) (a : w64) : Nat :=
  min (walGuardPos H a) (walNameBound H (uint.nat a) false)

/-! The empty `Save` (S/wal.go:1079: an empty state and no entries write nothing; the model appends
`save hsZero []`): no reader sees it. -/

theorem walFoldChkFrom_phantom (σ : StorContents) (H₁ H₂ : WalHist) (d : Bool := false) :
    walFoldChkFrom σ (H₁ ++ WalOpG.save hsZero [] :: H₂) d = walFoldChkFrom σ (H₁ ++ H₂) d := by
  induction H₁ generalizing σ d with
  | nil =>
    simp only [List.nil_append, walFoldChkFrom, List.foldlM_nil, phsNext_empty _ hsZero ⟨rfl, rfl, rfl⟩]
    rfl
  | cons o H ih =>
    cases o with
    | snap m al => simp only [List.cons_append, walFoldChkFrom]; exact ih _ _
    | save h es => simp only [List.cons_append, walFoldChkFrom, ih]
    | drop h => simp only [List.cons_append, walFoldChkFrom]; exact ih _ _

theorem walLastHS_phantom (H₁ H₂ : WalHist) :
    walLastHS (H₁ ++ WalOpG.save hsZero [] :: H₂) = walLastHS (H₁ ++ H₂) := by
  simp only [walLastHS, List.foldl_append, List.foldl_cons, phsNext_empty _ hsZero ⟨rfl, rfl, rfl⟩]

/-- (R3-38) A `Save` inserted changes no drop decision. -/
theorem walDropsAfter_insert_save (m : SnapshotMetadataM) (H₁ H₂ : WalHist) (h : HardStateM)
    (es : List EntryM) :
    walDropsAfter m (H₁ ++ WalOpG.save h es :: H₂) = walDropsAfter m (H₁ ++ H₂) := by
  simp [walDropsAfter, List.any_append, List.any_cons]

/-- (R3-38) **The live history of a history with a `Save` inserted** has the `Save` at the same place. -/
theorem walLive_insert_save (h : HardStateM) (es : List EntryM) : ∀ (H₁ H₂ : WalHist),
    ∃ L₁ L₂, walLive (H₁ ++ H₂) = L₁ ++ L₂ ∧
      walLive (H₁ ++ WalOpG.save h es :: H₂) = L₁ ++ WalOpG.save h es :: L₂
  | [], H₂ => ⟨[], walLive H₂, by simp [walLive]⟩
  | o :: H₁, H₂ => by
    obtain ⟨L₁, L₂, h1, h2⟩ := walLive_insert_save h es H₁ H₂
    cases o with
    | save h' es' => exact ⟨.save h' es' :: L₁, L₂, by simp [walLive, h1], by simp [walLive, h2]⟩
    | drop h' => exact ⟨L₁, L₂, by simp [walLive, h1], by simp [walLive, h2]⟩
    | snap m al =>
      by_cases hd : walDropsAfter m (H₁ ++ H₂) = true
      · exact ⟨L₁, L₂, by simp [walLive, hd, h1],
          by simp [walLive, walDropsAfter_insert_save, hd, h2]⟩
      · exact ⟨.snap m al :: L₁, L₂, by simp [walLive, hd, h1],
          by simp [walLive, walDropsAfter_insert_save, hd, h2]⟩

theorem walRead_phantom (H₁ H₂ : WalHist) :
    walRead (H₁ ++ WalOpG.save hsZero [] :: H₂) = walRead (H₁ ++ H₂) := by
  obtain ⟨L₁, L₂, h1, h2⟩ := walLive_insert_save hsZero [] H₁ H₂
  simp only [walRead, walLastHS_phantom, h1, h2, List.filter_append, List.filter_cons, walKeep, if_true,
    walFoldChkFrom_phantom]

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt absDiskExt] [go_gctx : GoGlobalContext]
  [go.IntoValInj GoString]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [walpb_sem : go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

open Classical in
/-- **No durable name lies under the WAL area `r`**: durable's reservation of `r`, when the program
has the durable extension. -/
def durableResvD (r : GoString) : IProp GF :=
  if h : HasExt durableExt then (haveI := h; durableReserved (L := hG.goose_localGS) r)
  else iprop(True)

instance durableResvD_persistent (r : GoString) : Persistent (durableResvD (GF := GF) r) := by
  unfold durableResvD; split <;> infer_instance

/-- **The WAL area is `r`, and the durable extension's names stay out of the WAL's footprint**:
absDisk's area, and durable's reservation of it when the program has the durable extension (every
WAL function that takes a directory, and `TouchDirAll`, require it). No other path user is
constrained (`Impl.lean`, "What this covers"). -/
def walAreaOk (r : GoString) : IProp GF :=
  iprop(walArea (L := hG.goose_localGS) r ∗ durableResvD r)

instance walAreaOk_persistent (r : GoString) : Persistent (walAreaOk (GF := GF) r) := by
  unfold walAreaOk; infer_instance

/-- **The WAL in `dir` holds the history `H`, with flag `sized`** (the extension's points-to, read
over `EntryM`): its durable state's history, as model entries, and flag; the purge positions and
metadata as they are, the mark and `named` as lower bounds (`walDiskAt`). -/
def walDisk (dir : GoString) (H : WalHist) (sized : Bool) : IProp GF :=
  iprop(∃ d : WalDur, walDiskAt dir d ∗ ⌜d.H.map WalOpG.toM = H ∧ d.sized = sized⌝)

instance walDisk_timeless (dir : GoString) (H : WalHist) (sized : Bool) :
    Timeless (walDisk (GF := GF) dir H sized) := by
  unfold walDisk; infer_instance

/-- **The purge law** (the approved Draft's §1.5; proved from the extension's purge step, which the
tester's trusted `purgeRound` model performs, W4c): a purge round in `dir`, while the purge's right
on the open WAL `w` is held (`walPurgeW`, one per handle, per generation), may delete the records before `unl` (`pur := max pur unl`), and moves the read position to the
start `k` of the first file it left (`cut ≤ k ≤ max pur unl`). Stated over the step itself
until the tester's `purgeRound` (and its model) exist. The right is framed here; the step itself
(`wp_WalPurge`) needs none, so the right constrains only through its consumers. **W4c gate**
(revision round 3, M1; `notes/decisions.md`): `purgeRound`'s spec takes `walPurgeW w dir` and
`walOpenW w dir`, consumed or framed, never derived; with them `unl` is current (raised by `Open`,
`ReleaseLockTo`) and at most one handle, so one right, is live (the lock token). -/
theorem walPurge_step (w : Loc) (dir : GoString) (d : WalDur) (k : Nat) (hk : d.cut ≤ k)
    (hk' : k ≤ max d.pur d.unl) :
    {{ walDiskAt (L := hG.goose_localGS) dir d ∗ walPurgeW (L := hG.goose_localGS) w dir }}
      (ExternalOp absDiskExt.name "WalPurge" (Val (PairV (#dir) (#(walCode k)))))
    {{ RET #(); walDiskAt (L := hG.goose_localGS) dir { d with pur := max d.pur d.unl, cut := k } ∗
        walPurgeW (L := hG.goose_localGS) w dir }} := by
  iintro %Φ ⟨Hd, Hr⟩ HΦ
  iapply wp_WalPurge dir k d ⟨hk, hk'⟩ Φ
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iframe Hd
  iintro Hd %s' _ %_
  inext
  imod Hclose
  imodintro
  iapply HΦ
  iframe Hd Hr

end defs

end EtcdGrove
end Perennial
