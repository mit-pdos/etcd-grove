/-
Behaviours Linux has that the extension's semantics (`Impl.lean`) must contain, as concrete
executions, and a few guarantees it gives: each test exhibits the model's outcome. Untrusted (a
check of the trusted definitions).

* `crash_old_name_new_bytes`: create `t`, write `X`, rename `t` to `a`, write `Y`, crash before the
  rename commits: `t` may hold `Y` (the file's writeback does not wait for the journal).
* `crash_loses_unsynced`: a machine crash may lose a write that was never synced.
* `crash_mix`: a synced page overwritten by one `pwrite` (landed whole, short, or still in flight),
  then a crash: each byte may come back old or new, independently: a new prefix (mechanism A, a
  source page migrated during the copy) or any mix (mechanism B, a page rewritten during its
  writeback), both measured on the stock-ext4 configuration (`notes/axiom-review/fs-v2-r6/e2e/`).
* `crash_after_sync` (a guarantee): after a successful sync with nothing in flight, every crash
  leaves the file's contents exactly as they were synced (past the size, its last page may come
  back zero: writeback's zeroing).
* `crash_append_old_block`: an append into the block holding the old end, then a crash: the new
  size may come back with the block's old bytes, stale ones included (`fs-config/crash.sh
  append-end`).
* `crash_wb_tail_zero`: the same append, then a crash: the appended byte may come back zero, though
  neither its stale value nor the written one is (writeback zeroes the page holding the end past
  the size, `ext4_bio_write_folio`; `notes/axiom-review/eof-page.md`, `pl-wb-zero`).
* `crash_new_block_zeros`: a new file's first write, then a crash: the new size may come back with
  zeros where the write was (ext4 commits the unwritten extent first; `crash.sh empty-write`).
* `crash_past_end_zeros` (a guarantee): a file grown past its durable size's last page, then a
  crash: the grown pages read zeros, whatever the disk held past the old end (durable zeros;
  `crash.sh shrink-grow`, `keep-size`).
* `trunc_same_synced_zero` (a guarantee): `ftruncate` to the same size, then a sync: a byte past the
  size in the page holding the end has the one candidate zero, whatever the disk held there
  (`ext4_block_truncate_page`; `notes/axiom-review/eof-page.md`, `trunc-eq`).
* `crash_current`: a crash may keep a file as it is, when its page cache is among its candidates
  (`CacheCand`). `CacheOk` (every file `CacheCand`; every change in flight's announced values
  candidates of its file) holds at the start (`cacheOk_init`), after every step (`cacheOk_step`,
  each case of `IsFsStep`) and after a crash (`cacheOk_crash`): so in every reachable state a crash
  that keeps every file as it is exists.
* `sectorWhole_durable`, `sectorWhole_reachable`: `SectorWhole` is satisfiable: a crash keeping
  every byte as of the last sync is a crash, and leaves every sector as one state of it; in every
  reachable state (`CacheOk`, which carries the stamp-0 candidate of every byte, `Stamp0`).
* `crash_overlap`: two overlapping calls in disjoint directories (a rename of the file `a` to `d`,
  and a create in `c/x` begun before the rename took effect): a crash may keep the create without
  the rename.
* `dirsync_new_dir` (a guarantee): after a successful `fsync` of the root, every crash keeps the
  directory made in it during the same run.
* `rmdir_open_fd`: `rmdir` of an empty directory succeeds while an fd is open on it.
-/
module

public import GooseLang.Ext.Fs.Lookup
public import GooseLang.Ext.Fs.Assumptions
public import GooseLang.Ext.Fs.CommitMono
public import GooseLang.Ext.Fs.CrashSizes
public import Perennial.Golang.Defn.PostLang

@[expose] public section

noncomputable section

namespace Perennial
namespace Fs
namespace Tests

def rootP : GoString := go!"/r"
def tB : GoString := go!"t"
def aB : GoString := go!"a"

def bx : w8 := 1
def byt : w8 := 2

/-- A crash leaving `ofDisk img sz`: a crash size and each byte a candidate. -/
theorem crashFile_of (st : OsState) (i : Ino) (f : OsFile) (img : Nat → w8) (sz : Nat)
    (hsc : f.crashSizes sz) (hc : ∀ b, ∃ s, (img b, s) ∈ f.cand b)
    (hmax : sz ≤ maxBytes := by simp [maxBytes, OsFile.ofBytes]) :
    CrashFile st i f (OsFile.ofDisk img sz) :=
  ⟨sz, img, .inl hsc, hmax, fun b => .inl (hc b), rfl⟩

/-- Write `c` at offset 0 as the change numbered `n`, announced and landed whole. -/
def wr (f : OsFile) (c : List w8) (n : Nat) : OsFile :=
  let ch := OsChange.ofWrite 0 f 0 c
  (f.announce ch n).land ch c.length (max f.size c.length)

theorem diskByte_lt (img : Nat → w8) {sz b : Nat} (hb : b < sz) : diskByte img sz b = img b := by
  simp only [diskByte]
  rw [if_pos (by simp only [pageIn, decide_eq_true_eq]; have := Nat.mul_div_le b 4096; omega)]

theorem diskByte_page0 (img : Nat → w8) (sz b : Nat) (hsz : 0 < sz) (hb : b < 4096) :
    diskByte img sz b = img b := by
  simp [diskByte, pageIn, Nat.div_eq_of_lt hb, hsz]

theorem diskByte_past (img : Nat → w8) (sz b : Nat) (h : sz ≤ 4096 * (b / 4096)) :
    diskByte img sz b = 0 := by
  simp [diskByte, pageIn]; omega

theorem diskByte_zero (img : Nat → w8) (b : Nat) : diskByte img 0 b = 0 :=
  diskByte_past img 0 b (Nat.zero_le _)

/-- The durable image of a list's bytes is the list's bytes, zero past its end. -/
theorem diskByte_list (c : List w8) (b : Nat) :
    diskByte (fun b => c.getD b 0) c.length b = c.getD b 0 := by
  unfold diskByte; split
  · rfl
  · rename_i h
    simp only [pageIn, decide_eq_true_eq, Nat.not_lt] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

/-- Writing a page's worth from offset 0 over a file no longer than it gives that page. -/
theorem written_full (f : OsFile) (x : List w8) (hle : f.size ≤ x.length) :
    f.written 0 x = x := by
  simp only [OsFile.written, Nat.zero_add, List.take_zero, List.nil_append]
  have hl : (f.resized (max f.size x.length)).length = x.length := by
    simp [OsFile.resized]; omega
  rw [List.drop_eq_nil_of_le (by omega), List.append_nil]

theorem mem_announce_old {f : OsFile} {e : w8 × Nat} {b : Nat} (h : e ∈ f.cand b) (c : OsChange)
    (n : Nat) : e ∈ (f.announce c n).cand b := by
  simp only [OsFile.announce]; split
  · exact List.mem_append_left _ h
  · exact h

theorem mem_announce_new (f : OsFile) {c : OsChange} {b : Nat} (h : inRange c.lo c.hi b = true)
    (n : Nat) : (c.val b, n) ∈ (f.announce c n).cand b := by
  simp only [OsFile.announce, h, ite_true]; exact List.mem_append_right _ (by simp)

/-- What a candidate of an announced byte is: one it had, or the announced value. -/
theorem mem_announce {f : OsFile} {c : OsChange} {b n : Nat} {e : w8 × Nat}
    (h : e ∈ (f.announce c n).cand b) : e ∈ f.cand b ∨ e = (c.val b, n) := by
  simp only [OsFile.announce] at h; split at h
  · rcases List.mem_append.1 h with h | h
    · exact .inl h
    · exact .inr (by simpa using h)
  · exact .inl h

theorem ofDisk_cand (img : Nat → w8) (sz b : Nat) :
    (OsFile.ofDisk img sz).cand b = [(diskByte img sz b, 0)] := rfl

/-- `wr`: the candidates and sizes, for a file no longer than what is written. -/
theorem wr_facts (f : OsFile) (c : List w8) (n : Nat) (hle : f.size ≤ c.length) :
    (∀ b, (b < c.length → (c.getD b 0, n) ∈ (wr f c n).cand b) ∧
      (∀ e, e ∈ f.cand b → e ∈ (wr f c n).cand b)) ∧
    (wr f c n).size = c.length ∧ (∀ s, f.crashSizes s → (wr f c n).crashSizes s) ∧
    (wr f c n).crashSizes c.length := by
  refine ⟨fun b => ⟨fun hb => ?_, fun e he => ?_⟩, ?_, ?_, ?_⟩
  · have hv : (OsChange.ofWrite 0 f 0 c).val b = c.getD b 0 := by
      show (f.written 0 c).getD b 0 = _
      rw [written_full f c hle]
    rw [← hv]
    exact mem_announce_new f (c := OsChange.ofWrite 0 f 0 c)
      (by simp only [OsChange.ofWrite, inRange]; simp; omega) n
  · exact mem_announce_old he _ _
  · simp only [wr, OsFile.land]; omega
  · intro s hs; simp only [wr, OsFile.land, OsFile.announce]; exact .inl hs
  · simp only [wr, OsFile.land, OsFile.announce]; right; split <;> omega

/-- A one-byte file written `X` then `Y` since its creation, never synced. -/
def fXY : OsFile := wr (wr newFile [bx] 1) [byt] 2

theorem fXY_facts : fXY.size = 1 ∧ fXY.crashSizes 0 ∧ fXY.crashSizes 1 ∧ (byt, 2) ∈ fXY.cand 0 ∧
    ∀ b, ((0 : w8), 0) ∈ fXY.cand b := by
  obtain ⟨hc1, hs1, hl1, hh1⟩ := wr_facts newFile [bx] 1 (by simp [newFile, OsFile.ofBytes, OsFile.ofDisk])
  obtain ⟨hc2, hs2, hl2, hh2⟩ := wr_facts (wr newFile [bx] 1) [byt] 2 (by rw [hs1]; simp)
  refine ⟨by rw [fXY, hs2]; rfl,
    by unfold fXY; exact hl2 0 (hl1 0 (by simp [newFile, OsFile.ofBytes, OsFile.ofDisk])),
    by unfold fXY; exact hh2,
    by unfold fXY; exact (hc2 0).1 (by simp), fun b => ?_⟩
  unfold fXY
  refine (hc2 b).2 _ ((hc1 b).2 _ ?_)
  simp [newFile, OsFile.ofBytes, ofDisk_cand, diskByte_zero]

/-- Before the crash: the file of inode 0 created as `t` in the root (inode 1), renamed to `a`,
neither committed. -/
def stOld : OsState :=
  { fs := { roots := [(rootP, 1)], treeDur := {[1 := ∅]},
            metaLog := [⟨.create 1 tB 0, 0⟩, ⟨.rename 1 tB 1 aB (.file 0) none, 1⟩],
            committed := fun _ => False, files := {[0 := fXY]}, nextIno := 2, stamp := 2 },
    proc := ProcState.empty, env := fun _ => go!"" }

/-- After: the crash kept the create, not the rename; `t` holds `Y`. -/
def stNew : OsState :=
  { fs := { roots := [(rootP, 1)], treeDur := replay [.create 1 tB 0] {[1 := ∅]},
            metaLog := [], committed := fun _ => False, files := {[0 := OsFile.ofBytes [byt]]},
            nextIno := 2, stamp := 2 },
    proc := ProcState.empty, env := fun _ => go!"" }

theorem entry_new (j : Ino) (b : GoString) :
    stNew.fs.treeDur.entry j b = if j = 1 ∧ b = tB then some (.file 0) else none := by
  simp only [stNew, replay, List.foldl, MetaOp.apply, Tree.upd, Tree.entry]
  by_cases hj : j = 1
  · subst hj; by_cases hb : b = tB
    · subst hb; simp
    · simp [hb, Ne.symm hb]
  · simp [hj, Ne.symm hj]

theorem named_new (i : Ino) : Named stNew.fs.treeDur i ↔ i = 0 := by
  constructor
  · rintro ⟨j, b, h⟩
    rw [entry_new] at h; split at h
    · cases h; rfl
    · cases h
  · rintro rfl; exact ⟨1, tB, by rw [entry_new]; simp⟩

theorem keptOps_first :
    keptOps stOld.fs.metaLog (fun x => x = 0) = [.create 1 tB 0] := by
  simp [keptOps, stOld, List.range_succ]

theorem closed_first : Closed stOld.fs.metaLog (fun x => x = 0) := by
  intro x y hx hf; subst hx; exact absurd hf.1 (Nat.not_lt_zero _)

/-- **A crash may keep the old name with the new bytes.** -/
theorem crash_old_name_new_bytes : OsCrash stOld stNew := by
  refine ⟨rfl, rfl, rfl, fun _ h => h, rfl, rfl,
    ⟨fun x => x = 0, fun x hx => by simp [hx, stOld], fun _ h => h.elim, closed_first,
      by rw [keptOps_first]; rfl⟩, fun i => ⟨fun hi => ?_, fun hi => ?_⟩, rfl⟩
  · obtain rfl := (named_new i).1 hi
    obtain ⟨hs, hlo, hhi, hc0, hcb⟩ := fXY_facts
    refine ⟨fXY, OsFile.ofBytes [byt], by simp [stOld], ?_, by simp [stNew]⟩
    refine crashFile_of _ _ _ _ _ hhi (fun b => ?_)
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact ⟨2, hc0⟩
    · refine ⟨0, ?_⟩
      have : [byt].getD b 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
      rw [this]; exact hcb b
  · have : i ≠ 0 := fun h => hi ((named_new i).2 h)
    simp [stNew, Ne.symm this]

/-! ## Crashes of one file -/

/-- One synced page `o` of a file, overwritten by `x` as change `n`, of which `k` bytes landed:
all of it, a short write, or none yet (the write still in flight). -/
def fMix (o x : List w8) (n k : Nat) : OsFile :=
  let ch := OsChange.ofWrite 0 (OsFile.ofBytes o) 0 x
  ((OsFile.ofBytes o).announce ch n).land ch k (max (OsFile.ofBytes o).size k)

/-- **A crash may leave any byte-wise mix of the old page and the new one** (mechanisms A and B, a
short write, a write in flight): each byte of the page old or new, the rest of the file zeros. -/
theorem crash_mix (st : OsState) (i : Ino) (o x : List w8) (ho : o.length = 4096)
    (hx : x.length = 4096) (n k : Nat) (hk : k ≤ 4096) (img : Nat → w8)
    (himg : ∀ b, (b < 4096 → img b = o.getD b 0 ∨ img b = x.getD b 0) ∧
      (4096 ≤ b → img b = 0)) :
    CrashFile st i (fMix o x n k) (OsFile.ofDisk img 4096) := by
  have hs0 : (OsFile.ofBytes o).size = 4096 := ho
  refine crashFile_of _ _ _ _ _
    (Or.inl (show (OsFile.ofBytes o).crashSizes 4096 by
      simp [OsFile.ofBytes, OsFile.ofDisk, ho]))
    (fun b => ?_)
  show ∃ s, (img b, s) ∈ ((OsFile.ofBytes o).announce (OsChange.ofWrite 0 (OsFile.ofBytes o) 0 x) n).cand b
  obtain ⟨hlt, hge⟩ := himg b
  have hbase : (diskByte (fun b => o.getD b 0) o.length b, 0) ∈ (OsFile.ofBytes o).cand b := by
    simp [OsFile.ofBytes, ofDisk_cand]
  rw [diskByte_list] at hbase
  by_cases hb : b < 4096
  · rcases hlt hb with h | h
    · exact ⟨0, by rw [h]; exact mem_announce_old hbase _ _⟩
    · refine ⟨n, ?_⟩
      have hv : (OsChange.ofWrite 0 (OsFile.ofBytes o) 0 x).val b = x.getD b 0 := by
        show ((OsFile.ofBytes o).written 0 x).getD b 0 = _
        rw [written_full (OsFile.ofBytes o) x (by rw [hs0]; omega)]
      rw [h, ← hv]
      exact mem_announce_new (OsFile.ofBytes o) (c := OsChange.ofWrite 0 (OsFile.ofBytes o) 0 x)
        (by simp only [OsChange.ofWrite, inRange, hs0, hx]; simp; omega) n
  · refine ⟨0, ?_⟩
    have h0 : o.getD b 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [hge (by omega), ← h0]; exact mem_announce_old hbase _ _

/-- **A machine crash may lose a write that was never synced**: `Y` written over `X`, no sync;
a crash may leave `X`. -/
theorem crash_loses_unsynced (st : OsState) (i : Ino) :
    CrashFile st i (wr (OsFile.ofBytes [bx]) [byt] 1) (OsFile.ofBytes [bx]) := by
  obtain ⟨hc, -, hl, hh⟩ := wr_facts (OsFile.ofBytes [bx]) [byt] 1 (by simp [OsFile.ofBytes, OsFile.ofDisk])
  refine crashFile_of _ _ _ _ _ (hl _ (by simp [OsFile.ofBytes, OsFile.ofDisk]))
    (fun b => ⟨0, (hc b).2 _ ?_⟩)
  show _ ∈ [(diskByte (fun b => [bx].getD b 0) [bx].length b, 0)]
  rw [diskByte_list]; exact List.mem_singleton_self _

/-- **After a successful sync, a crash leaves the file's contents exactly as synced** (a guarantee,
with no change in flight on it; past the size, its last page may come back zero). -/
theorem crash_after_sync (st : OsState) (i : Ino) (f f' : OsFile)
    (hnone : ∀ t c, st.proc.inflight !! t = some c → c.ino ≠ i)
    (hc : CrashFile st i (f.synced (fun _ => False)) f') :
    f'.contents = f.contents := by
  obtain ⟨sz, img, hsc, -, himg, rfl⟩ := hc
  have hsz : sz = f.size := by
    rcases hsc with h | ⟨t, c, ht, hi, -⟩
    · exact h
    · exact absurd hi (hnone t c ht)
  subst hsz
  have hi : ∀ b, b < f.size → img b = f.cache b := by
    intro b hb
    rcases himg b with ⟨s, h⟩ | ⟨⟨s, hs, hsb⟩, -⟩
    · simp [OsFile.synced] at h; rw [h.1, diskByte_lt _ hb]
    · have hs' : s = f.size := hs
      omega
  simp only [OsFile.contents, OsFile.ofDisk]
  refine List.map_congr_left (fun b hb => ?_)
  have hb := List.mem_range.1 hb
  rw [diskByte_lt _ hb, hi b hb]

/-- A one-byte file as a crash may find it on disk, its bytes `img` (stale past its end), `Y`
appended at 1 as change `n`. -/
def fApp (img : Nat → w8) (n : Nat) : OsFile :=
  let ch := OsChange.ofWrite 0 (OsFile.ofDisk img 1) 1 [byt]
  ((OsFile.ofDisk img 1).announce ch n).land ch 2 2

/-- `fApp`'s size is a crash size. -/
theorem fApp_crashSizes (img : Nat → w8) (n : Nat) : (fApp img n).crashSizes 2 :=
  Or.inr (by
    split
    · rfl
    · exact ⟨Nat.min_le_right _ _, Nat.le_max_right _ _⟩)

/-- **An append into the block holding the old end is not ordered**: a crash may keep the new size
with the block's old bytes, the stale one included. -/
theorem crash_append_old_block (st : OsState) (i : Ino) (img : Nat → w8) (n : Nat)
    (hz : ∀ b, 4096 ≤ b → img b = 0) :
    CrashFile st i (fApp img n) (OsFile.ofDisk img 2) := by
  refine crashFile_of _ _ _ _ _
    (fApp_crashSizes img n) (fun b => ⟨0, ?_⟩)
  show _ ∈ ((OsFile.ofDisk img 1).announce (OsChange.ofWrite 0 (OsFile.ofDisk img 1) 1 [byt]) n).cand b
  have hv : diskByte img 1 b = img b := by
    by_cases hb : b < 4096
    · exact diskByte_page0 img 1 b (by omega) hb
    · rw [diskByte_past img 1 b (by omega), hz b (by omega)]
  refine mem_announce_old ?_ _ _
  rw [ofDisk_cand, hv]; simp

/-- **Writeback zeroes the page holding the end past the size**: after the append of `Y` into the
block holding the old end, a crash may keep the new size with the appended byte zero, though its
candidates are the stale byte and `Y` (`ext4_bio_write_folio`; `eof-page.md`, `pl-wb-zero`). -/
theorem crash_wb_tail_zero (st : OsState) (i : Ino) (img : Nat → w8) (n : Nat)
    (hz : ∀ b, 4096 ≤ b → img b = 0) :
    CrashFile st i (fApp img n) (OsFile.ofDisk (fun b => if b = 1 then 0 else img b) 2) := by
  refine ⟨2, _, .inl (fApp_crashSizes img n), by simp [maxBytes], fun b => ?_, rfl⟩
  by_cases hb1 : b = 1
  · subst hb1
    exact .inr ⟨⟨1, Or.inl (rfl : (1 : Nat) = 1), Nat.le_refl 1⟩, by simp⟩
  refine .inl ⟨0, ?_⟩
  show ((if b = 1 then (0 : w8) else img b), 0) ∈
    ((OsFile.ofDisk img 1).announce (OsChange.ofWrite 0 (OsFile.ofDisk img 1) 1 [byt]) n).cand b
  rw [if_neg hb1]
  have hv : diskByte img 1 b = img b := by
    by_cases hb : b < 4096
    · exact diskByte_page0 img 1 b (by omega) hb
    · rw [diskByte_past img 1 b (by omega), hz b (by omega)]
  refine mem_announce_old ?_ _ _
  rw [ofDisk_cand, hv]; simp

/-- **A new block may come back as zeros under the size that covers it** (ext4 with
`dioread_nolock` commits the unwritten extent with the size before the data). -/
theorem crash_new_block_zeros (st : OsState) (i : Ino) (n : Nat) :
    CrashFile st i (wr (OsFile.ofBytes []) [byt] n) (OsFile.ofDisk (fun _ => 0) 1) := by
  obtain ⟨hc, -, hl, hh⟩ := wr_facts (OsFile.ofBytes []) [byt] n (by simp [OsFile.ofBytes, OsFile.ofDisk])
  refine crashFile_of _ _ _ _ _ hh (fun b => ⟨0, (hc b).2 _ ?_⟩)
  simp [OsFile.ofBytes, ofDisk_cand, diskByte_zero]

/-- A file of size 1 as a crash may find it on disk, its bytes `img` (stale past its end), grown
to 8192 bytes as change `n`. -/
def fGrow (img : Nat → w8) (n : Nat) : OsFile :=
  let ch := OsChange.ofResize 0 (OsFile.ofDisk img 1) 8192 true
  ((OsFile.ofDisk img 1).announce ch n).land ch ch.hi ch.target

/-- **Durable zeros** (a guarantee): after the file is grown past its durable size's last page, a
crash leaves the grown pages zeros, whatever the disk held past the old end. -/
theorem crash_past_end_zeros (st : OsState) (i : Ino) (img : Nat → w8) (n : Nat) (f' : OsFile)
    (hc : CrashFile st i (fGrow img n) f') (b : Nat) (hb : 4096 ≤ b) : f'.cache b = 0 := by
  obtain ⟨sz, img', -, -, himg, rfl⟩ := hc
  obtain ⟨s, h⟩ | ⟨-, h0⟩ := himg b
  rotate_left
  · simp only [OsFile.ofDisk, diskByte, h0]; split <;> rfl
  have hcand : (fGrow img n).cand b =
      ((OsFile.ofDisk img 1).announce (OsChange.ofResize 0 (OsFile.ofDisk img 1) 8192 true) n).cand b :=
    rfl
  rw [hcand] at h
  have hv : img' b = 0 := by
    rcases mem_announce h with h | h
    · rw [ofDisk_cand, diskByte_past img 1 b (by omega)] at h
      simp at h; exact h.1
    · exact (Prod.mk.inj h).1
  simp only [OsFile.ofDisk, diskByte, hv]; split <;> rfl

/-- **A truncate's size is exact at a crash** (a guarantee, `data_truncate_size_exact.go`): with
no change in flight, a crash after the file of size 1 was grown to 8192 by `ftruncate` and not
synced leaves it at 1 or 8192, never in between. -/
theorem crash_trunc_size_exact (st : OsState) (i : Ino) (img : Nat → w8) (n : Nat) (f' : OsFile)
    (hnone : ∀ t c, st.proc.inflight !! t = some c → c.ino ≠ i)
    (hc : CrashFile st i (fGrow img n) f') : f'.size = 1 ∨ f'.size = 8192 := by
  obtain ⟨sz, img', h, -, -, rfl⟩ := hc
  show sz = 1 ∨ sz = 8192
  rcases h with (h | h) | ⟨t, c, ht, hi, -⟩
  · exact .inl h
  · right
    first
      | exact h
      | simpa [OsChange.ofResize, OsChangeKind.isTrunc] using h
  · exact absurd hi (hnone t c ht)

/-- A file of size 5000 as a crash may find it on disk (its bytes `img`, stale past its end),
truncated to the same size as change `n` (`ftruncate(5000)`), then synced. -/
def fTruncSynced (img : Nat → w8) (n : Nat) : OsFile :=
  let ch := OsChange.ofResize 0 (OsFile.ofDisk img 5000) 5000 true
  (((OsFile.ofDisk img 5000).announce ch n).land ch ch.hi ch.target).synced (fun _ => False)

/-- **`ftruncate` zeroes the rest of the page holding the old end** (a guarantee, P2 of
`notes/axiom-review/eof-page.md`; measured `trunc-eq`): after `ftruncate` to the same size and a
sync, a byte past the size in the page holding the end has the one candidate `(0, 0)`, whatever
the disk held there; so a crash leaves it zero. -/
theorem trunc_same_synced_zero (img : Nat → w8) (n b : Nat) (h1 : 5000 ≤ b) (h2 : b < 8192) :
    (fTruncSynced img n).cand b = [(0, 0)] := by
  have hp : pageIn 5000 b = true := by simp only [pageIn, decide_eq_true_eq]; omega
  have he : pageEnd 5000 = 8192 := by decide
  have hr : inRange 5000 8192 b = true := by
    simp only [inRange, Bool.and_eq_true, decide_eq_true_eq]; omega
  have hs : (OsFile.ofDisk img 5000).size = 5000 := rfl
  simp [fTruncSynced, OsFile.synced, OsFile.land, OsChange.ofResize, diskByte, hp, he, hr, hs]

/-- Every byte has a candidate stamped 0 (its value as of the last sync). -/
def Stamp0 (f : OsFile) : Prop := ∀ b, ∃ v, (v, 0) ∈ f.cand b

/-- The page cache is among the candidates, byte by byte, every byte has a candidate stamped 0,
and the size is in its range. -/
def CacheCand (f : OsFile) : Prop :=
  ((∀ b, ∃ s, (f.cache b, s) ∈ f.cand b) ∧ Stamp0 f) ∧ f.crashSizes f.size ∧
    ∀ s, f.crashSizes s → s ≤ maxBytes

/-- **A crash may keep a file as it is** (its page cache and size; the pages past the size zeros):
the crash rule never leaves a file without a crash. -/
theorem crash_current (st : OsState) (i : Ino) (f : OsFile) (hok : CacheCand f) :
    CrashFile st i f (OsFile.ofDisk f.cache f.size) :=
  crashFile_of _ _ _ _ _ hok.2.1 hok.1.1 (hok.2.2 _ hok.2.1)

theorem cacheCand_ofDisk (img : Nat → w8) (sz : Nat) (hmax : sz ≤ maxBytes) :
    CacheCand (OsFile.ofDisk img sz) :=
  ⟨⟨fun b => ⟨0, by simp [OsFile.ofDisk]⟩, fun _ => ⟨_, List.mem_singleton_self _⟩⟩,
    OsFile.sizes_ofDisk hmax⟩

theorem cacheCand_announce {f : OsFile} (hok : CacheCand f) (c : OsChange) (n : Nat) :
    CacheCand (f.announce c n) := by
  refine ⟨⟨fun b => ?_, fun b => ?_⟩, hok.2.1, hok.2.2⟩
  · obtain ⟨s, h⟩ := hok.1.1 b
    exact ⟨s, mem_announce_old h c n⟩
  · obtain ⟨v, h⟩ := hok.1.2 b
    exact ⟨v, mem_announce_old h c n⟩

theorem cacheCand_synced {f : OsFile} (hok : CacheCand f) (busy : Nat → Prop)
    [DecidablePred busy] : CacheCand (f.synced busy) := by
  refine ⟨⟨fun b => ?_, fun b => ?_⟩, OsFile.sizes_synced hok.2⟩
  · simp only [OsFile.synced]; split
    · exact hok.1.1 b
    · exact ⟨0, by simp⟩
  · simp only [OsFile.synced]; split
    · exact hok.1.2 b
    · exact ⟨_, List.mem_singleton_self _⟩

/-- Landing a change keeps `CacheCand` when its announced values are candidates up to where it
lands. -/
theorem cacheCand_land {f : OsFile} (hok : CacheCand f) (c : OsChange) (e sz : Nat)
    (hv : ∀ b, inRange c.lo e b = true → ∃ s, (c.val b, s) ∈ f.cand b) (hmax : sz ≤ maxBytes) :
    CacheCand (f.land c e sz) := by
  refine ⟨⟨fun b => ?_, hok.1.2⟩, OsFile.sizes_land hok.2 hmax⟩
  simp only [OsFile.land]; split
  · exact hv b (by assumption)
  · exact hok.1.1 b

/-! ## The page cache is always a crash candidate -/

/-- **The invariant**: every file's page cache is among its candidates (and its size in its range);
every change in flight is on an existing file, its announced values are candidates there, and a
write's announced bytes end where its data does; every inode in use is below `nextIno`. -/
def CacheOk (st : OsState) : Prop :=
  (∀ i f, st.fs.files !! i = some f → CacheCand f) ∧
  (∀ t c, st.proc.inflight !! t = some c → ∃ f, st.fs.files !! c.ino = some f ∧
    (∀ b, inRange c.lo c.hi b = true → ∃ s, (c.val b, s) ∈ f.cand b) ∧
    (∀ off data, c.kind = .write off data → c.hi = off + data.length) ∧
    (∀ sz, c.kind = .falloc sz → c.hi = c.target) ∧ c.lo ≤ maxBytes) ∧
  (∀ i, i ∈ st.fs.files → i < st.fs.nextIno)

theorem cacheOk_of_eq {st st' : OsState} (h : CacheOk st) (hf : st'.fs.files = st.fs.files)
    (hi : st'.proc.inflight = st.proc.inflight) (hn : st.fs.nextIno ≤ st'.fs.nextIno) :
    CacheOk st' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i f hf' => h1 i f (hf ▸ hf'), fun t c ht => ?_, fun i hi' => ?_⟩
  · rw [hi] at ht; rw [hf]; exact h2 t c ht
  · rw [hf] at hi'; exact Nat.lt_of_lt_of_le (h3 i hi') hn

/-- Replacing the file of `i` by `g` keeps the invariant when `g`'s page cache is a candidate and,
under every change in flight on `i`, `g` keeps the candidates `f` had. -/
theorem cacheOk_setFile {st : OsState} (h : CacheOk st) {i : Ino} {f g : OsFile}
    (hf : st.fs.files !! i = some f) (hg : CacheCand g)
    (hkeep : ∀ t c, st.proc.inflight !! t = some c → c.ino = i → ∀ b, inRange c.lo c.hi b = true →
      ∀ e, e ∈ f.cand b → e ∈ g.cand b) :
    CacheOk (st.setFile i g) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun j f' hj => ?_, fun t c ht => ?_, fun j hj => ?_⟩
  · simp only [OsState.setFile, GMap.lookup_insert_eq_iff] at hj
    split at hj
    · cases hj; exact hg
    · exact h1 j f' hj
  · obtain ⟨f', hf', hv, hw⟩ := h2 t c ht
    simp only [OsState.setFile, GMap.lookup_insert_eq_iff]
    split
    · rename_i hci
      rw [← hci, hf] at hf'; cases hf'
      refine ⟨g, rfl, fun b hb => ?_, hw⟩
      obtain ⟨s, hs⟩ := hv b hb
      exact ⟨s, hkeep t c ht hci.symm b hb _ hs⟩
    · exact ⟨f', hf', hv, hw⟩
  · simp only [OsState.setFile, GMap.mem_iff, GMap.lookup_insert_eq_iff] at hj ⊢
    split at hj
    · rename_i hji; subst hji; exact h3 _ (by rw [GMap.mem_iff, hf]; rfl)
    · exact h3 j hj

/-- A change's first step (announce, then in flight) keeps the invariant. -/
theorem cacheOk_start {st : OsState} (h : CacheOk st) {i : Ino} {f : OsFile} (t : Nat)
    (c : OsChange) (hf : st.fs.files !! i = some f) (hci : c.ino = i)
    (hw : (∀ off data, c.kind = .write off data → c.hi = off + data.length) ∧
      (∀ sz, c.kind = .falloc sz → c.hi = c.target) ∧ c.lo ≤ maxBytes) :
    CacheOk ((st.stampFile i (f.announce c)).addInflight t c) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [CacheOk, OsState.addInflight, OsState.stampFile, GMap.lookup_insert_eq_iff,
    GMap.mem_iff]
  refine ⟨fun j f' hj => ?_, fun t' c' ht => ?_, fun j hj => ?_⟩
  · split at hj
    · cases hj; exact cacheCand_announce (h1 i f hf) c _
    · exact h1 j f' hj
  · split at ht
    · cases ht
      refine ⟨f.announce c (st.fs.stamp + 1), by rw [if_pos hci.symm], fun b hb => ?_, hw⟩
      exact ⟨_, mem_announce_new f hb _⟩
    · obtain ⟨f', hf', hv, hw'⟩ := h2 t' c' ht
      split
      · rename_i he; rw [← he, hf] at hf'; cases hf'
        exact ⟨_, rfl, fun b hb => by
          obtain ⟨s, hs⟩ := hv b hb; exact ⟨s, mem_announce_old hs c _⟩, hw'⟩
      · exact ⟨f', hf', hv, hw'⟩
  · split at hj
    · rename_i he; subst he; exact h3 _ (by rw [GMap.mem_iff, hf]; rfl)
    · exact h3 j hj

/-- A change's second step (out of flight, landed up to `e ≤ hi`) keeps the invariant. -/
theorem cacheOk_doneInflight {st : OsState} (h : CacheOk st) (t : Nat) :
    CacheOk (st.doneInflight t) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun t' c' ht' => ?_, h3⟩
  simp only [OsState.doneInflight, GMap.lookup_delete_iff] at ht'
  split at ht'
  · cases ht'
  · exact h2 t' c' ht'

theorem cacheOk_finish {st : OsState} (h : CacheOk st) {t : Nat} {c : OsChange} {f : OsFile}
    (ht : st.proc.inflight !! t = some c) (hf : st.fs.files !! c.ino = some f) (e sz : Nat)
    (hmax : sz ≤ maxBytes)
    (he : ∀ b, inRange c.lo e b = true → inRange c.lo c.hi b = true) :
    CacheOk ((st.doneInflight t).setFile c.ino (f.land c e sz)) := by
  obtain ⟨f0, hf0, hv, -⟩ := h.2.1 t c ht
  rw [hf] at hf0; cases hf0
  exact cacheOk_setFile (cacheOk_doneInflight h t) hf
    (cacheCand_land (h.1 _ _ hf) c e sz (fun b hb => hv b (he b hb)) hmax)
    (fun _ _ _ _ _ _ e' he' => he')

/-- A successful sync keeps the invariant: the bytes under the change in flight keep their
candidates. -/
theorem cacheOk_sync {st : OsState} (h : CacheOk st) {i : Ino} {f : OsFile}
    {_ : DecidablePred (InflightAt st i ·)}
    (hf : st.fs.files !! i = some f) :
    CacheOk (st.setFile i (f.synced (InflightAt st i ·))) :=
  cacheOk_setFile h hf (cacheCand_synced (h.1 i f hf) _) fun t c ht hci b hb e he => by
    simp only [OsFile.synced]
    rw [if_pos ⟨t, c, ht, hci, hb⟩]; exact he

/-- A crash leaves the invariant: every file is on disk, nothing is in flight. -/
theorem cacheOk_crash {st st' : OsState} (h : CacheOk st) (hc : MachineCrash st st') :
    CacheOk st' := by
  obtain ⟨hp, -, -, -, hn, -, -, hfiles, -⟩ := hc
  refine ⟨fun i f' hf' => ?_, fun t c ht => by simp [hp, ProcState.empty] at ht, fun i hi => ?_⟩
  · by_cases hn' : Named st'.fs.treeDur i
    · obtain ⟨f, f'', -, ⟨sz, img, -, hmx, -, rfl⟩, hf''⟩ := (hfiles i).1 hn'
      rw [hf''] at hf'; cases hf'; exact cacheCand_ofDisk img sz hmx
    · rw [(hfiles i).2 hn'] at hf'; cases hf'
  · rw [hn]
    by_cases hn' : Named st'.fs.treeDur i
    · obtain ⟨f, -, hf, -, -⟩ := (hfiles i).1 hn'
      exact h.2.2 i (by rw [GMap.mem_iff, hf]; rfl)
    · rw [GMap.mem_iff, (hfiles i).2 hn'] at hi; cases hi

/-- Replacing the file of `i` with no change in flight on it, by any `g n` whose page cache is a
candidate, under the next stamp, keeps the invariant. -/
theorem cacheOk_stampFile {st : OsState} (h : CacheOk st) {i : Ino} {f : OsFile}
    (hf : st.fs.files !! i = some f) (g : Nat → OsFile) (hg : ∀ n, CacheCand (g n))
    (hnb : ¬ BusyAt st i) : CacheOk (st.stampFile i g) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [CacheOk, OsState.stampFile, GMap.lookup_insert_eq_iff, GMap.mem_iff]
  refine ⟨fun j f' hj => ?_, fun t c ht => ?_, fun j hj => ?_⟩
  · split at hj
    · cases hj; exact hg _
    · exact h1 j f' hj
  · obtain ⟨f', hf', hv, hw⟩ := h2 t c ht
    split
    · rename_i he; exact absurd ⟨t, c, ht, he.symm⟩ hnb
    · exact ⟨f', hf', hv, hw⟩
  · split at hj
    · rename_i he; subst he; exact h3 _ (by rw [GMap.mem_iff, hf]; rfl)
    · exact h3 j hj

/-- A new file at the next inode keeps the invariant (no change is in flight there, every inode in
use being below it), with the next inode taken. -/
theorem cacheOk_newFile {st : OsState} (h : CacheOk st) :
    CacheOk ((st.setFile st.fs.nextIno newFile).takeIno) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [CacheOk, OsState.takeIno, OsState.setFile, GMap.lookup_insert_eq_iff, GMap.mem_iff]
  refine ⟨fun j f' hj => ?_, fun t c ht => ?_, fun j hj => ?_⟩
  · split at hj
    · cases hj; exact cacheCand_ofDisk _ _ (Nat.zero_le _)
    · exact h1 j f' hj
  · obtain ⟨f', hf', hv, hw⟩ := h2 t c ht
    split
    · rename_i he
      have := h3 c.ino (by rw [GMap.mem_iff, hf']; rfl)
      exact absurd this (by rw [← he]; exact Nat.lt_irrefl _)
    · exact ⟨f', hf', hv, hw⟩
  · split at hj
    · rename_i he; rw [← he]; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h3 j hj)

theorem cacheOk_metaDo {st : OsState} (h : CacheOk st) (o : MetaOp) (start : Nat) :
    CacheOk (st.metaDo o start) := cacheOk_of_eq h rfl rfl (Nat.le_refl _)

theorem cacheOk_metaEnd {st : OsState} (h : CacheOk st) (t : Nat) :
    CacheOk (st.metaEnd t) := cacheOk_of_eq h rfl rfl (Nat.le_refl _)

theorem cacheOk_takeIno {st : OsState} (h : CacheOk st) : CacheOk st.takeIno :=
  cacheOk_of_eq h rfl rfl (Nat.le_succ _)

theorem cacheOk_setProc {st : OsState} (h : CacheOk st) (p : ProcState)
    (hp : p.inflight = st.proc.inflight) : CacheOk (st.setProc p) :=
  cacheOk_of_eq h rfl hp (Nat.le_refl _)

/-- `open`'s effect keeps the invariant. -/
theorem cacheOk_openEffect {st st1 : OsState} (h : CacheOk st) {p : GoString} {acc : Nat}
    {creat trunc : Bool} {start : Nat} {tgt : Node}
    (hnb : trunc = true → ∀ i, st.lookup p = some (.file i) → ¬ BusyAt st i)
    (he : OpenEffect st p acc creat trunc start st1 tgt) : CacheOk st1 := by
  unfold OpenEffect at he
  split at he
  · obtain ⟨-, -, -, rfl, -⟩ := he; exact h
  · rename_i i hl
    obtain ⟨⟨f, hf, rfl⟩, -⟩ := he
    split
    · rename_i htr
      refine cacheOk_stampFile h hf _ (fun n => cacheCand_land
        (cacheCand_announce (h.1 _ _ hf) _ n) _ _ _ (fun b hb => ⟨n, mem_announce_new f hb n⟩)
        (Nat.zero_le _))
        (hnb htr i hl)
    · exact h
  · obtain ⟨-, j, b, -, rfl, -⟩ := he
    exact cacheOk_metaDo (cacheOk_newFile h) _ _

/-- **Every step keeps the invariant**: the page cache is always among the crash candidates. -/
theorem cacheOk_step [GooseExts] [GoGlobalContext] {op : String} {v : val} {st st' : OsState}
    {e' : Expr} (h : CacheOk st) (hs : IsFsStep op v st e' st') : CacheOk st' := by
  unfold IsFsStep at hs
  split at hs
  next => -- Open
    rcases hs with ⟨p, fl, t, start, -, -, -, -, hr⟩ | ⟨p, fl, t, start, -, -, -, -, -, hr⟩
    · dsimp only at hr
      obtain ⟨hg, hr⟩ := hr
      rcases hr with ⟨-, -, st1, tgt, fd, he, -, rfl, -⟩ | ⟨e, -, -, -, rfl | ⟨-, tgt, he⟩⟩
      · have h1 := cacheOk_openEffect (cacheOk_metaEnd h t) hg he
        cases tgt <;> exact cacheOk_setProc h1 _ rfl
      · exact cacheOk_metaEnd h t
      · exact cacheOk_openEffect (cacheOk_metaEnd h t) hg he
    · rcases hr with ⟨-, fd, -, rfl, -⟩ | ⟨e, -, rfl, -⟩
      · exact cacheOk_setProc (cacheOk_metaEnd h t) _ rfl
      · exact cacheOk_metaEnd h t
  next => -- PRead
    obtain ⟨-, -, -, -, -, -, -, -, -, -, rfl, -⟩ := hs; exact h
  next => -- PWriteStart
    obtain ⟨-, off, data, d, f, t, -, -, -, -, -, hf, -, -, -, hst, -⟩ := hs
    subst hst
    exact cacheOk_start h t _ hf rfl ⟨fun o dd hk => by
      simp only [OsChange.ofWrite, OsChangeKind.write.injEq] at hk ⊢
      obtain ⟨rfl, rfl⟩ := hk; rfl, fun sz hk => by simp [OsChange.ofWrite] at hk,
      by have := (h.1 _ _ hf).2.2 _ (h.1 _ _ hf).2.1; simp only [OsChange.ofWrite]; omega⟩
  next => -- PWriteFinish
    obtain ⟨t, c, off, data, f, k, e, -, ht, hk, hf, hkl, -, -, hkm, hst, -⟩ := hs
    subst hst
    obtain ⟨-, -, -, hw⟩ := h.2.1 t c ht
    have hhi := hw.1 off data hk
    have hmx := (h.1 _ _ hf).2.2 _ (h.1 _ _ hf).2.1
    have hclo := hw.2.2
    refine cacheOk_finish h ht hf _ _ (by split <;> omega) fun b hb => ?_
    split at hb
    · simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at hb; omega
    · simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at hb ⊢; omega
  next => -- Fstat
    obtain ⟨-, -, -, -, -, -, rfl, -⟩ := hs; exact h
  next => -- FtruncateStart
    obtain ⟨-, sz, t, d, f, -, -, -, -, -, hf, -, -, hst, -⟩ := hs
    subst hst
    exact cacheOk_start h t _ hf rfl ⟨fun o dd hk => by simp [OsChange.ofResize] at hk,
      fun sz hk => by simp [OsChange.ofResize] at hk,
      by have := (h.1 _ _ hf).2.2 _ (h.1 _ _ hf).2.1; simp only [OsChange.ofResize]; omega⟩
  next => -- FtruncateFinish
    obtain ⟨t, c, sz, f, -, ht, -, hf, hr⟩ := hs
    dsimp only at hr
    rcases hr with ⟨htm, rfl, -⟩ | ⟨e, -, -, rfl | ⟨htm, rfl⟩⟩
    · exact cacheOk_finish h ht hf _ _ htm fun b hb => by
        simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at hb ⊢; omega
    · exact cacheOk_doneInflight h t
    · exact cacheOk_finish h ht hf _ _ htm fun b hb => by
        simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at hb ⊢; omega
  next => -- Fsync
    obtain ⟨-, d, f, -, -, hf, ⟨rfl, -⟩ | ⟨e, -, -, -, rfl⟩⟩ := hs
    · exact cacheOk_sync h hf
    · exact h
  next => -- Flock
    obtain ⟨_, _, _, _, _, -, -, -, hl⟩ := hs
    rcases lockStep_cases hl with rfl | ⟨x, rfl⟩
    · exact h
    · exact cacheOk_setProc h _ rfl
  next => -- Close
    obtain ⟨-, -, -, -, -, rfl, -⟩ := hs; exact cacheOk_setProc h _ rfl
  next => -- Mmap
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ⟨base, -, -, -, rfl, -⟩ | ⟨e, -, rfl, -⟩⟩ := hs
    · exact cacheOk_setProc h _ rfl
    · exact h
  next => -- Munmap
    obtain ⟨base, -, -, -, -, -, -, -, hr⟩ := hs
    dsimp only at hr
    rcases hr with ⟨rfl, -⟩ | ⟨e, -, -, rfl | rfl⟩
    · exact cacheOk_setProc h _ rfl
    · exact h
    · exact cacheOk_setProc h _ rfl
  next => -- FdKind
    obtain ⟨-, -, rfl, -⟩ := hs; exact h
  next => -- WriteEmpty
    obtain ⟨-, -, -, rfl, -⟩ := hs; exact h
  next => -- OutSync
    obtain ⟨-, -, -, -, rfl, -⟩ := hs; exact h
  next => -- OutClose
    obtain ⟨-, -, -, -, rfl, -⟩ := hs; exact cacheOk_setProc h _ rfl
  next => -- PathKind
    obtain ⟨-, -, rfl, -⟩ := hs; exact h
  next => -- CallBegin
    obtain ⟨-, -, -, -, -, rfl, -⟩ := hs; exact cacheOk_setProc h _ rfl
  next => -- DirSync
    obtain ⟨-, -, -, -, ⟨rfl, -⟩ | ⟨e, -, -, rfl⟩⟩ := hs
    · exact cacheOk_of_eq h rfl rfl (Nat.le_refl _)
    · exact h
  next => -- DirClose
    obtain ⟨-, -, -, -, -, rfl, -⟩ := hs; exact cacheOk_setProc h _ rfl
  next => -- DirReadNext
    obtain ⟨-, -, -, -, -, -, -, -, ⟨b, -, -, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨e, -, -, rfl, -⟩⟩ := hs
    all_goals exact cacheOk_setProc h _ rfl
  next => -- LstatDir
    obtain ⟨-, -, -, t, -, -, -, -, rfl, -⟩ := hs; exact cacheOk_metaEnd h t
  next => -- Rename
    obtain ⟨s0, t0, k, start, -, -, -, -, -, -, hr⟩ := hs
    dsimp only at hr
    rcases hr with ⟨-, -, -, o, -, ⟨rfl, -⟩ | ⟨e, -, -, rfl | rfl⟩⟩ | ⟨-, -, -, rfl, -⟩ | ⟨e, -, -, rfl⟩
    · exact cacheOk_metaDo (cacheOk_metaEnd h k) _ _
    · exact cacheOk_metaEnd h k
    · exact cacheOk_metaDo (cacheOk_metaEnd h k) _ _
    · exact cacheOk_metaEnd h k
    · exact cacheOk_metaEnd h k
  next => -- Unlink
    obtain ⟨p0, k, start, -, -, -, hr⟩ := hs
    dsimp only at hr
    rcases hr with ⟨-, -, -, -, -, -, ⟨rfl, -⟩ | ⟨e, -, -, rfl | rfl⟩⟩ | ⟨e, -, -, rfl⟩
    · exact cacheOk_metaDo (cacheOk_metaEnd h k) _ _
    · exact cacheOk_metaEnd h k
    · exact cacheOk_metaDo (cacheOk_metaEnd h k) _ _
    · exact cacheOk_metaEnd h k
  next => -- Rmdir
    obtain ⟨p0, k, start, -, -, -, hr⟩ := hs
    dsimp only at hr
    rcases hr with ⟨-, -, -, -, -, -, ⟨rfl, -⟩ | ⟨e, -, -, rfl | rfl⟩⟩ | ⟨e, -, -, rfl⟩
    · exact cacheOk_metaDo (cacheOk_metaEnd h k) _ _
    · exact cacheOk_metaEnd h k
    · exact cacheOk_metaDo (cacheOk_metaEnd h k) _ _
    · exact cacheOk_metaEnd h k
  next => -- Unlinkat
    obtain ⟨fd0, b0, df0, k, start, p0, -, -, -, -, hr⟩ := hs
    dsimp only at hr
    rcases hr with ⟨-, -, -, ⟨rfl, -⟩ | ⟨e, -, -, rfl | rfl⟩⟩ | ⟨e, -, -, rfl⟩
    · exact cacheOk_metaDo (cacheOk_metaEnd h k) _ _
    · exact cacheOk_metaEnd h k
    · exact cacheOk_metaDo (cacheOk_metaEnd h k) _ _
    · exact cacheOk_metaEnd h k
  next => -- Rmdirat
    obtain ⟨fd0, b0, df0, k, start, p0, -, -, -, -, hr⟩ := hs
    dsimp only at hr
    rcases hr with ⟨-, -, -, -, ⟨rfl, -⟩ | ⟨e, -, -, rfl | rfl⟩⟩ | ⟨e, -, -, rfl⟩
    · exact cacheOk_metaDo (cacheOk_metaEnd h k) _ _
    · exact cacheOk_metaEnd h k
    · exact cacheOk_metaDo (cacheOk_metaEnd h k) _ _
    · exact cacheOk_metaEnd h k
  next => -- Openat
    obtain ⟨fd0, b0, df0, -, -, -, hr⟩ := hs
    rcases hr with ⟨-, -, -, -, -, rfl, -⟩ | ⟨e, -, rfl, -⟩
    · exact cacheOk_setProc h _ rfl
    · exact h
  next => -- Mkdir
    obtain ⟨p0, k, start, -, -, -, hr⟩ := hs
    dsimp only at hr
    rcases hr with ⟨-, -, -, -, -, ⟨rfl, -⟩ | ⟨e, -, -, rfl | rfl⟩⟩ | ⟨e, -, -, rfl⟩
    · exact cacheOk_metaDo (cacheOk_takeIno (cacheOk_metaEnd h k)) _ _
    · exact cacheOk_metaEnd h k
    · exact cacheOk_metaDo (cacheOk_takeIno (cacheOk_metaEnd h k)) _ _
    · exact cacheOk_metaEnd h k
  next => -- FallocStart
    obtain ⟨-, off, len, t, d, f, -, -, -, -, -, -, hf, -, -, hst, -⟩ := hs
    subst hst
    exact cacheOk_start h t _ hf rfl ⟨fun o dd hk => by simp [OsChange.ofResize] at hk,
      fun sz hk => by simp only [OsChange.ofResize, Bool.false_eq_true, if_false]; omega,
      by have := (h.1 _ _ hf).2.2 _ (h.1 _ _ hf).2.1; simp only [OsChange.ofResize]; omega⟩
  next => -- FallocFinish
    obtain ⟨t, c, sz, f, -, ht, hck, hf, hr⟩ := hs
    dsimp only at hr
    rcases hr with ⟨htm, rfl, -⟩ | ⟨e, -, -, rfl | ⟨htm, w, hlo, hw, rfl⟩⟩
    · exact cacheOk_finish h ht hf _ _ htm fun b hb => hb
    · exact cacheOk_doneInflight h t
    · have hhi : c.hi ≤ maxBytes := by
        obtain ⟨-, -, -, hw⟩ := h.2.1 t c ht
        rw [hw.2.1 sz hck]; exact htm
      exact cacheOk_finish h ht hf _ _ (by omega) fun b hb => by
        simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at hb ⊢; omega
  next => -- FallocKeep
    obtain ⟨-, -, -, -, -, -, -, -, -, -, rfl, -⟩ := hs; exact h
  next => -- OfdLock
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, hl⟩ := hs
    rcases lockStep_cases hl with rfl | ⟨x, rfl⟩
    · exact h
    · exact cacheOk_setProc h _ rfl
  next => -- Madvise
    obtain ⟨-, -, -, -, -, -, rfl, -⟩ := hs; exact h
  next => exact hs.elim

/-- The invariant holds at the start: every file is on disk, nothing is in flight. -/
theorem cacheOk_init {st : OsState} (h : FsInit st) : CacheOk st := by
  obtain ⟨hp, -, -, -, -, -, hf, hlt, -⟩ := h
  refine ⟨fun i f hi => ?_, fun t c ht => by simp [hp, ProcState.empty] at ht, hlt⟩
  obtain ⟨-, img, sz, hmx, rfl⟩ := hf i f hi
  exact cacheCand_ofDisk img sz hmx

/-- `valAt l 0` is a candidate, when `l` has one stamped 0. -/
theorem valAt_mem (l : Cands) (h : ∃ v, (v, 0) ∈ l) : ∃ s, (valAt l 0, s) ∈ l := by
  obtain ⟨v, hv⟩ := h
  have hne : l.filter (·.2 ≤ 0) ≠ [] := by
    intro he
    have : (v, 0) ∈ l.filter (·.2 ≤ 0) := List.mem_filter.2 ⟨hv, by simp⟩
    rw [he] at this; simp at this
  obtain ⟨e, he⟩ : ∃ e, (l.filter (·.2 ≤ 0)).getLast? = some e := by
    cases hl : (l.filter (·.2 ≤ 0)).getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 hl) hne
    | some e => exact ⟨e, rfl⟩
  have hm : e ∈ l := (List.mem_filter.1 (List.mem_of_getLast? he)).1
  have hv : valAt l 0 = e.1 := by simp only [valAt, he, Option.map_some, Option.getD_some]
  exact ⟨e.2, by rw [hv]; exact hm⟩

/-- **`SectorWhole` is satisfiable**: the crash that keeps every byte as of the last sync (its
candidate stamped 0), at its size (a crash size), is a crash, and leaves each sector below its size
the state as of change 0. -/
theorem sectorWhole_durable (st : OsState) (i : Ino) (f : OsFile) (hsz : f.crashSizes f.size)
    (hmax : f.size ≤ maxBytes) (h0 : ∀ b, ∃ v, (v, 0) ∈ f.cand b) :
    CrashFile st i f (OsFile.ofDisk (fun b => valAt (f.cand b) 0) f.size) ∧
    ∀ n, 512 * n < (OsFile.ofDisk (fun b => valAt (f.cand b) 0) f.size).size → ∀ j < 512,
      (OsFile.ofDisk (fun b => valAt (f.cand b) 0) f.size).cache (512 * n + j) =
        valAt (f.cand (512 * n + j)) 0 := by
  refine ⟨crashFile_of _ _ _ _ _ hsz (fun b => valAt_mem _ (h0 b)) hmax,
    fun n hn j hj => ?_⟩
  simp only [OsFile.ofDisk] at hn ⊢
  rw [diskByte, if_pos]
  simp only [pageIn, decide_eq_true_eq]
  have h1 : (512 * n + j) / 4096 = (512 * n) / 4096 := by omega
  have h2 : 4096 * ((512 * n) / 4096) ≤ 512 * n := Nat.mul_div_le _ _
  rw [h1]; omega

/-- **`SectorWhole` never leaves a reachable state without a crash**: in every state satisfying the
invariant (`CacheOk`, true from boot, after every step and after a crash), each file has the crash
`sectorWhole_durable` gives. -/
theorem sectorWhole_reachable {st : OsState} (h : CacheOk st) {i : Ino} {f : OsFile}
    (hf : st.fs.files !! i = some f) :
    CrashFile st i f (OsFile.ofDisk (fun b => valAt (f.cand b) 0) f.size) ∧
    ∀ n, 512 * n < (OsFile.ofDisk (fun b => valAt (f.cand b) 0) f.size).size → ∀ j < 512,
      (OsFile.ofDisk (fun b => valAt (f.cand b) 0) f.size).cache (512 * n + j) =
        valAt (f.cand (512 * n + j)) 0 :=
  have hc := h.1 i f hf
  sectorWhole_durable st i f hc.2.1 (hc.2.2 _ hc.2.1) hc.1.2

/-! ## The directory tree -/

def cB : GoString := go!"c"
def dB : GoString := go!"d"
def xB : GoString := go!"x"
def yB : GoString := go!"y"

/-- `/r/a`, a file (inode 7); `/r/c/x`, directories 4 and 5. -/
def tree3 : Tree :=
  <[1 := <[aB := .file 7]> {[cB := .dir 4]}]> (<[4 := {[xB := .dir 5]}]> {[5 := ∅]})

/-- Two overlapping calls: the rename of the file `a` to `d` took effect first; the create of `y` in
`/r/c/x` had begun before it did. -/
def stOv : OsState :=
  { fs := { roots := [(rootP, 1)], treeDur := tree3,
            metaLog := [⟨.rename 1 aB 1 dB (.file 7) none, 0⟩, ⟨.create 5 yB 6, 0⟩],
            committed := fun _ => False, files := <[6 := newFile]> {[7 := newFile]}, nextIno := 8, stamp := 0 },
    proc := ProcState.empty, env := fun _ => go!"" }

/-- After a crash that kept the create but not the rename. -/
def stOv' : OsState :=
  { fs := { roots := [(rootP, 1)], treeDur := replay [.create 5 yB 6] tree3,
            metaLog := [], committed := fun _ => False,
            files := <[6 := OsFile.ofBytes []]> {[7 := OsFile.ofBytes []]}, nextIno := 8, stamp := 0 },
    proc := ProcState.empty, env := fun _ => go!"" }

theorem named_ov (i : Ino) : Named stOv'.fs.treeDur i ↔ i = 6 ∨ i = 7 := by
  constructor
  · rintro ⟨j, b, h⟩
    simp [stOv', tree3, replay, MetaOp.apply, Tree.upd, Tree.entry] at h
    by_cases h5 : 5 = j
    · simp [h5] at h
      by_cases hb : yB = b
      · simp [hb] at h; exact .inl h.symm
      · simp [hb] at h
    · simp [h5] at h
      by_cases h1 : 1 = j
      · simp [h1] at h
        by_cases hb : aB = b
        · simp [hb] at h; exact .inr h.symm
        · simp [hb] at h
      · simp [h1] at h
        by_cases h4 : 4 = j
        · simp [h4] at h
        · simp [h4] at h
  · rintro (rfl | rfl)
    · exact ⟨5, yB, by simp [stOv', tree3, replay, MetaOp.apply, Tree.upd, Tree.entry]⟩
    · exact ⟨1, aB, by simp [stOv', tree3, replay, MetaOp.apply, Tree.upd, Tree.entry]⟩

/-- **Overlapping calls in disjoint directories**: a crash may keep the create in `/r/c/x` without
the rename of `/r/a` that took effect before it (the create's call began before the rename took
effect, so the journal may have either first). -/
theorem crash_overlap : OsCrash stOv stOv' := by
  refine ⟨rfl, rfl, rfl, fun _ h => h, rfl, rfl,
    ⟨fun x => x = 1, fun x hx => by simp [hx, stOv], fun _ h => h.elim, ?_, ?_⟩,
    fun i => ⟨fun hi => ?_, fun hi => ?_⟩, rfl⟩
  · intro x y hx hf; subst hx
    obtain ⟨hy, ex, hex, h⟩ := hf
    have : y = 0 := by omega
    subst this
    simp [stOv] at hex; subst hex
    simp at h
  · simp [keptOps, stOv, List.range_succ]; rfl
  · have hf : ∃ f, stOv.fs.files !! i = some f ∧ f = newFile ∧
        stOv'.fs.files !! i = some (OsFile.ofBytes []) := by
      rcases (named_ov i).1 hi with rfl | rfl <;> exact ⟨newFile, by simp [stOv, stOv']⟩
    obtain ⟨f, hfi, rfl, hfi'⟩ := hf
    exact ⟨newFile, OsFile.ofBytes [], hfi,
      crashFile_of _ _ _ _ _ (by simp [newFile, OsFile.ofBytes, OsFile.ofDisk]) (fun b => ⟨0, by
        simp [newFile, OsFile.ofBytes, OsFile.ofDisk, diskByte_zero]⟩), hfi'⟩
  · have h6 : i ≠ 6 := fun h => hi ((named_ov i).2 (.inl h))
    have h7 : i ≠ 7 := fun h => hi ((named_ov i).2 (.inr h))
    simp [stOv', Ne.symm h6, Ne.symm h7]

/-! ## A directory's `fsync` makes a directory made in the same run durable -/

/-- `m` made in the root (inode 2); a directory fd 3 on the root. -/
def stMk : OsState :=
  { fs := { roots := [(rootP, 1)], treeDur := {[1 := ∅]}, metaLog := [⟨.mkdir 1 go!"m" 2, 0⟩],
            committed := fun _ => False, files := ∅, nextIno := 3, stamp := 0 },
    proc := { ProcState.empty with dfds := {[W64 3 := ⟨1, .idle⟩]} }, env := fun _ => go!"" }

/-- **After the root's `fsync` succeeds, every crash keeps `m`.** -/
theorem dirsync_new_dir [GooseExts] [GoGlobalContext] [go.BasicIntoValInj] (st' st'' : OsState) (e' : Expr)
    (hs : IsFsStep "DirSync" (#(W64 3)) stMk e' st') (he : e' = Val (#(0 : w64)))
    (hc : MachineCrash st' st'') : st''.fs.treeDur.entry 1 go!"m" = some (.dir 2) := by
  obtain ⟨fd, df, hv, hdf, hr⟩ := hs
  have hfd : fd = W64 3 := by
    have := go.intoVal_inj hv; exact this.symm
  subst hfd
  simp [stMk] at hdf; subst hdf
  rcases hr with ⟨rfl, -⟩ | ⟨e, he0, rfl, -⟩
  · obtain ⟨-, -, -, -, -, -, ⟨S, hlt, hS, -, htr⟩, -⟩ := hc
    have h0 : S 0 := hS 0 (.inr (by simp [stMk]))
    have hk : keptOps stMk.fs.metaLog S = [.mkdir 1 go!"m" 2] := by
      simp [keptOps, stMk, h0]
    simp only [OsState.commitAll] at htr
    rw [htr, hk]
    simp [replay, MetaOp.apply, Tree.upd, Tree.entry, stMk]
  · exact absurd (go.intoVal_inj (by simpa using he)) he0

/-! ## `rmdir` of a directory with an open fd -/

/-- `m`, an empty directory (inode 2) in the root, with a directory fd 3 on it, and a metadata call
(token 0) begun. -/
def stRm : OsState :=
  { fs := { roots := [(rootP, 1)], treeDur := <[1 := {[go!"m" := .dir 2]}]> {[2 := ∅]},
            metaLog := [], committed := fun _ => False, files := ∅, nextIno := 3, stamp := 0 },
    proc := { ProcState.empty with dfds := {[W64 3 := ⟨2, .idle⟩]}, calls := {[0 := (0, go!"/r/m")]} },
    env := fun _ => go!"" }

/-- **`rmdir` succeeds although an fd is open on the directory** (the fd keeps it, empty). -/
theorem rmdir_open_fd [GooseExts] [GoGlobalContext] :
    ∃ st' e', IsFsStep "Rmdir" (PairV (osTokV 0) (#(go!"/r/m"))) stRm e' st' := by
  have hp : (go!"/r/m" : GoString) = joinPath rootP [go!"m"] := rfl
  have hr : (go!"/r" : GoString) = joinPath rootP [] := rfl
  have hl : stRm.lookup (go!"/r/m") = some (.dir 2) := by
    rw [hp, lookup_one (r := rootP) (j := 1) rfl (by decide)]
    simp [walk, stRm, OsState.tree, replay, Tree.entry]
  have hl0 : stRm.lookup (go!"/r") = some (.dir 1) := by
    rw [hr, lookup_one (r := rootP) (j := 1) rfl (by decide)]; rfl
  have hpar : stRm.parent (go!"/r/m") = some (1, go!"m") := by
    unfold OsState.parent
    rw [show parentOf (go!"/r/m") = some (go!"/r") by decide]
    dsimp only
    rw [hl0]
    rfl
  refine ⟨_, _, go!"/r/m", 0, 0, rfl, ⟨(rootP, 1), by simp [stRm], [go!"m"], by simp, by decide, hp⟩,
    by simp [stRm], .inl ⟨⟨by decide, fun q hq hlen => by
      have := hq.length_le; have h4 : (go!"/r/m" : GoString).length = 4 := by decide
      omega⟩, 2, 1, go!"m", ⟨hl, fun b => ?_⟩, hpar, .inl ⟨rfl, rfl⟩⟩⟩
  simp [stRm, OsState.tree, replay, Tree.entry]

/-! ### Page cuts (`PWriteFinish`, the header's "Page cuts") -/

/-- A `pwrite`'s count is a page cut of its write: none, all, or ending on a 4096-byte page
boundary of the file. -/
theorem pwrite_page_cut [GooseExts] [GoGlobalContext] {v : val} {st st' : OsState} {e' : Expr}
    (h : IsFsStep "PWriteFinish" v st e' st') :
    ∃ (t : Nat) (c : OsChange) (off : Nat) (data : List w8) (k : Nat) (e : w64),
      v = osTokV t ∧ st.proc.inflight !! t = some c ∧ c.kind = .write off data ∧
      e' = osRes (#(W64 k)) e ∧ k ≤ data.length ∧
      (k = 0 ∨ k = data.length ∨ (off + k) % osPageSize = 0) ∧ (k = 0 ∨ off + k ≤ maxBytes) := by
  simp only [IsFsStep] at h
  obtain ⟨t, c, off, data, f, k, e, hv, ht, hk, -, hkl, -, hcut, hmax, -, he⟩ := h
  exact ⟨t, c, off, data, k, e, hv, ht, hk, he, hkl, hcut, hmax⟩

/-- So a write of at most one page at a page-aligned offset lands all of it or nothing, whatever
it returns (bbolt's one-page meta write, D22). -/
theorem pageCut_one_page {off len k : Nat} (hoff : off % osPageSize = 0) (hlen : len ≤ osPageSize)
    (hk : k ≤ len) (hcut : k = 0 ∨ k = len ∨ (off + k) % osPageSize = 0) : k = 0 ∨ k = len := by
  simp only [osPageSize] at *
  rcases hcut with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · rcases Nat.eq_zero_or_pos k with h0 | h0
    · exact Or.inl h0
    · right; omega

/-! ## A crash that leaves every named file as of its last sync

From `P1Sat.lean` (minibolt), shared with the bbolt crash premise's satisfiability
(`backend.boltCrashWhole_exists`): from a reachable state with a machine crash, the crash with the
same tree that leaves every named file as of its last sync is a machine crash. -/

/-- Each file as of its last sync (its bytes; its size the current one, a crash size). -/
noncomputable def durFile (f : OsFile) : OsFile :=
  OsFile.ofDisk (fun b => valAt (f.cand b) 0) f.size

open Classical in
/-- The files of `durCrash`. -/
noncomputable def durFiles (st st' : OsState) : GMap Ino OsFile :=
  GMap.fmap durFile (GMap.filter (fun i _ => decide (Named st'.fs.treeDur i)) st.fs.files)

/-- `st'` with every named file replaced by its pre-crash file as of its last sync. -/
noncomputable def durCrash (st st' : OsState) : OsState :=
  ⟨⟨st'.fs.roots, st'.fs.treeDur, st'.fs.metaLog, st'.fs.committed, durFiles st st',
    st'.fs.nextIno, st'.fs.stamp⟩, st'.proc, st'.env⟩

open Classical in
theorem durCrash_files (st st' : OsState) (i : Ino) :
    (durCrash st st').fs.files !! i =
      if Named st'.fs.treeDur i then (st.fs.files !! i).map durFile else none := by
  show ((st.fs.files.lookup i).filter _).map durFile = _
  by_cases h : Named st'.fs.treeDur i
  · rw [if_pos h]; cases st.fs.files.lookup i <;> simp [h] <;> rfl
  · rw [if_neg h]; cases st.fs.files.lookup i <;> simp [h]

theorem durCrash_machine {st st' : OsState} (hok : CacheOk st) (hc : MachineCrash st st') :
    MachineCrash st (durCrash st st') := by
  obtain ⟨hp, hr, hl, hcm, hn, hs, hS, hfiles, henv⟩ := hc
  refine ⟨hp, hr, hl, hcm, hn, hs, hS, fun i => ⟨fun hN => ?_, fun hN => ?_⟩, henv⟩
  · obtain ⟨f, f', hf, -, -⟩ := (hfiles i).1 hN
    have hcc := hok.1 i f hf
    refine ⟨f, durFile f, hf, (sectorWhole_durable st i f hcc.2.1 (hcc.2.2 _ hcc.2.1)
      hcc.1.2).1, ?_⟩
    simp only [durCrash] at hN
    rw [durCrash_files, if_pos hN, hf]; rfl
  · simp only [durCrash] at hN
    rw [durCrash_files, if_neg hN]

end Tests
end Fs
end Perennial

end
