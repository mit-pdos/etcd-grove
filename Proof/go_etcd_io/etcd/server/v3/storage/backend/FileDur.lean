/-
**Database files and free names that survive a crash** (D6-T6, P7, 2026-11-25; `notes/etcd-dist-d6.md`
§T6, rounds 3 and 4). Lean-first. A defs module: the vocabulary the snapshot directory's invariant
(`snapDirInvH`, `Proof/.../rafthttp/Net.lean`) keeps its files and free names in across a crash, and the
crash lemmas over the file extension's restart resources (`crashRest`).

* `CrashLeaves h j b P n` (pure): every crash keeping the claim's entries below `n` leaves the name `b`
  of the directory `j` satisfying `P` (`NamesH.valAfter`, what `RegionCrashed` concludes);
  `nameCrash h j b P` holds it with a lower bound `osCommitLb n` of the committed prefix. A durable
  name (`P = (· = cur)`) follows from a commit at or past every entry (`crashLeaves_of_coh`, with the
  claim's coherence `HistCoh`); a generation's fresh claim (nothing logged) is durable at `0`.
  `nameCrash_crash`: after a crash, the new tree's entry satisfies `P`.
* `fileHoldsMDur i D`: bbolt's `fileHoldsM i D` with every byte durable and the size settled, defined
  in bbolt's API (`Spec/go_etcd_io/bbolt/ApiCrash.lean`, with `fileHoldsMDur_holds`; moved there by W5,
  so that bbolt's crash-mode `DB.Close.spec` at `inv` can give it), the names exported here.
  `fileHoldsMDur_crash`: a file the new tree names comes back whole at the new generation.
* `fileAtCrash path D P` (`fileAtF` with the name's `nameCrash (P i)` and the file `fileHoldsMDur`):
  `fileAtDur` (the name durable, `P i v := v = some (.file i)`) and `fileAtPend` (linked, the directory
  not yet synced: `v = none ∨ v = some (.file i)`); `fileFreeDur path` (`fileFreeF` with
  `nameCrash (· = none)`). Each gives today's `fileAt`/`fileFree` (`fileAtCrash_fileAt`,
  `fileFreeDur_fileFree`).
* ((iii′), 2026-12-05) `fileAtCrashFS path D P`: `fileAtCrashF` with the settled file `fileHoldsMDurS` (no sync
  cut, the crash sizes known); `fileAtDurS` at `durNamed`, what the snapshot directory keeps a saved index's file
  as (`snapFileAt`) and the sealed take `storage.snapHeld` holds. `fileHoldsMDurS_crash`: a durable file the new
  tree names comes back settled. ((α), 2026-12-05) `nameAtFQH path q j b h i`: the claim on `path` at the
  fraction `q`, its directory `j`, name `b` and history `h` named (what `snap.Snapshotter.DBFilePath`'s axiom
  takes and gives back); `fileAtCrashFS_split`/`_join` take it out of a durable file and put it back.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBbolt
public import GooseLang.Ext.Fs.TreeSharedCrash
public import GooseLang.Ext.Fs.TreeSharedCoh
public import GooseLang.Ext.Fs.TreeCommit
public import Proof.os.CrashFile
public import Spec.go_etcd_io.bbolt.ApiCrash

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode Fs

-- bbolt's durable database file (`Spec/go_etcd_io/bbolt/ApiCrash.lean`), under the backend's names.
export bbolt (fileHoldsMDur fileHoldsMDur_holds fileHoldsMDurS fileHoldsMDurS_dur)

/-! ### What a crash leaves of a name (pure) -/

section pure
variable [GooseExts]

/-- **Every crash keeping the claim's entries below `n` leaves `b` satisfying `P`** (see the file
header). -/
def CrashLeaves (h : NamesH) (j : Ino) (b : GoString) (P : Option Node → Prop) (n : Nat) : Prop :=
  ∀ K : Nat → Prop, (∀ xe ∈ h.ents, xe.1 < n → K xe.1) → P (h.valAfter j K b)

/-- What a region concludes of a crash (one claim on `b`, the committed bound `n`) meets `CrashLeaves`. -/
theorem crashLeaves_entry {h : NamesH} {j : Ino} {b : GoString} {P : Option Node → Prop} {n : Nat}
    {m' : Tree} (hc : CrashLeaves h j b P n) (hr : RegionCrashed [(j, .only [b], h)] n m') :
    P (m'.entry j b) := by
  obtain ⟨K, -, hK, hv⟩ := hr
  have hmem : ((j, .only [b], h) : Claim) ∈ [(j, .only [b], h)] := List.mem_singleton_self _
  rw [hv _ hmem b (by simp [NameSet.Mem])]
  exact hc K (fun xe hxe hlt => hK _ hmem xe.1 xe.2.1 xe.2.2 hxe hlt)

private theorem valAfter_log_skip (h : NamesH) (j : Ino) (K : Nat → Prop) (b : GoString) (x : Nat)
    (e : LogEntry) (c : Ents) (hx : ¬ K x) : (h.log x e c).valAfter j K b = h.valAfter j K b := by
  classical
  unfold NamesH.valAfter NamesH.log
  simp only [List.filter_append, List.filter_cons, List.filter_nil]
  rw [if_neg (by simp [hx])]
  simp

private theorem valAfter_log_take (h : NamesH) (j : Ino) (K : Nat → Prop) (b : GoString) (x : Nat)
    (e : LogEntry) (c : Ents) (hK : K x) (hw : e.op.Writes j b) :
    (h.log x e c).valAfter j K b = c !! b := by
  classical
  unfold NamesH.valAfter NamesH.log
  simp only [List.filter_append, List.filter_cons, List.filter_nil]
  rw [if_pos (by simp [hK, hw])]
  simp

/-- (M′, #92 H7-restcrash 2026-12-09, ledger "the lend body") **A rename's two names after a crash, against one kept
set**: the source `bs` of `js` (crash promise `durNamed is` at `n`) and the target `bd` of `jd` (`durNamed i0` at `n`),
both claims logged at the rename's one entry `x` (`os.Rename`'s `renFileOut`: the source deleted, the target the
moved inode `is`). A crash keeping both claims' entries below `n` (`RegionCrashed` over the two claims, one kept set)
either drops `x` (the source still `is`, the target still `i0`) or keeps it (the source gone, the target `is`): the
rename is kept or lost whole. From `RegionCrashed`'s definition only. -/
theorem crashLeaves_ren_pair {hs hd : NamesH} {js jd : Ino} {bs bd : GoString} {is i0 : Ino} {n x : Nat}
    {e : LogEntry} {cs cd : Ents} {m' : Tree}
    (hs1 : CrashLeaves hs js bs (durNamed is) n) (hd1 : CrashLeaves hd jd bd (durNamed i0) n)
    (hws : e.op.Writes js bs) (hwd : e.op.Writes jd bd)
    (hcs : cs !! bs = none) (hcd : cd !! bd = some (.file is))
    (hr : RegionCrashed [(js, .only [bs], hs.log x e cs), (jd, .only [bd], hd.log x e cd)] n m') :
    (m'.entry js bs = some (.file is) ∧ m'.entry jd bd = some (.file i0)) ∨
      (m'.entry js bs = none ∧ m'.entry jd bd = some (.file is)) := by
  obtain ⟨K, -, hK, hv⟩ := hr
  have m1 : ((js, .only [bs], hs.log x e cs) : Claim) ∈
      [(js, .only [bs], hs.log x e cs), (jd, .only [bd], hd.log x e cd)] := by simp
  have m2 : ((jd, .only [bd], hd.log x e cd) : Claim) ∈
      [(js, .only [bs], hs.log x e cs), (jd, .only [bd], hd.log x e cd)] := by simp
  have v1 := hv _ m1 bs (by simp [NameSet.Mem])
  have v2 := hv _ m2 bd (by simp [NameSet.Mem])
  simp only at v1 v2
  rw [v1, v2]
  by_cases hx : K x
  · right
    rw [valAfter_log_take _ _ _ _ _ _ _ hx hws, valAfter_log_take _ _ _ _ _ _ _ hx hwd]
    exact ⟨hcs, hcd⟩
  · left
    rw [valAfter_log_skip _ _ _ _ _ _ _ hx, valAfter_log_skip _ _ _ _ _ _ _ hx]
    refine ⟨hs1 K (fun xe hxe hlt => hK _ m1 xe.1 xe.2.1 xe.2.2 ?_ hlt),
      hd1 K (fun xe hxe hlt => hK _ m2 xe.1 xe.2.1 xe.2.2 ?_ hlt)⟩
    · simp [NamesH.log, hxe]
    · simp [NamesH.log, hxe]

/-- A coherent claim committed past all its entries is durable: every crash leaves it as it is now. -/
theorem crashLeaves_of_coh {h : NamesH} {j : Ino} {N : NameSet} {b : GoString} {n : Nat}
    (hc : HistCoh h j N) (hb : N.Mem b) (hn : ∀ xe ∈ h.ents, xe.1 < n) :
    CrashLeaves h j b (· = h.cur !! b) n :=
  fun K hK => hc.2 K (fun xe hxe => hK xe hxe (hn xe hxe)) b hb

/-- A generation's fresh claim on `b` (nothing logged) is durable at `0`. -/
theorem crashLeaves_fresh (V : Hist) (hV : V.2 = []) (j : Ino) (b : GoString) :
    CrashLeaves (namesOf V j (.only [b])) j b (· = V.now.entry j b) 0 :=
  fun K _ => namesOf_nil_valAfter V hV j b K

theorem crashLeaves_mono {h : NamesH} {j : Ino} {b : GoString} {P P' : Option Node → Prop} {n : Nat}
    (hc : CrashLeaves h j b P n) (hP : ∀ v, P v → P' v) : CrashLeaves h j b P' n :=
  fun K hK => hP _ (hc K hK)

end pure

/-! ### Durable names and files -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **What every crash leaves of the name `b`**, held against a committed bound (see the file header;
persistent). -/
def nameCrash (h : NamesH) (j : Ino) (b : GoString) (P : Option Node → Prop) : IProp GF :=
  iprop(∃ n : Nat, osCommitLb n ∗ ⌜CrashLeaves h j b P n⌝)

instance nameCrash_persistent (h : NamesH) (j : Ino) (b : GoString) (P : Option Node → Prop) :
    Persistent (nameCrash (GF := GF) h j b P) := by
  unfold nameCrash osCommitLb; infer_instance

/-- **A durable file, or one about to be, at `path`** (see the file header), at the instances: the claim
on the name `b` of the directory `d` (with `d`'s path and a share of its call permission), naming the
inode `i`, what every crash leaves of it (`P i`), and the file `fileHoldsMDur`. -/
def fileAtCrashF (path : GoString) (D : Data) (P : Ino → Option Node → Prop) : IProp GF :=
  iprop(∃ (R : Roots) (d b : GoString) (dq : DFrac) (j : Ino) (qc : Qp) (h : NamesH) (i : Ino),
    ⌜path = child d b ∧ NameOk b ∧ h.cur !! b = some (.file i) ∧ PathFits path⌝ ∗ osInv ∗
    osSharedInv R ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
    osNames j (.only [b]) (DFrac.own 1) h ∗ nameCrash h j b (P i) ∗ fileHoldsMDur i D)

/-- **`fileAtCrashF` with the file settled** ((iii′), 2026-12-05; see the file header): the file
`fileHoldsMDurS` (no sync cut, the crash sizes known) in place of `fileHoldsMDur`. -/
def fileAtCrashFS (path : GoString) (D : Data) (P : Ino → Option Node → Prop) : IProp GF :=
  iprop(∃ (R : Roots) (d b : GoString) (dq : DFrac) (j : Ino) (qc : Qp) (h : NamesH) (i : Ino),
    ⌜path = child d b ∧ NameOk b ∧ h.cur !! b = some (.file i) ∧ PathFits path⌝ ∗ osInv ∗
    osSharedInv R ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
    osNames j (.only [b]) (DFrac.own 1) h ∗ nameCrash h j b (P i) ∗ fileHoldsMDurS i D)

/-- **The claim on the name `path` at the fraction `q`, naming the inode `i`, its directory `j`, name `b` and
history `h` named** ((α), 2026-12-05; etcd-grove-03 #50 7439081520, coordinator-E 7439080696): `nameAtF`'s claim
(the path of `j`, a share of the call permission, the claim on `b`) at `q`, with the claim's identity as
parameters, so that what is kept beside it (a crash promise `nameCrash h j b _`, the file of `i`) can be put back
with it. What `snap.Snapshotter.DBFilePath`'s axiom takes and gives back. -/
def nameAtFQH (path : GoString) (q : Qp) (j : Ino) (b : GoString) (h : NamesH) (i : Ino) : IProp GF :=
  iprop(∃ (R : Roots) (d : GoString) (dq : DFrac) (qc : Qp),
    ⌜path = child d b ∧ NameOk b ∧ h.cur !! b = some (.file i) ∧ PathFits path⌝ ∗ osInv ∗ osSharedInv R ∗
    osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ osNames j (.only [b]) (DFrac.own q) h)

/-- **The name `path` is free, after every crash too**, at the instances. -/
def fileFreeDurF (path : GoString) : IProp GF :=
  iprop(∃ (R : Roots) (d b : GoString) (dq : DFrac) (j : Ino) (qc : Qp) (h : NamesH),
    ⌜path = child d b ∧ NameOk b ∧ h.cur !! b = none ∧ PathFits path⌝ ∗ osInv ∗ osSharedInv R ∗
    osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ osNames j (.only [b]) (DFrac.own 1) h ∗
    nameCrash h j b (· = none))

/-- (hNS H3, 2026-12-07) **`fileFreeDurF` at the fraction `q` of the name's claim** (as `fileFreeFQ` is `fileFreeF`'s):
a first start's crash-mode `bootstrap` gives code half of the snapshot directory's claims (`snapFreeAllQ`), the keep
slot keeping the other half. `fileFreeDurF` is it at `q = 1` (`fileFreeDurF_Q`, `rfl`). -/
def fileFreeDurFQ (path : GoString) (q : Qp) : IProp GF :=
  iprop(∃ (R : Roots) (d b : GoString) (dq : DFrac) (j : Ino) (qc : Qp) (h : NamesH),
    ⌜path = child d b ∧ NameOk b ∧ h.cur !! b = none ∧ PathFits path⌝ ∗ osInv ∗ osSharedInv R ∗
    osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ osNames j (.only [b]) (DFrac.own q) h ∗
    nameCrash h j b (· = none))

theorem fileFreeDurF_Q (path : GoString) : fileFreeDurF (GF := GF) path = fileFreeDurFQ path 1 := rfl

theorem fileAtCrashF_fileAtF (path : GoString) (D : Data) (P : Ino → Option Node → Prop) :
    fileAtCrashF (GF := GF) path D P ⊢ fileAtF path D := by
  unfold fileAtCrashF fileAtF nameAtF
  iintro ⟨%R, %d, %b, %dq, %j, %qc, %h, %i, %hp, #Hinv, #Hsh, Hp, Hc, Hn, -, Hf⟩
  iexists i
  isplitr [Hf]
  · iexists R, d, b, dq, j, qc, h
    iframe Hp Hc Hn Hinv Hsh
    ipureintro; exact hp
  iapply fileHoldsMDur_holds $$ Hf

omit sem in
theorem fileAtCrashFS_F (path : GoString) (D : Data) (P : Ino → Option Node → Prop) :
    fileAtCrashFS (GF := GF) path D P ⊢ fileAtCrashF path D P := by
  unfold fileAtCrashFS fileAtCrashF fileHoldsMDurS fileHoldsMDur
  iintro ⟨%R, %d, %b, %dq, %j, %qc, %h, %i, %hp, #Hinv, #Hsh, Hp, Hc, Hn, #Hnc, ⟨%m, %bs, Hm, Hb, %hf, Hr⟩⟩
  obtain ⟨h1, h2, h3, h4, -, -, h7, h8⟩ := hf
  iexists R, d, b, dq, j, qc, h, i
  iframe Hp Hc Hn Hinv Hsh Hnc
  isplitr
  · ipureintro; exact hp
  iexists m, bs
  iframe Hm Hb Hr
  ipureintro; exact ⟨h1, h2, h3, h4, h7, h8⟩

omit sem in
/-- ((α)) A settled durable file's name claim taken out, with what stays beside it. -/
theorem fileAtCrashFS_split (path : GoString) (D : Data) (P : Ino → Option Node → Prop) :
    fileAtCrashFS (GF := GF) path D P ⊢
      ∃ (j : Ino) (b : GoString) (h : NamesH) (i : Ino),
        nameAtFQH path 1 j b h i ∗ nameCrash h j b (P i) ∗ fileHoldsMDurS i D := by
  unfold fileAtCrashFS nameAtFQH
  iintro ⟨%R, %d, %b, %dq, %j, %qc, %h, %i, %hp, #Hinv, #Hsh, Hp, Hc, Hn, #Hnc, Hf⟩
  iexists j, b, h, i
  iframe Hf Hnc
  iexists R, d, dq, qc
  iframe Hp Hc Hn Hinv Hsh
  ipureintro; exact hp

omit sem in
/-- ((α)) The name claim put back. -/
theorem fileAtCrashFS_join (path : GoString) (D : Data) (P : Ino → Option Node → Prop) (j : Ino)
    (b : GoString) (h : NamesH) (i : Ino) :
    nameAtFQH (GF := GF) path 1 j b h i ∗ nameCrash h j b (P i) ∗ fileHoldsMDurS i D ⊢
      fileAtCrashFS path D P := by
  unfold fileAtCrashFS nameAtFQH
  iintro ⟨⟨%R, %d, %dq, %qc, %hp, #Hinv, #Hsh, Hp, Hc, Hn⟩, #Hnc, Hf⟩
  iexists R, d, b, dq, j, qc, h, i
  iframe Hp Hc Hn Hinv Hsh Hnc Hf
  ipureintro; exact hp

omit sem in
/-- ((α)) The whole name claim with the file is the plain `fileAtF`. -/
theorem nameAtFQH_fileAtF (path : GoString) (D : Data) (j : Ino) (b : GoString) (h : NamesH) (i : Ino) :
    nameAtFQH (GF := GF) path 1 j b h i ∗ bbolt.fileHoldsM i D ⊢ fileAtF path D := by
  unfold nameAtFQH fileAtF nameAtF
  iintro ⟨⟨%R, %d, %dq, %qc, %hp, #Hinv, #Hsh, Hp, Hc, Hn⟩, Hf⟩
  iexists i
  iframe Hf
  iexists R, d, b, dq, j, qc, h
  iframe Hp Hc Hn Hinv Hsh
  ipureintro; exact hp

theorem fileFreeDurF_fileFreeF (path : GoString) :
    fileFreeDurF (GF := GF) path ⊢ fileFreeF path := by
  unfold fileFreeDurF fileFreeF
  iintro ⟨%R, %d, %b, %dq, %j, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hc, Hn, -⟩
  iexists R, d, b, dq, j, qc, h
  iframe Hp Hc Hn Hinv Hsh
  ipureintro; exact hp

end defs

section wrapped
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- What a crash leaves of a durable file's name: the file. -/
def durNamed (i : Ino) (v : Option Node) : Prop := v = some (.file i)

/-- What a crash leaves of a linked file's name before its directory's sync: nothing or the file. -/
def pendNamed (i : Ino) (v : Option Node) : Prop := v = none ∨ v = some (.file i)

/-- **The file at `path` holds `D`, durably** (exclusive; see the file header). -/
def fileAtDur (path : GoString) (D : Data) : IProp GF := onFs (fileAtCrashF path D durNamed)

/-- **The file at `path` holds `D`, its bytes durable and settled, its name not yet** (exclusive). ((iii′)'s pending
arm, coordinator-E #50 7439731848, 2026-12-05) The file `fileHoldsMDurS` (no sync cut, the crash sizes known), as
`fileAtDurS`'s: so the snapshot directory's step from a pending file to a saved one (`SaveDBFrom`'s kept-file path)
keeps facts it already has instead of asserting new ones. -/
def fileAtPend (path : GoString) (D : Data) : IProp GF := onFs (fileAtCrashFS path D pendNamed)

/-- **The file at `path` holds `D`, durably and settled** (exclusive; (iii′), 2026-12-05): `fileAtDur` with
the file `fileHoldsMDurS`. -/
def fileAtDurS (path : GoString) (D : Data) : IProp GF := onFs (fileAtCrashFS path D durNamed)

/-- **The name `path` is free, after every crash too** (exclusive). -/
def fileFreeDur (path : GoString) : IProp GF := onFs (fileFreeDurF path)

/-- (hNS H3) **`fileFreeDur` at the fraction `q` of the name's claim** (`fileFreeDurFQ`); `fileFreeDur` is `q = 1`
(`fileFreeDur_Q`, `rfl`). -/
def fileFreeDurQ (path : GoString) (q : Qp) : IProp GF := onFs (fileFreeDurFQ path q)

theorem fileFreeDur_Q (path : GoString) : fileFreeDur (GF := GF) path = fileFreeDurQ path 1 := rfl

theorem fileAtDur_fileAt (path : GoString) (D : Data) :
    fileAtDur (GF := GF) path D ⊢ fileAt path D := by
  unfold fileAtDur fileAt
  cases hc : theFs GF with
  | none => rw [onFs_none hc, onFs_none hc]
  | some c => rw [onFs_some hc, onFs_some hc]; exact @fileAtCrashF_fileAtF _ _ _ _ c.S c.ok c.has _ _ _ _ _ _ _

theorem fileAtDurS_fileAtDur (path : GoString) (D : Data) :
    fileAtDurS (GF := GF) path D ⊢ fileAtDur path D := by
  unfold fileAtDurS fileAtDur
  cases hc : theFs GF with
  | none => rw [onFs_none hc, onFs_none hc]
  | some c =>
    obtain ⟨S, ok, has, ne⟩ := c
    letI := S; letI := ok; letI := has
    simp only [onFs_some hc]
    exact fileAtCrashFS_F path D durNamed

theorem fileAtDurS_fileAt (path : GoString) (D : Data) :
    fileAtDurS (GF := GF) path D ⊢ fileAt path D :=
  (fileAtDurS_fileAtDur path D).trans (fileAtDur_fileAt path D)

/-- ((α), 2026-12-05) **A settled durable file's name claim lent** (`snap.Snapshotter.DBFilePath`'s axiom takes
and gives back `nameAtFQH`): the claim out, and with it back, the durable settled file again or the plain `fileAt`
(the rest, its crash promise and file, kept here). -/
theorem fileAtDurS_name (path : GoString) (D : Data) :
    fileAtDurS (GF := GF) path D ⊢ ∃ (j : Ino) (b : GoString) (h : NamesH) (i : Ino),
      onFs (nameAtFQH path 1 j b h i) ∗
        (onFs (nameAtFQH path 1 j b h i) -∗ (fileAtDurS path D ∧ fileAt path D)) := by
  unfold fileAtDurS fileAt
  cases hc : theFs GF with
  | none =>
    simp only [onFs_none hc]
    iintro H; iexfalso; iexact H
  | some c =>
    obtain ⟨S, ok, has, ne⟩ := c
    letI := S; letI := ok; letI := has
    simp only [onFs_some hc]
    iintro H
    icases fileAtCrashFS_split path D durNamed $$ H with ⟨%j, %b, %h, %i, Hn, #Hnc, Hf⟩
    iexists j, b, h, i
    iframe Hn
    iintro Hn
    isplit
    · iapply fileAtCrashFS_join path D durNamed j b h i
      iframe Hn Hnc Hf
    · iapply nameAtFQH_fileAtF path D j b h i
      iframe Hn
      iapply fileHoldsMDur_holds
      iapply fileHoldsMDurS_dur $$ Hf

theorem fileAtPend_fileAt (path : GoString) (D : Data) :
    fileAtPend (GF := GF) path D ⊢ fileAt path D := by
  unfold fileAtPend fileAt
  cases hc : theFs GF with
  | none => rw [onFs_none hc, onFs_none hc]
  | some c =>
    obtain ⟨S, ok, has, ne⟩ := c
    letI := S; letI := ok; letI := has
    simp only [onFs_some hc]
    exact (fileAtCrashFS_F path D pendNamed).trans (fileAtCrashF_fileAtF path D pendNamed)

theorem fileFreeDur_fileFree (path : GoString) :
    fileFreeDur (GF := GF) path ⊢ fileFree path := by
  unfold fileFreeDur fileFree
  cases hc : theFs GF with
  | none => rw [onFs_none hc, onFs_none hc]
  | some c => rw [onFs_some hc, onFs_some hc]; exact @fileFreeDurF_fileFreeF _ _ _ _ c.S c.ok c.has _ _ _ _ _

end wrapped

/-! ### After a crash -/

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF]

/-- **What a crash left at a name** whose claim the old generation `L` held, with `nameCrash`: an entry
satisfying `P`. The claim comes back, so that an invariant holding it can be closed again. -/
theorem nameCrash_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino)
    (tt : Bool) (V' : Hist) (R : Roots) (j : Ino) (b : GoString) (dq : DFrac) (h : NamesH)
    (P : Option Node → Prop) (E : CoPset) (hE : ↑osShN ⊆ E) :
    ⊢ osSharedInv (L := L) R -∗ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      osNames (L := L) j (.only [b]) dq h -∗ nameCrash (hG := ⟨G, L⟩) h j b P ={E}=∗
      ⌜P (V'.now.entry j b)⌝ ∗ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' ∗
      osNames (L := L) j (.only [b]) dq h := by
  unfold nameCrash
  iintro #Hsi Hr Hn ⟨%n, #Hlb, %hc⟩
  imod crashRest_region' Q L L' D tt V' R [((j, .only [b], h), dq)] n E hE $$ Hsi Hr [Hn] Hlb
    with ⟨%hrc, Hr, Hcl⟩
  · unfold osClaims; iapply BigSepL.bigSepL_singleton.2; iexact Hn
  unfold osClaims
  icases BigSepL.bigSepL_singleton.1 $$ Hcl with Hn
  imodintro
  iframe Hr Hn
  ipureintro
  exact crashLeaves_entry hc hrc

/-- **A durable file the new tree names, at the new generation** (`osCrash_take_runs_keep`): whole, its
bytes as they were (durable, the size fixed), now as the new generation starts with it. -/
theorem fileHoldsMDur_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino)
    (tt : Bool) (V' : Hist) (i : Ino) (hi : i ∉ D) (hn : Named V'.now i) (Dt : Data) :
    ⊢ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      fileHoldsMDur (hG := ⟨G, L⟩) i Dt -∗
      fileHoldsMDur (hG := ⟨G, L'⟩) i Dt ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (i :: D) tt V' := by
  unfold fileHoldsMDur
  iintro Hr ⟨%m, %bs, Hm, Hb, %hm, Hrc⟩
  obtain ⟨hmaps, hsize, hlo, hhi, himg, hlen⟩ := hm
  icases osCrash_take_runs_keep Q L L' D tt V' i hi (DFrac.own 1) m [(0, DFrac.own 1, bs.map durB)]
    $$ Hr Hm [Hb] with ⟨%fo, %hfo, Hf, Hr, -, -⟩
  · iapply BigSepL.bigSepL_singleton.2; iexact Hb
  obtain ⟨hfc, hnm, -⟩ := hfo
  obtain ⟨f, rfl⟩ := Option.isSome_iff_exists.1 (hnm hn)
  have hct : f.contents = bs := fileCrashed_dur hlo hhi hfc
  subst hct
  unfold osFileStartO osFileStart
  icases Hf with ⟨Hm', Hb'⟩
  iframe Hr
  iexists initMeta f, f.contents
  iframe Hm' Hb'
  isplitr
  · ipureintro
    have hfs : f.size = f.contents.length := by simp [OsFile.contents]
    exact ⟨rfl, hfs, hfs, hfs, himg, hlen⟩
  iapply bbolt.boltImageRcpt_gen G L L' f.contents $$ Hrc

/-- **A durable file the new tree names, at the new generation, settled** ((iii′), 2026-12-05): `fileHoldsMDur_crash`
with the new generation's `OsMeta`'s bookkeeping (`initMeta`: no sync cut, the crash sizes the size), a stronger
post of the same proof. -/
theorem fileHoldsMDurS_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino)
    (tt : Bool) (V' : Hist) (i : Ino) (hi : i ∉ D) (hn : Named V'.now i) (Dt : Data) :
    ⊢ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      fileHoldsMDur (hG := ⟨G, L⟩) i Dt -∗
      fileHoldsMDurS (hG := ⟨G, L'⟩) i Dt ∗
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (i :: D) tt V' := by
  unfold fileHoldsMDur fileHoldsMDurS
  iintro Hr ⟨%m, %bs, Hm, Hb, %hm, Hrc⟩
  obtain ⟨hmaps, hsize, hlo, hhi, himg, hlen⟩ := hm
  icases osCrash_take_runs_keep Q L L' D tt V' i hi (DFrac.own 1) m [(0, DFrac.own 1, bs.map durB)]
    $$ Hr Hm [Hb] with ⟨%fo, %hfo, Hf, Hr, -, -⟩
  · iapply BigSepL.bigSepL_singleton.2; iexact Hb
  obtain ⟨hfc, hnm, -⟩ := hfo
  obtain ⟨f, rfl⟩ := Option.isSome_iff_exists.1 (hnm hn)
  have hct : f.contents = bs := fileCrashed_dur hlo hhi hfc
  subst hct
  unfold osFileStartO osFileStart
  icases Hf with ⟨Hm', Hb'⟩
  iframe Hr
  iexists initMeta f, f.contents
  iframe Hm' Hb'
  isplitr
  · ipureintro
    have hfs : f.size = f.contents.length := by simp [OsFile.contents]
    exact ⟨rfl, hfs, hfs, hfs, rfl, ⟨[f.size], rfl, fun x hx => by
      rw [List.mem_singleton] at hx; rw [hx]; exact hfs⟩, himg, hlen⟩
  iapply bbolt.boltImageRcpt_gen G L L' f.contents $$ Hrc

end crash

end backend
end EtcdGrove
end Perennial
