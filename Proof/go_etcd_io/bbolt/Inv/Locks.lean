/-
The resources of bbolt's locks (U0a of `notes/bbolt-proof-plan.md`; design §3.4, §3.5):
`metalock`'s (`metaR`), `mmaplock`'s guarded fractional resource (`Pm`), `statlock`'s (`Ps`), and
`rwlock`'s (`rwR`): the writer's database side while idle (`wdbOwn`, its pure state `WDb` with
`wdbOK`), or closed (`closedR`). `wdbOpen` is `Open`'s writer side before `loadFreelist`.

(U0a deviations: `rwR` and `wdbOwn` take the stats pointer `sp` and the receipt base `t0`, for
the spare pair and the receipts, which the design leaves implicit; the file is owned through its
fields (`fileOwn`, equal to `os.ownFile`), since `os.ownFile` takes `os.Assumptions`, which the
sealed predicates cannot.)
-/
module

public import Proof.go_etcd_io.bbolt.Inv.Freelist
public import Proof.go_etcd_io.bbolt.Model.StoreFl
public import Perennial.Proof.sync.RWMutexGuard
public import Perennial.GooseLang.Receipts
public import Proof.os.Base
public import Perennial.Ghost.DGhostVar
public import GooseLang.Ext.Fs.FsNoErr
public import Proof.go_etcd_io.bbolt.Inv.BFile

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI go_etcd_io.bbolt

section size
variable [GooseExts] [ExtSemantics fsExt]

/-- **The file's size bounds** (session S3g; `wdbOK`'s clause): at most `maxMapSize`, the mapping
inside the model's address space (`maxAddr = 2 ^ 47`), and, unless the file model failed in a way
the premises exclude, whole pages. -/
def wdbSz (m : OsMeta) (ms : MapSt) : Prop :=
  m.size ≤ 0xFFFFFFFFFFFF ∧ mapLen ms ≤ 0x800000000000 ∧ (FsNoErr → m.size % 4096 = 0)

theorem wdbSz.lt {m : OsMeta} {ms : MapSt} (h : wdbSz m ms) : m.size < 2 ^ 62 := by
  have := h.1; omega

theorem wdbSz.written {m m' : OsMeta} {ms : MapSt} (h : wdbSz m ms)
    (h2 : m'.size ≤ max m.size (mapLen ms)) (hal : FsNoErr → m'.size = m.size ∨ m'.size % 4096 = 0) :
    wdbSz m' ms := by
  obtain ⟨h1, hl, h3⟩ := h
  refine ⟨by omega, hl, fun hf => ?_⟩
  rcases hal hf with e | e
  · rw [e]; exact h3 hf
  · exact e

theorem wdbSz.congr {m m' : OsMeta} {ms ms' : MapSt} (h : wdbSz m ms) (hs : m'.size = m.size)
    (hl : mapLen ms' = mapLen ms) : wdbSz m' ms' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by omega, by omega, fun hf => by rw [hs]; exact h3 hf⟩

end size

section locks
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ## Fields and cells -/

omit go_gctx hos sem in
/-- A pure fact, at any fraction (`mapFields`' length bound). -/
instance pure_dfractional (P : Prop) :
    DFractional (fun (_ : DFrac) => (iprop(⌜P⌝) : IProp GF)) where
  dfractional _ _ := ⟨persistent_sep_dup.1.trans (sep_mono .rfl .rfl), sep_elim_left⟩
  dfractional_persistent := inferInstance
  dfractional_persist _ := bupd_intro

/-- The mapping fields of `db` in the state `ms` (`invalidate` clears them). A mapping is at most
`maxMapSize` (`0xFFFFFFFFFFFF`) long: `DB.mmap` maps `db.mmapSize(…)`'s result, which caps it there
(or fails); `db.page`'s index into `*[maxMapSize]byte` needs it (U6 fix, for `Tx.page_r`). Its base
is a mapped address, `0 < base.addr` (`DB.mmap` gets it from `unix.Mmap`'s cells; `DB.page`'s
`arrayIndexRef` needs it, batch 9). Its length is whole pages, or `maxMapSize` (batch 15:
`mmapSize` doubles up to 1 GiB, then rounds up to a GiB, then caps at `maxMapSize`), so that the
cells of `[0, len)` are the slots' and the partial last slot's (`wCells`). -/
def mapFields (db : Loc) (dq : DFrac) : MapSt → IProp GF
  | some (base, len) => iprop(
      db.[DB, go!"dataref"] ↦{dq} (⟨base, W64 (len : Int), W64 (len : Int)⟩ : GoSlice) ∗
      db.[DB, go!"data"] ↦{dq} base ∗
      db.[DB, go!"meta0"] ↦{dq} (base +ₗ (16 : Int)) ∗
      db.[DB, go!"meta1"] ↦{dq} (base +ₗ (4112 : Int)) ∗
      ⌜len ≤ 0xFFFFFFFFFFFF ∧ 0 < base.addr ∧ (len % 4096 = 0 ∨ len = 0xFFFFFFFFFFFF)⌝)
  | none => iprop(db.[DB, go!"dataref"] ↦{dq} slice.nil ∗ db.[DB, go!"data"] ↦{dq} null ∗
      db.[DB, go!"meta0"] ↦{dq} null ∗ db.[DB, go!"meta1"] ↦{dq} null)

/-- The client halves' share `q` of the two meta slots' cells, holding `C`'s metas (nothing
while unmapped). -/
def metaCellsQ (q : Qp) (ms : MapSt) (C : CommitSt) : IProp GF :=
  match ms with
  | some (base, _) => iprop(bytesPointsto base (DFrac.own q) C.m0 ∗
      bytesPointsto (base +ₗ (4096 : Int)) (DFrac.own q) C.m1)
  | none => iprop(emp)

-- `BFile` (the database's file): `Inv/BFile.lean` (W1: with its crash names).

/-- A share of the meta slots' page-cache bytes, holding `C`'s metas (their crash candidates
any). -/
def metaOsBytes (p : BFile) (dq : DFrac) (C : CommitSt) : IProp GF :=
  iprop(∃ xs : List ByteG, bBytes p 0 dq xs ∗ ⌜xs.map Prod.fst = C.m0 ++ C.m1⌝)

/-- The `*os.File` `f` is open on `fd`, named `name` (`os.ownFile`'s body, `fileOwn_eq`). -/
def fileOwn (f : Loc) (fd : w64) (name : GoString) (dq : DFrac) : IProp GF :=
  iprop(∃ inner : Loc, f ↦□ (os.File.mk inner) ∗
    structFieldRef internal.poll.FD go!"Sysfd" (structFieldRef os.file go!"pfd" inner) ↦{dq} fd ∗
    structFieldRef os.file go!"name" inner ↦□ name ∗
    structFieldRef os.file go!"nonblock" inner ↦□ false ∗
    structFieldRef os.file go!"appendMode" inner ↦□ false ∗
    syscall.errnoOk (GF := GF))

theorem fileOwn_eq [os.Assumptions] (f : Loc) (fd : w64) (name : GoString) (dq : DFrac) :
    fileOwn (GF := GF) f fd name dq = os.ownFile f fd name dq := rfl

/-- The database file's open description once `Open`'s `flock` has taken the exclusive lock (the
file-lock semantics of 2026-11-15): readable, writable, no OFD lock, `flock`'s exclusive lock. -/
abbrev dbFd (i : Ino) : OsFd := ⟨i, true, true, none, some true⟩

/-- **The sync options crash mode rests on** (W1): in a crash invariant (`p.cs = some _`), `NoSync`
and `NoGrowSync` are off (`Open` chooses crash mode only then), so every commit and `grow` syncs. -/
def bSyncs (db : Loc) (p : BFile) : IProp GF :=
  match p.cs with
  | none => iprop(True)
  | some _ => iprop(db.[DB, go!"NoSync"] ↦□ false ∗ db.[DB, go!"NoGrowSync"] ↦□ false)

omit go_gctx hos sem in
instance bSyncs_persistent (db : Loc) (p : BFile) : Persistent (bSyncs (GF := GF) db p) := by
  unfold bSyncs; cases p.cs <;> dsimp only <;> infer_instance

theorem bSyncs_none {p : BFile} (h : p.cs = none) (db : Loc) : ⊢ bSyncs (GF := GF) db p := by
  unfold bSyncs; rw [h]; exact true_intro

theorem bSyncs_some (db : Loc) {p : BFile} {c : CsN} (h : p.cs = some c) :
    bSyncs (GF := GF) db p ⊢
      db.[DB, go!"NoSync"] ↦□ false ∗ db.[DB, go!"NoGrowSync"] ↦□ false := by
  unfold bSyncs; rw [h]

/-- **In crash mode `NoGrowSync` is off**: what holds given `NoGrowSync ↦□ false` holds. -/
theorem bSyncs_ng (db : Loc) (p : BFile) (P : Prop) :
    bSyncs (GF := GF) db p ⊢ (db.[DB, go!"NoGrowSync"] ↦□ false -∗ ⌜P⌝) -∗ ⌜p.cs ≠ none → P⌝ := by
  iintro #Hs H
  cases hc : p.cs with
  | none => ipureintro; exact fun h => absurd rfl h
  | some c =>
    icases bSyncs_some db hc $$ Hs with ⟨-, #Hng⟩
    ihave %hP := H $$ Hng
    ipureintro; exact fun _ => hP

/-- **In crash mode `NoSync` is off.** -/
theorem bSyncs_ns (db : Loc) (p : BFile) (b : Bool) :
    bSyncs (GF := GF) db p ⊢ db.[DB, go!"NoSync"] ↦□ b -∗ ⌜p.cs ≠ none → b = false⌝ := by
  iintro #Hs #Hb
  cases hc : p.cs with
  | none => ipureintro; exact fun h => absurd rfl h
  | some c =>
    icases bSyncs_some db hc $$ Hs with ⟨#Hns, -⟩
    ihave %Heq := typedPointsto_agree_wand _ _ _ _ _ $$ Hns Hb
    ipureintro; exact fun _ => Heq.symm

/-- Half of the `path` field (2026-12-18, #92 landing 2a: the closer token, `boltCloser`, holds the
other half, so that `DB.Path` reads it with no lock; `close` joins them), with the token of the
exclusive `flock` lock the database's descriptor `fd` holds (`Open`'s `flock`), which `close` gives
back to `funlock` and `File.Close` (`lockToks`). The token rides with the field, which only `Open`,
`close` and the remaps touch; so do the sync options of crash mode (`bSyncs`, W1), for the writer
side's commits and `grow`. -/
def dbPathLk (db : Loc) (p : BFile) (fd : w64) : IProp GF :=
  iprop(db.[DB, go!"path"] ↦{DFrac.own (1 : Qp).half} p.path ∗ osLock .flock p.ino fd ∗ bSyncs db p)

/-- (2026-12-18, #92 landing 2a) **`dbPathLk` with the whole `path` field**: what `Open` holds until it gives
the closer token its half (`dbPathLkW_split`, before the core phase). -/
def dbPathLkW (db : Loc) (p : BFile) (fd : w64) : IProp GF :=
  iprop(db.[DB, go!"path"] ↦ p.path ∗ osLock .flock p.ino fd ∗ bSyncs db p)

/-- `dbPathLkW` as `dbPathLk` and the closer token's half of the field. -/
theorem dbPathLkW_split (db : Loc) (p : BFile) (fd : w64) :
    dbPathLkW (GF := GF) db p fd ⊢
      dbPathLk db p fd ∗ db.[DB, go!"path"] ↦{DFrac.own (1 : Qp).half} p.path := by
  unfold dbPathLkW dbPathLk
  iintro ⟨Hp, Ht, #Hs⟩
  ihave ⟨Hp1, Hp2⟩ := (typedPointsto_half_split _ p.path 1).1 $$ Hp
  iframe Hp1 Hp2 Ht Hs

/-- The sync options, from the writer side's `path` field. -/
theorem dbPathLk_syncs (db : Loc) (p : BFile) (fd : w64) :
    dbPathLk (GF := GF) db p fd ⊢ dbPathLk db p fd ∗ bSyncs db p := by
  unfold dbPathLk
  iintro ⟨Hp, Ht, #Hs⟩
  iframe; iframe #

/-- The tokens of `dbFd`'s locks are the `flock` token. -/
theorem dbFd_lockToks (i : Ino) (fd : w64) :
    osLock (GF := GF) .flock i fd ⊢ lockToks (GF := GF) fd (dbFd i) := by
  iintro H
  unfold lockToks
  isplitl []
  · iapply lockTok_none; simp [OsFd.lk]
  · iapply (lockTok_some (GF := GF) .flock fd (dbFd i) rfl).2; iexact H

/-! ## `metalock` -/

/-- The freelist's reader part, only when there is a freelist (round 2, F1/O4, F4.6): the
physical `readonlyTXIDs` is `F`'s values as a multiset. -/
def flRoOpt (fli : GoInterface) (F : GMap Nat w64) : IProp GF :=
  if fli = interface.nil then iprop(emp)
  else iprop(∃ ro, flRoOwn fli ro ∗ ⌜ro.Perm (F.toList.map Prod.snd)⌝)

/-- **The opening is over** (batch 41): `B.opn` discarded at `true`. `Open` holds it at 1 (`false`)
until after `loadFreelist` (so that, during the opening, only the spare pair registers readers),
then sets and discards it; `isBoltP` carries it (a pool reader has it). -/
def opnShot (B : BNs) : IProp GF := iprop(dghostVar B.opn DFrac.discard true)

omit go_gctx hos sem in
instance opnShot_persistent (B : BNs) : Persistent (opnShot (GF := GF) B) := by
  unfold opnShot; infer_instance

omit go_gctx hos sem in
instance opnShot_timeless (B : BNs) : Timeless (opnShot (GF := GF) B) := by
  unfold opnShot; infer_instance

omit go_gctx hos sem in
/-- The opening, not yet over (`Open` holds `B.opn` at 1), excludes `opnShot`. -/
theorem opnShot_pending (B : BNs) :
    opnShot (GF := GF) B ∗ dghostVar B.opn (DFrac.own 1) false ⊢ ⌜False⌝ := by
  unfold opnShot
  iintro ⟨H1, H2⟩
  ihave %h := dghostVar_valid_2 B.opn true DFrac.discard false (DFrac.own 1) $$ H1 H2
  ipureintro
  exact absurd h.2 (by decide)

/-- **The spare reader's clause** (batch 41) on a map of registered readers `M` (`metaR`'s txids
`F`, `pagesInv`'s `σ.R`): every registration is the spare reader's, `o = some k` its key (`none`:
the spare pair idle, so no registration). Holds during the opening (`opnShot` otherwise). -/
def sprCl {V : Type} (o : Option Nat) (M : GMap Nat V) : Prop :=
  ∀ k v, M !! k = some v → o = some k

/-- `metaR`'s readers' txids `F` (auth) with its quarter of the spare state `B.spr` and, unless
the opening is over, the spare clause (batch 41). -/
def fltxAuth (B : BNs) (F : GMap Nat w64) : IProp GF :=
  iprop(ghostMapAuth B.fltx 1 F ∗ ∃ o : Option Nat, ghostVar B.spr (1 : Qp).half.half o ∗
    (opnShot B ∨ ⌜sprCl o F⌝))

/-- **The spare pair idle** (batch 41): the spare side's half of `B.spr` at `none`. -/
def spareTok (B : BNs) : IProp GF := iprop(ghostVar B.spr (1 : Qp).half (none : Option Nat))

/-- **`metalock`'s resource**: half of the committed state and a quarter of the data, the
closed flag, halves of `opened`/`freelist`/`ops.writeAt`, the meta-borrow token `mlk` (W1: the
meta slots' page-cache bytes are the writer side's whole, `wdbCoreG`: only writer-side code writes
or syncs them; readers copy the metas from the mapped cells, `meta_take`), the readers' txids `F` with the freelist's
reader part, the persistent time receipt of the committed txid (session bbolt-inv: at least that
many counted steps were taken, so the txid is below `receiptBound GF ≤ 2 ^ 63`, what `fileHolds`
and `boltImage` ask of a file's txid when `Close` and `Tx.WriteTo` give one out; `Commit`'s meta
write raises it), and, while open, the committed state's well-formedness (session S4: with the
high-water mark's pages inside `maxMapSize`, what a reader's `Tx.WriteTo` image asks); the txids are at least 1
(U3 finding 6: `ReleasePendingPages` computes `t - 1` of each, which wraps at 0).
**The synced mark** (B9 of `notes/bbolt-durability-core.md`): `S C.txid`, by default `syncedB B C.txid`, the
committed version finished its commit's second `fdatasync`. It holds whenever `metalock` is free because the
fork's F1 fix (`upamanyus/bbolt@9084601`) has `writeMeta` hold `metalock` from the meta's `pwrite` through its
`fdatasync`: between the two, the commit step's closer gives the resource back with `S` weakened to
`syncedB B ν ∨ ⌜ν = C'.txid⌝` (`commitStep`), and `writeMeta` restores the mark after the sync
(`metaR_synced`) before it unlocks. A reader (`beginTx`) copies the mark out with the meta. -/
def metaR (B : BNs) (db : Loc) (p : BFile) (S : Nat → IProp GF := syncedB B) : IProp GF :=
  iprop(∃ (C : CommitSt) (F : GMap Nat w64) (cl : Bool) (fli : GoInterface) (wa : GoFunc),
    ghostVar B.cur (1 : Qp).half C ∗ ghostVar B.st (1 : Qp).half.half (treeData C, C.txid) ∗
    ghostVar B.cls (1 : Qp).half.half cl ∗
    db.[DB, go!"opened"] ↦{DFrac.own (1 : Qp).half} (!cl) ∗
    db.[DB, go!"freelist"] ↦{DFrac.own (1 : Qp).half} fli ∗
    (db.[DB, go!"ops"]).[dbOps, go!"writeAt"] ↦{DFrac.own (1 : Qp).half} wa ∗
    ghostVar B.mlk 1 () ∗ fltxAuth B F ∗ flRoOpt fli F ∗ ⧖ C.txid ∗ S C.txid ∗
    ⌜cl = false → C.metaOk ∧ treeOK C ∧ 1 ≤ C.txid ∧ C.hwm * 4096 ≤ 0xFFFFFFFFFFFF⌝ ∗ ⌜∀ k t, F !! k = some t → 1 ≤ t.toNat ∧ t.toNat ≤ C.txid⌝)

/-- **`metalock`'s synced mark restored** (B9): the commit step's closer gives `metaR` back with the mark
weakened to `syncedB B ν ∨ ⌜ν = ν'⌝` (the new version `ν'` not yet synced); the mark of `ν'` restores it. -/
theorem metaR_synced (B : BNs) (db : Loc) (p : BFile) (ν' : Nat) :
    syncedB (GF := GF) B ν' ∗ metaR B db p (fun ν => iprop(syncedB B ν ∨ ⌜ν = ν'⌝)) ⊢ metaR B db p := by
  iintro ⟨#Hs, HR⟩
  unfold metaR
  icases HR with ⟨%C, %F, %cl, %fli, %wa, H1, H2, H3, H4, H5, H6, H7, H8, H9, #H10, Hor, %h1, %h2⟩
  iexists C, F, cl, fli, wa
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  isplitl [Hor]
  · icases Hor with (#H | %h)
    · iexact H
    · subst h; iexact Hs
  ipureintro; exact ⟨h1, h2⟩

/-! ## `mmaplock` and `statlock` -/

/-- **A share of the database's file handle** (session S4, for `Tx.WriteTo`'s reads of the file
through `db.file`, S4a's blocker 1): `db.file` is `f` (not nil while mapped), the inode `i` the
receipts' base records (`B.t0`'s discarded fragment, `t0At`, so that a holder knows the inode is
the database's) and, unless `f` is nil (a closed database), the `*os.File` `f` open on `fd`, named
`nm`, its descriptor the database's (`dbFd i`). `mmaplock`'s resource holds `q / 2` of it (`Pm q`),
the writer side the other half (`wdbCoreG`); `close` (all three locks) gathers it. Each
existential is determined by its resources (for `Pm_fractional`). -/
def pmFile (B : BNs) (db : Loc) (dq : DFrac) (ms : MapSt) : IProp GF :=
  iprop(∃ f : Loc, db.[DB, go!"file"] ↦{dq} f ∗ ⌜ms ≠ none → f ≠ null⌝ ∗
    ∃ ti : Nat × Ino, ghostMapElem B.t0 () DFrac.discard ti ∗
    if f = null then iprop(emp)
    else iprop(∃ fn : w64 × GoString, fileOwn f fn.1 fn.2 dq ∗ osFd fn.1 dq (dbFd ti.2)))

/-- **`mmaplock`'s guarded resource** at fraction `q` (`RLock` gives `Pm rfrac`, `Lock` gives
`Pm 1`): a share of the mapping's state and fields, and `q` of the token `mtok`, and (session S4)
`q / 2` of the file handle (`pmFile`; mapped implies open: a nil `db.file` only unmapped). -/
def Pm (B : BNs) (db : Loc) (q : Qp) : IProp GF :=
  iprop(∃ ms : MapSt, ghostVar B.map q.half.half ms ∗ mapFields db (DFrac.own q.half) ms ∗
    ghostVar B.mtok q () ∗ pmFile B db (DFrac.own q.half) ms)

/-- `mmaplock`'s resource without the token (what a registered reader keeps: its `mtok rfrac`
is deposited in `pagesInv`). -/
def PmNoTok (B : BNs) (db : Loc) (q : Qp) : IProp GF :=
  iprop(∃ ms : MapSt, ghostVar B.map q.half.half ms ∗ mapFields db (DFrac.own q.half) ms ∗
    pmFile B db (DFrac.own q.half) ms)

/-- **`statlock`'s guarded resource**: the database's statistics (none if `db.stats` is nil). -/
def Ps (sp : Loc) (q : Qp) : IProp GF :=
  if sp = null then iprop(emp) else iprop(∃ s : Stats, sp ↦{DFrac.own q} s)

/-- A reader-token pair of `mmaplock` and `statlock` (what the pool lends, and the spare). -/
def rdPair (B : BNs) (db sp : Loc) : IProp GF :=
  iprop(sync.ownRWMutex db.[DB, go!"mmaplock"] (Pm B db) ∗
    sync.ownRWMutex db.[DB, go!"statlock"] (Ps sp))

/-- **The spare reader-token pair, idle** (batch 41: with `spareTok`), what the writer side holds
and `freepages`' read transaction borrows and gives back (`pairBack`). -/
def sparePair (B : BNs) (db sp : Loc) : IProp GF := iprop(rdPair B db sp ∗ spareTok B)

/-! ## `rwlock` -/

/-- **The writer side's pure state**: the committed state, the freelist, the mapping, the
file's `OsMeta`, the `W` slots and their page-cache bytes `wb`, the freelist interface, a leaked
mapping (B6.1), the file and its fd. -/
structure WDb where
  C : CommitSt
  fl : FLPg
  ms : MapSt
  m : OsMeta
  W : List Nat
  wb : Nat → List w8
  fli : GoInterface
  junk : Option (Loc × Nat)
  f : Loc
  fd : w64

-- `extentBytes`: `Model/StoreFl.lean` (session S4).

/-- The writer's cells of the `W` slots inside the mapping (batch 24: after `DB.grow` the file
may extend past the mapping; a slot past it has only its page-cache bytes, `wBytes`, until a
remap maps the file), and of the mapping's partial last slot (batch 15: a mapping of
`maxMapSize` ends 4095 bytes into a slot, which is no store slot and whose `W` slot, if any, has
no whole cells), the client halves, any values. -/
def wCells (ms : MapSt) (W : List Nat) : IProp GF :=
  match ms with
  | some (base, len) => iprop(([∗list] s ∈ W, if 4096 * (s + 1) ≤ len then
        iprop(∃ vf, cellsR base (4096 * s) 4096 vf) else iprop(emp)) ∗
      ∃ vf, cellsR base (4096 * (len / 4096)) (len % 4096) vf)
  | none => iprop(emp)

/-- The writer's page-cache bytes of the `W` slots inside the file (`osBytes` whole), the partial
last slot's too (batch 9: a file truncated to `growSize + AllocSize` need not end on a page). -/
def wBytes (p : BFile) (W : List Nat) (wb : Nat → List w8) (size : Nat) : IProp GF :=
  iprop([∗list] s ∈ W, if 4096 * (s + 1) ≤ size then
    iprop(∃ xs : List ByteG, bBytes p (4096 * s) (DFrac.own 1) xs ∗
      ⌜xs.map Prod.fst = wb s⌝)
    else if 4096 * s < size then
      iprop(∃ xs : List ByteG, bBytes p (4096 * s) (DFrac.own 1) xs ∗
        ⌜xs.map Prod.fst = (wb s).take (size - 4096 * s)⌝)
    else iprop(emp))

/-- Half of the page-cache bytes of slot `s` of the file `p`, holding `bs` (session S4: the synced
freelist page's, which the store holds the other half of while the page is the committed state's
and not freed, `flxS`). -/
def osSlotH (p : BFile) (s : Nat) (bs : List w8) : IProp GF :=
  iprop(∃ xs : List ByteG, bBytes p (4096 * s) (DFrac.own (1 : Qp).half) xs ∗
    ⌜xs.map Prod.fst = bs⌝)

/-- The `W` slots `W` but `X` (as `wBytes`), and half of the slots `X`' bytes (session S4: `X` the
synced freelist page's extent while it is the store's half, `flxS`; the writer never writes it). -/
def wBytesX (p : BFile) (W X : List Nat) (wb : Nat → List w8) (size : Nat) : IProp GF :=
  iprop(wBytes p (W.filter (fun s => decide (s ∉ X))) wb size ∗ [∗list] s ∈ X, osSlotH p s (wb s))

/-- **The writer side's facts** (design §3.5). -/
def wdbOK (w : WDb) : Prop :=
  (∀ b l, w.ms = some (b, l) → w.m.maps = GMap.singleton b l) ∧
  (w.ms = none → w.m.maps = ∅ ∨ ∃ jb jl, w.junk = some (jb, jl) ∧
    w.m.maps = GMap.singleton jb jl) ∧
  w.C.hwm * 4096 ≤ w.m.size ∧
  -- the `W` slots: the complement of the store slots and the metas, below the mapping or file
  (∀ s, s ∈ w.W ↔ 2 ≤ s ∧ s < max (mapLen w.ms) w.m.size / 4096 ∧ s ∉ treeSlots w.C ∧
    s ∉ pendSlots w.fl) ∧
  -- B2: within `[2, hwm)`, free ids are neither tree nor pending slots (the rest are leaked)
  (∀ x ∈ w.fl.free, x.toNat ∉ treeSlots w.C) ∧
  -- F4.2: the synced freelist page can be reloaded
  (∀ f, w.C.flpg = some f → flCurOK w.fl w.C (extentBytes w.wb f)) ∧
  -- the writer's txid and the high-water mark do not wrap (batch 6, `Free`'s pending entry of
  -- `C.txid + 1`: `treeOK`'s `txid < 2 ^ 63`, the current meta's `pgid`)
  w.C.txid + 1 < 2 ^ 64 ∧ w.C.hwm < 2 ^ 64 ∧
  -- batch 30: the high-water mark's pages lie inside the mapping (`Open` maps at least the file,
  -- `DB.allocate` remaps whenever the mark passes the mapping; `Commit` gives `Bucket.spill`'s
  -- premise `X.t.mv.pgid'.toNat * 4096 ≤ mapLen w.ms` from it)
  (∀ b l, w.ms = some (b, l) → w.C.hwm * 4096 ≤ l) ∧
  -- batch 30 (`DB.grow`): a mapping of at most `AllocSize` covers the file (every mapping is at
  -- least the file when made; `grow` then truncates to the mapping's length, `growSize`)
  (∀ b l, w.ms = some (b, l) → l ≤ 0x1000000 → w.m.size ≤ l) ∧
  -- batch 30 (`DB.grow`): the tree and pending slots lie below the high-water mark, so every slot
  -- past the file's end is a `W` slot (`Truncate`'s cells of `[size, len)` come from `wCells`)
  (∀ s, s ∈ treeSlots w.C ∨ s ∈ pendSlots w.fl → s < w.C.hwm) ∧
  -- batch 32 (U9e): free ids lie below the high-water mark (`storeOK`'s `flBelow`; `node.spill`'s
  -- allocated pages are then below `tx.meta.Pgid()`, its panic check)
  (∀ x ∈ w.fl.free, x.toNat < w.C.hwm) ∧
  -- batch 37 (U4d): the file's size is an `int64` (`DB.fileSize`'s `Stat`; `Open` reads it,
  -- `DB.grow` truncates to an `int64`); session S3g: at most `maxMapSize`, as `fileHoldsM` asks, so
  -- that `Close` gives back a file `Open` can reopen: `Open`'s file is; a mapping fits the model's
  -- address space (`maxAddr = 2 ^ 47`: every mapped cell is a heap cell below it), `DB.grow` truncates
  -- to at most the mapping plus a page plus `AllocSize` (`2 ^ 47 + 2 ^ 12 + 2 ^ 24`), a write ends
  -- inside the mapping or the file; and, unless the file model failed in a way the premises exclude,
  -- whole pages (`fileHolds` asks it: `Open`'s file is, `DB.grow` truncates to whole pages, a
  -- commit's write lands whole pages, or fails at `maxBytes`, page-aligned)
  wdbSz w.m w.ms ∧
  -- batch 37 (U4d): a file past the mapping ends on a page (its partial last page would have no
  -- owner; bbolt never makes such a file: `Open` maps at least the file, `DB.grow` above
  -- `AllocSize` truncates to whole pages)
  (∀ b l, w.ms = some (b, l) → w.m.size ≤ l ∨ w.m.size % 4096 = 0) ∧
  -- batch 37 (U5d): a `W` slot inside the file holds a page's bytes (its page-cache bytes `wb`)
  (∀ s ∈ w.W, 4096 * (s + 1) ≤ w.m.size → (w.wb s).length = 4096) ∧
  -- maintainer 13 (U4e's gap 2): the file's partial last page's bytes cover the file's part of
  -- it (`DB.grow` makes it a whole page: `wBytes`' `take` then leaves no byte to nobody)
  (∀ s, 4096 * s < w.m.size → w.m.size < 4096 * (s + 1) → w.m.size - 4096 * s ≤ (w.wb s).length) ∧
  -- maintainer 13 (U4e's gap 3): the file's descriptor is not negative (`OpenFile` gives it;
  -- `File.Truncate`'s premise)
  0 ≤ w.fd.toInt

/-- The writer side but its share of the data, its freelist object, spare pair and receipts:
`db.rwtx` is `rw` (half of it: the writer slot, `wrSlot`, holds the other, R4-A) and the writer's part
of the store's state `ws` (idle, or a live writer's,
`wdbLive`), and its share `mq` of the mapping fields (½ idle; ¼ live, the writer's fractions
holding the other quarter, `wtxFrac`); its half of `db.ops.writeAt` is the file's `WriteAt`
method value (batch 37, U10: `Open` sets `db.ops.writeAt = db.file.WriteAt`). -/
def wdbCoreG (B : BNs) (db : Loc) (p : BFile) (rw : Loc) (ws : WSt) (mq : Qp) (w : WDb) :
    IProp GF :=
  iprop(
    ghostVar B.cur (1 : Qp).half.half w.C ∗
    ghostVar B.fl (1 : Qp).half w.fl ∗ ghostVar B.map (1 : Qp).half w.ms ∗
    ghostVar B.out (1 : Qp).half false ∗ ghostVar B.wv (1 : Qp).half ws ∗
    db.[DB, go!"freelist"] ↦{DFrac.own (1 : Qp).half} w.fli ∗
    db.[DB, go!"opened"] ↦{DFrac.own (1 : Qp).half} true ∗
    (db.[DB, go!"ops"]).[dbOps, go!"writeAt"] ↦{DFrac.own (1 : Qp).half}
      methods (go.GoType.PointerType os.File.ty) go!"WriteAt" #w.f ∗
    db.[DB, go!"rwtx"] ↦{DFrac.own (1 : Qp).half} rw ∗ db.[DB, go!"file"] ↦{DFrac.own (1 : Qp).half} w.f ∗
    dbPathLk db p w.fd ∗
    db.[DB, go!"datasz"] ↦ W64 (mapLen w.ms : Int) ∗
    mapFields db (DFrac.own mq) w.ms ∗
    bMeta p w.C [] w.m ∗ fileOwn w.f w.fd p.path (DFrac.own (1 : Qp).half) ∗
    osFd w.fd (DFrac.own (1 : Qp).half) (dbFd p.ino) ∗
    metaCellsQ (1 : Qp).half.half w.ms w.C ∗ metaOsBytes p (DFrac.own 1) w.C ∗
    wCells w.ms w.W ∗ wBytesX p w.W (flxS w.C w.fl w.wb) w.wb w.m.size ∗
    (match w.junk with
     | some (jb, jl) => iprop((∃ vf, cellsR jb 0 jl vf) ∗ dghostVar B.nf DFrac.discard true ∗
         ⌜¬ FsNoErr⌝)
     | none => iprop(dghostVar B.nf (DFrac.own 1) false)))

/-- The idle writer side's core: no `rwtx`, no live writer. -/
def wdbCore (B : BNs) (db : Loc) (p : BFile) (w : WDb) : IProp GF :=
  wdbCoreG B db p null wIdle (1 : Qp).half w

/-- **The writer side's resources** (design §3.5): `wdbCore`, its quarter of the data, the
freelist object but its reader part, the spare reader-token pair, and the persistent receipt of
the committed txid, `⧖ C.txid` (B10, R1: `Commit` raises it by a step to bound the next txid; until
then the exclusive receipts `⧗ (C.txid - t0)`, which needed `receiptBound GF ≤ 2 ^ 62`). -/
def wdbOwn (B : BNs) (db : Loc) (p : BFile) (sp : Loc) (t0 : Nat) (w : WDb) : IProp GF :=
  iprop(wdbCore B db p w ∗ ghostVar B.st (1 : Qp).half.half (treeData w.C, w.C.txid) ∗
    flPgOwn w.fli w.fl ∗ sparePair B db sp ∗ ⧖ w.C.txid)

/-- **A live writer's database side** (in its exclusive part, `txExcl`): `db.rwtx` is the
transaction `tx`, the store's writer state `ws`; its quarter of the data is in `wtxFrac`. -/
def wdbLive (B : BNs) (db : Loc) (p : BFile) (sp : Loc) (t0 : Nat) (tx : Loc) (ws : WSt)
    (w : WDb) : IProp GF :=
  iprop(wdbCoreG B db p tx ws (1 : Qp).half.half w ∗ flPgOwn w.fli w.fl ∗ sparePair B db sp ∗
    ⧖ w.C.txid)

/-- **`Open`'s writer side before `loadFreelist`** (design §3.11, core phase): `wdbCore` and the
data's quarter, with no freelist (`fl = ∅`, `db.freelist` nil). -/
def wdbOpen (B : BNs) (db : Loc) (p : BFile) (w : WDb) : IProp GF :=
  iprop(wdbCore B db p w ∗ ghostVar B.st (1 : Qp).half.half (treeData w.C, w.C.txid) ∗
    ⌜w.fl = FLPg.empty ∧ w.fli = interface.nil⌝)

/-- **A closed database's writer side**: the other halves of the ghost state and of the fields
`Close` wrote, and the closer token (session S3f: every `Close` takes the client's `boltCloser`
and deposits it here, half of it, the closed writer slot the other half, R4-A: so that its holder
knows the database open). -/
def closedR (B : BNs) (db : Loc) : IProp GF :=
  iprop(ghostVar B.cls (1 : Qp).half true ∗
    ghostVar B.clo (1 : Qp).half () ∗ ∃ (C : CommitSt) (fl : FLPg) (ms : MapSt),
    ghostVar B.cur (1 : Qp).half.half C ∗ ghostVar B.st (1 : Qp).half.half (treeData C, C.txid) ∗
    ghostVar B.fl (1 : Qp).half fl ∗ ghostVar B.map (1 : Qp).half ms ∗
    mapFields db (DFrac.own (1 : Qp).half) ms ∗
    ghostVar B.out (1 : Qp).half false ∗ ghostVar B.wv (1 : Qp).half wIdle ∗
    db.[DB, go!"opened"] ↦{DFrac.own (1 : Qp).half} false ∗
    db.[DB, go!"freelist"] ↦{DFrac.own (1 : Qp).half} interface.nil ∗
    (∃ wa : GoFunc, (db.[DB, go!"ops"]).[dbOps, go!"writeAt"] ↦{DFrac.own (1 : Qp).half} wa))

/-- **`rwlock`'s resource**: the writer token while the writer side is idle (the side itself is in
the writer slot, `wrSlot`, R4-A), or closed. -/
def rwR (B : BNs) (db : Loc) (p : BFile) (sp : Loc) (t0 : Nat) : IProp GF :=
  iprop((ghostVar B.wtk 1 () ∗ ghostVar B.cls (1 : Qp).half false) ∨ closedR B db)

/-! ## Lemma statements (U3, U4, U5) -/

/-- An existential whose witness its resources determine is fractional. -/
theorem fracEx {X : Type} (Φ : X → Qp → IProp GF) (hfrac : ∀ x, Fractional (Φ x))
    (hagree : ∀ x y q1 q2, Φ x q1 ∗ Φ y q2 ⊢ ⌜x = y⌝) :
    Fractional (fun q => iprop(∃ x, Φ x q)) := by
  refine ⟨fun p q => ⟨?_, ?_⟩⟩
  · iintro ⟨%x, H⟩
    icases ((hfrac x).fractional p q).1 $$ H with ⟨H1, H2⟩
    isplitl [H1]
    · iexists x; iexact H1
    · iexists x; iexact H2
  · refine (sep_exists_right.1).trans (exists_elim fun x => ?_)
    refine (sep_exists_left.1).trans (exists_elim fun y => ?_)
    refine (and_intro (hagree x y p q) .rfl).trans (pure_elim_left fun h => ?_)
    subst h
    exact ((hfrac x).fractional p q).2.trans (exists_intro (Ψ := fun x => Φ x (p + q)) x)

theorem fileOwn_fractional (f : Loc) (fd : w64) (nm : GoString) :
    Fractional (fun q : Qp => fileOwn (GF := GF) f fd nm (DFrac.own q)) where
  fractional q1 q2 := by
    have hfr : ∀ inner : Loc, Fractional (fun q : Qp =>
        (structFieldRef internal.poll.FD go!"Sysfd" (structFieldRef os.file go!"pfd" inner) ↦{DFrac.own q} fd : IProp GF)) := fun inner =>
      fractional_of_dfractional (fun dq => (structFieldRef internal.poll.FD go!"Sysfd" (structFieldRef os.file go!"pfd" inner) ↦{dq} fd : IProp GF))
    refine ⟨?_, ?_⟩
    · unfold fileOwn
      iintro ⟨%inner, #Hf, Hfd, #Hn, #Hnb, #Hap, #Hsys⟩
      icases ((hfr inner).fractional q1 q2).1 $$ Hfd with ⟨H1, H2⟩
      isplitl [H1]
      · iexists inner; iframe; iframe #
      · iexists inner; iframe; iframe #
    · unfold fileOwn
      iintro ⟨⟨%inner, #Hf, Hfd1, #Hn, #Hnb, #Hap, #Hsys⟩, ⟨%inner2, #Hf2, Hfd2, #Hn2, #Hn2b, #Hap2, #Hsys2⟩⟩
      icombine Hf Hf2 gives %Heq
      cases Heq
      iexists inner
      iframe #
      iapply ((hfr inner).fractional q1 q2).2
      iframe

/-- Two shares of the file handle agree on the descriptor and the name. -/
theorem fileOwn_agree (f : Loc) (fd fd' : w64) (nm nm' : GoString) (dq1 dq2 : DFrac) :
    fileOwn (GF := GF) f fd nm dq1 ∗ fileOwn f fd' nm' dq2 ⊢ ⌜fd = fd' ∧ nm = nm'⌝ := by
  unfold fileOwn
  iintro ⟨⟨%i1, #Hf1, Hd1, #Hn1, #Hn1b, #Hap1, -⟩, ⟨%i2, #Hf2, Hd2, #Hn2, #Hn2b, #Hap2, -⟩⟩
  icombine Hf1 Hf2 gives %Heq
  cases Heq
  icombine Hd1 Hd2 gives %h1
  icombine Hn1 Hn2 gives %h2
  ipureintro
  exact ⟨by first | exact h1.2 | exact h1, by first | exact h2.2 | exact h2⟩

/-- Two shares of a descriptor agree on its description. -/
theorem osFd_agree' (fd : w64) (dq1 dq2 : DFrac) (d1 d2 : OsFd) :
    osFd (GF := GF) fd dq1 d1 ∗ osFd fd dq2 d2 ⊢ ⌜d1 = d2⌝ := by
  unfold osFd
  iintro ⟨H1, H2⟩
  ihave %h := gFdElem_valid_2 _ _ _ _ _ _ $$ H1 H2
  ipureintro; exact h.2

theorem pmFile_fractional (B : BNs) (db : Loc) (ms : MapSt) :
    Fractional (fun q => pmFile (GF := GF) B db (DFrac.own q) ms) := by
  unfold pmFile
  refine fracEx _ (fun f => ?_) (fun x y q1 q2 => ?_)
  · have h1 : Fractional (fun q : Qp => (db.[DB, go!"file"] ↦{DFrac.own q} f : IProp GF)) :=
      fractional_of_dfractional (fun dq => (db.[DB, go!"file"] ↦{dq} f : IProp GF))
    have h2 : Fractional (fun q : Qp => iprop(∃ ti : Nat × Ino,
        ghostMapElem (GF := GF) B.t0 () DFrac.discard ti ∗
        if f = null then iprop(emp)
        else iprop(∃ fn : w64 × GoString, fileOwn f fn.1 fn.2 (DFrac.own q) ∗
          osFd fn.1 (DFrac.own q) (dbFd ti.2)))) := by
      refine fracEx _ (fun ti => ?_) (fun a b q1 q2 => ?_)
      · by_cases hf : f = null
        · simp only [hf, ↓reduceIte]; infer_instance
        · simp only [hf, ↓reduceIte]
          have : Fractional (fun q : Qp => iprop(∃ fn : w64 × GoString,
              fileOwn (GF := GF) f fn.1 fn.2 (DFrac.own q) ∗ osFd fn.1 (DFrac.own q) (dbFd ti.2))) := by
            refine fracEx _ (fun fn => ?_) (fun a b q1 q2 => ?_)
            · have := fileOwn_fractional (GF := GF) f fn.1 fn.2
              have := osFd_fractional (GF := GF) fn.1 (dbFd ti.2)
              infer_instance
            · iintro ⟨⟨H1, -⟩, ⟨H2, -⟩⟩
              ihave %h := fileOwn_agree f a.1 b.1 a.2 b.2 _ _ $$ [H1 H2]
              · iframe
              ipureintro; exact Prod.ext h.1 h.2
          infer_instance
      · iintro ⟨⟨H1, -⟩, ⟨H2, -⟩⟩
        icombine H1 H2 gives %h
        ipureintro; exact h.2
    infer_instance
  · iintro ⟨⟨H1, -⟩, ⟨H2, -⟩⟩
    icombine H1 H2 gives %h
    ipureintro; exact (by first | exact h.2 | exact h)

theorem Pm_fractional (B : BNs) (db : Loc) : Fractional (Pm (GF := GF) B db) := by
  have fea : ∀ {X : Type} (Φ : X → Qp → IProp GF), (∀ x, Fractional (Φ x)) →
      (∀ x y q1 q2, Φ x q1 ∗ Φ y q2 ⊢ ⌜x = y⌝) → Fractional (fun q => iprop(∃ x, Φ x q)) := by
    intro X Φ hfrac hagree
    refine ⟨fun p q => ⟨?_, ?_⟩⟩
    · iintro ⟨%x, H⟩
      icases ((hfrac x).fractional p q).1 $$ H with ⟨H1, H2⟩
      isplitl [H1]
      · iexists x; iexact H1
      · iexists x; iexact H2
    · refine (sep_exists_right.1).trans (exists_elim fun x => ?_)
      refine (sep_exists_left.1).trans (exists_elim fun y => ?_)
      refine (and_intro (hagree x y p q) .rfl).trans (pure_elim_left fun h => ?_)
      subst h
      exact ((hfrac x).fractional p q).2.trans (exists_intro (Ψ := fun x => Φ x (p + q)) x)
  unfold Pm
  refine fea _ (fun ms => ?_) (fun x y q1 q2 => ?_)
  · have h1 : Fractional (fun q : Qp => ghostVar (GF := GF) B.map q.half.half ms) :=
      ⟨fun p q => by
        rw [Qp_half_add, Qp_half_add]; exact (ghostVar_fractional _ _).fractional _ _⟩
    have hd : DFractional (fun dq => mapFields (GF := GF) db dq ms) := by
      rcases ms with _ | ⟨b, l⟩ <;> simp only [mapFields] <;> infer_instance
    have h2 : Fractional (fun q : Qp => mapFields (GF := GF) db (DFrac.own q.half) ms) :=
      ⟨fun p q => by
        rw [Qp_half_add]
        exact (fractional_of_dfractional (h := hd) _).fractional
          p.half q.half⟩
    have h3 : Fractional (fun q : Qp => ghostVar (GF := GF) B.mtok q ()) :=
      ghostVar_fractional _ _
    have h4 : Fractional (fun q : Qp => pmFile (GF := GF) B db (DFrac.own q.half) ms) :=
      ⟨fun p q => by rw [Qp_half_add]; exact (pmFile_fractional B db ms).fractional _ _⟩
    infer_instance
  · iintro ⟨⟨H1, -⟩, ⟨H2, -⟩⟩
    icombine H1 H2 gives %H
    ipureintro; exact H.2

theorem Ps_fractional (sp : Loc) : Fractional (Ps (GF := GF) sp) := by
  have fea : ∀ {X : Type} (Φ : X → Qp → IProp GF), (∀ x, Fractional (Φ x)) →
      (∀ x y q1 q2, Φ x q1 ∗ Φ y q2 ⊢ ⌜x = y⌝) → Fractional (fun q => iprop(∃ x, Φ x q)) := by
    intro X Φ hfrac hagree
    refine ⟨fun p q => ⟨?_, ?_⟩⟩
    · iintro ⟨%x, H⟩
      icases ((hfrac x).fractional p q).1 $$ H with ⟨H1, H2⟩
      isplitl [H1]
      · iexists x; iexact H1
      · iexists x; iexact H2
    · refine (sep_exists_right.1).trans (exists_elim fun x => ?_)
      refine (sep_exists_left.1).trans (exists_elim fun y => ?_)
      refine (and_intro (hagree x y p q) .rfl).trans (pure_elim_left fun h => ?_)
      subst h
      exact ((hfrac x).fractional p q).2.trans (exists_intro (Ψ := fun x => Φ x (p + q)) x)
  unfold Ps
  by_cases h : sp = null
  · simp only [h, ite_true]; exact ⟨fun _ _ => emp_sep.symm⟩
  · simp only [h, ite_false]
    refine fea _ (fun s => fractional_of_dfractional
      (fun dq => typedPointsto (GF := GF) sp s dq)) (fun x y q1 q2 => ?_)
    iintro ⟨H1, H2⟩
    icombine H1 H2 gives %H
    ipureintro; exact H

/-- The `W` slots are neither tree nor pending slots, nor metas. Used by U3/U4 (`store_publish`,
`store_free` move slots between the store and `W`). -/
theorem wdbOK_partition (w : WDb) (h : wdbOK w) :
    ∀ s ∈ w.W, 2 ≤ s ∧ s ∉ treeSlots w.C ∧ s ∉ pendSlots w.fl := by
  intro s hs
  obtain ⟨h2, -, ht, hp⟩ := (h.2.2.2.1 s).1 hs
  exact ⟨h2, ht, hp⟩

end locks

end bbolt
end EtcdGrove
end Perennial
