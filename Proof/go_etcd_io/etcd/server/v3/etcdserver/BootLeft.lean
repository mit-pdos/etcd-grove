/- Lean-first (no Rocq counterpart).

# A first start's leftovers: what a crash inside a member's first `NewServer` leaves (B4 S1, 2026-12-04)

`notes/etcd-crash-b4.md` §1 (the crash points) and S1; the trusted widening it is for: `notes/etcd-crash-b4-trusted.md`.
Definitions (and the sanity lemmas `wal.bootRes_bootResLeftD`, `dataAreaFresh_left`). Used (B4 S3, 2026-12-04) by
`memberFirstL` (`etcd/dist/crash/MemberGen.lean`), P3's boot law and, in the keep slot's form (`walAreaBlankK`,
`dataAreaLeft`), by `wal.bootResLeftK`, the fresh `Pre` of `NewServer.crashAware_dist.law` (an internal `.law`). The
trusted text (`bootstrap.wp_proof_dist`'s precondition) is to take `wal.bootResLeftD` in place of `wal.bootRes` once
approved (§2.1 of the trusted note); not applied.

Go at the etcd pin (`d60ae0595`, `etc/goose.py`), dedicated WAL directory `srvWalDirOf d` (a root of its own, so the
data directory `d` holds only `member/`): a first start's `bootstrap` (`server/etcdserver/bootstrap.go:52`) runs
1. `TouchDirAll(d)`, `TouchDirAll(d/member)` (`:63,67`), `bootstrapSnapshot`'s `TouchDirAll(d/member/snap)` (`:243`):
   each directory made and its parent synced, then `IsDirWriteable` writes and removes `<dir>/.touch`
   (`client/pkg/fileutil/fileutil.go:36-45`); a crash in between leaves `.touch` (`bootFs.restartDir`'s case);
2. `bootstrapBackend` (`:308`): bbolt `Open` of `d/member/snap/db` (create, `init`: `ApiInitLeft.lean`), then
   `CreateMetaBucket` (`:319`), committed on the backend's timer; the hooks write no index at index `0`
   (`schema/cindex.go:102`), and nothing else writes the backend before `wal.Create`;
3. `wal.Create` (`storage/wal/wal.go:131`) in the WAL area: a `wal.tmp` leftover before its rename is durable
   (`walAreaFresh` admits it, `Create` removes it), after it a WAL whose history is `Create`'s, `[]`;
4. after `Create`: `cluster.Finalize`'s, the lessor's, `mvcc.New`'s, the auth store's buckets, any data.
So the next boot finds (A) no WAL, `d` holding at most `member/`, `member/snap/`, the `.touch` probes and a `db` that is
absent, an interrupted `init`'s bytes, the empty database or the meta bucket alone; or (B) a blank WAL (`Create`'s,
nothing saved: inside `NewServer` no `Save` runs) and `d` holding both directories, the probes and any `db`, which Go
removes durably (`removeBackendDurably`, `bootstrap.go:285`) before it `Discard`s the WAL (`unsaved.go:103`).

Not here (left to S2/S6, with their own review): a WAL with a torn first `Save` (the raft loop's, after `NewServer`
returned), whose `wal.Unsaved` answer depends on the decoder reading the torn frame as `io.EOF`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBoot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.OpenWalDefs
public import Spec.go_etcd_io.bbolt.ApiCrash
public import Spec.go_etcd_io.bbolt.ApiInitLeft
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **The names of a directory's claim are among `l`**: every name the claim's current entries map is one of `l`. -/
def namesIn (h : Fs.NamesH) (l : List GoString) : Prop := ∀ b, (h.cur !! b).isSome → b ∈ l

section inst
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **The probe name `.touch` of a directory's claim `h`**: nothing, or a regular file with any contents, given whole
(`trFile i False`, as `bootFs.restartDir`'s: a crash between `IsDirWriteable`'s `WriteFile` and `Remove`). -/
def touchLeft (h : Fs.NamesH) : IProp GF :=
  iprop(⌜h.cur !! go!".touch" = none⌝ ∨
    ∃ i, ⌜h.cur !! go!".touch" = some (.file i)⌝ ∗ trFile i False)

/-- (M5 (ii) option (B), 2026-12-11) **The probe name `.touch` after any crash**: `touchLeft`, or a directory. What a
crash's durable tree gives where nothing excludes a directory at `.touch` (a born member's data and member directories,
whose `.touch` claims no lend fact follows): `bootFs.restartDir`'s three cases, the directory one handled by Go as an
error (`TouchDirAll`'s `IsDirWriteable` fails with `EISDIR`, `client/pkg/fileutil/fileutil.go:36-45`; `bootstrap`
returns it, `server/etcdserver/bootstrap.go:64, :68`). -/
def touchLeftD (h : Fs.NamesH) : IProp GF :=
  iprop(touchLeft h ∨ ∃ J', ⌜h.cur !! go!".touch" = some (.dir J')⌝)

/-- **The file of inode `i` at `member/snap/db`, as a crash inside first starts leaves it** (see the file header),
given whole with every byte durable: an interrupted `init`'s bytes (`bbolt.initLeft`, which a writable `Open`
initializes again), only before `wal.Create` (`blank = false`); or (hF0e S3d, 2026-12-06) at any `blank`, an
interrupted `init`'s leftover as bbolt's crash record gives it (`bbolt.fileInitC`: the next `Open` initializes it
again or opens `init`'s empty database); or a database file holding `D`
(`fileHoldsMDur`: `boltImage`, which admits the empty file at `D = ∅`), where before `Create` `D` is the empty
database or the meta bucket alone and empty (`CreateMetaBucket`), and after it (`blank = true`) any data. -/
def dbLeft (i : Fs.Ino) (blank : Bool) : IProp GF :=
  iprop((⌜blank = false⌝ ∗ ∃ (m : Fs.OsMeta) (bs : List w8), Fs.osMeta i (DFrac.own 1) m ∗
      Fs.osBytes i 0 (DFrac.own 1) (bs.map Fs.durB) ∗
      ⌜m.maps = ∅ ∧ m.size = bs.length ∧ m.lo = bs.length ∧ m.hi = bs.length ∧ bbolt.initLeft bs⌝) ∨
    bbolt.fileInitC i ∨
    ∃ D : bbolt.Data, bbolt.fileHoldsMDur i D ∗
      ⌜blank = true ∨ D = ∅ ∨ D = (∅ : bbolt.Data).insert go_etcd_io.etcd.server.v3.storage.schema.metaName ∅⌝)

/-- **`member/snap`'s leftovers** (the claim `hs` on the names of the snapshot directory `js`): only `.touch` and
`db`, the probe's leftover, and `db` absent or `dbLeft`; and (B4 S7, 2026-12-04, Frans; Upamanyu #50) no name outside
`snap.snapDirNames` is a directory in any state a crash of the claim's history keeps (`valAfter` at any kept set `K`):
nothing a first start runs makes a directory in `member/snap`, so the property is crash-stable (a crash keeps it of
the next generation's claim, whose history is its boot entries alone). -/
def snapLeft (js : Fs.Ino) (hs : Fs.NamesH) (blank : Bool) : IProp GF :=
  iprop(⌜namesIn hs [go!".touch", go!"db"]⌝ ∗ touchLeft hs ∗
    (⌜hs.cur !! go!"db" = none⌝ ∨ ∃ i, ⌜hs.cur !! go!"db" = some (.file i)⌝ ∗ dbLeft i blank) ∗
    ⌜∀ (b : GoString) (K : Nat → Prop) (J' : Fs.Ino), (Fs.NameSet.except snap.snapDirNames).Mem b →
      hs.valAfter js K b ≠ some (.dir J')⌝)

/-- **`member`'s leftovers** (the claim `hm` on the member directory's names): only `.touch` and `snap`; `snap`
absent only before `wal.Create`, else a directory whose whole names claim is held, with `snapLeft`. -/
def memberLeft (hm : Fs.NamesH) (blank : Bool) : IProp GF :=
  iprop(⌜namesIn hm [go!".touch", go!"snap"]⌝ ∗ touchLeft hm ∗
    (⌜hm.cur !! go!"snap" = none ∧ blank = false⌝ ∨
     ∃ (js : Fs.Ino) (hs : Fs.NamesH), ⌜hm.cur !! go!"snap" = some (.dir js)⌝ ∗
       Fs.osNames js (.except []) (DFrac.own 1) hs ∗ snapLeft js hs blank))

/-- **The data directory's leftovers** (the claim `h` on `d`'s names): only `.touch` and `member`; `member` absent
only before `wal.Create`, else a directory whose whole names claim is held, with `memberLeft`. -/
def dataLeft (h : Fs.NamesH) (blank : Bool) : IProp GF :=
  iprop(⌜namesIn h [go!".touch", go!"member"]⌝ ∗ touchLeft h ∗
    (⌜h.cur !! go!"member" = none ∧ blank = false⌝ ∨
     ∃ (jm : Fs.Ino) (hm : Fs.NamesH), ⌜h.cur !! go!"member" = some (.dir jm)⌝ ∗
       Fs.osNames jm (.except []) (DFrac.own 1) hm ∗ memberLeft hm blank))

/-- A data directory with no names has no leftovers (`memberAreasFresh`'s data part is `dataLeft`'s first case). -/
theorem dataLeft_empty (h : Fs.NamesH) (hn : ∀ b, h.cur !! b = none) : ⊢ dataLeft (GF := GF) h false := by
  unfold dataLeft touchLeft
  isplitr
  · ipureintro; intro b hb; rw [hn b] at hb; simp at hb
  isplitr
  · ileft; ipureintro; exact hn _
  ileft; ipureintro; exact ⟨hn _, rfl⟩

end inst

/-- **`walFilesR` with its incarnation recorded clean** (`hNT`, WT-1's route (1), 2026-12-05): `walCleanI a.dir i` in
place of the never-torn wand (`WalFs.walCleanI_not_torn` gives it back, `walFilesRC_walFilesR`). What a first start's
leftover blank WAL holds: `Create` records its incarnation clean, and a crash keeps it clean at the new generation for
a WAL with the empty history (`walDiskAt_crash_clean_named_keep`). Not `walFilesR` in general: a WAL `Save`d to may be
torn at a later boot. -/
def walFilesRC (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI a.dir i d ∗ WalFs.walNamed a.dir i ∗
    WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ∗
    ⌜walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0⌝ ∗ WalFs.walCleanI a.dir i)

/-- A clean incarnation is never torn: `walFilesRC` gives `walFilesR`. -/
theorem walFilesRC_walFilesR (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) :
    walFilesRC a id cid σ Hs ⊢ walFilesR a id cid σ Hs := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walFilesRC walFilesR
  iintro ⟨%i, %d, Hd, Hn, Hu, Hc, %hf, #Hcl⟩
  iexists i, d
  iframe Hd Hn Hu Hc
  isplitr
  · ipureintro; exact hf
  iapply WalFs.walCleanI_not_torn $$ Hcl

namespace Robust

/-- (#92 D22 part 3, item 6) **The generation's pre-crash history of the WAL directory holds at most a lone snapshot
record** (persistent): what area D's files carry (`walRepC`'s `[]` arm 2), for `tornLawF.law`'s `walPreH a.dir H0` and
`snapLone H0` premises. A repeated crash of area D carries it (`walFilesK_nil_crash_pre`); a pending birth's crash at the
kept prefix `[]` makes it (`walHistH_preH_crash`). -/
def walPreLone (a : WalA GF) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ H0, WalFs.walPreH a.dir H0 ∗ ⌜snapLone H0⌝)

instance walPreLone_persistent (a : WalA GF) : Persistent (walPreLone a) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walPreLone; infer_instance

instance walPreLone_timeless (a : WalA GF) : Timeless (walPreLone a) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walPreLone; infer_instance

/-- (#92 D22 part 3, item 6, A1) **The fresh store's fact of the generation's pre-crash history**: the element for the
WAL directory is a lone snapshot at most (`walPreLone`), or no WAL was there at the generation's start
(`walPreNew`, so every element is `[]`). Either way an old generation's start entry for the directory is a lone
snapshot at most (`walPreOk_old`, `robust/WalStoreCrash.lean`), what a crash of a WAL born this generation needs (`walRepR_born_crash`). -/
def walPreOk (a : WalA GF) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(walPreLone a ∨ WalFs.walPreNew a.dir)

instance walPreOk_persistent (a : WalA GF) : Persistent (walPreOk a) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walPreOk; infer_instance

instance walPreOk_timeless (a : WalA GF) : Timeless (walPreOk a) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walPreOk; infer_instance

theorem walPreOk_of_lone (a : WalA GF) : walPreLone a ⊢ walPreOk a := by
  unfold walPreOk; iintro H; ileft; iexact H

/-- (#92 D22 part 3, item 6, A1) An old generation's start entry for the directory, under `walPreOk`, is a lone
snapshot at most. -/
theorem walPreOk_old (a : WalA GF) (H1 : List (WalOpG WalEnt)) :
    walPreOk a ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(WalFs.walPreStartIn a.dir H1 -∗ WalFs.walPreH a.dir H1 -∗ ⌜snapLone H1⌝)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walPreOk walPreLone
  iintro (⟨%H0, #Hp0, %hH0⟩ | #Hnew) #Hst #Hp1
  · icases WalFs.walPreH_agree a.dir H1 H0 $$ Hp1 Hp0 with %e
    ipureintro; rw [e]; exact hH0
  · iexfalso; iapply WalFs.walPreNew_startIn a.dir H1 $$ Hnew Hst

/-- (#92 D22 part 3, item 6, A1 step 5) **`walPreOk` crosses a crash**, from the WAL's fragment at the crash, whose
history (if any) is a lone snapshot at most: the WAL absent or dropped gives `walPreNew` at the new generation; kept,
the new element is its history, `[]`, or the old generation's start entry, lone by `walPreOk_old`. -/
theorem walPreOk_crash (a : WalA GF) (W' : WalFs.WalGS GF) (i : Nat) (o : Option WalDur)
    (ho : ∀ d, o = some d → snapLone d.H) :
    (letI := a.ext; letI := a.semOk; letI := a.has
     iprop(WalFs.walCrashWal a.W W' ∗ WalFs.walDirIsI (W := a.W) a.dir i o)) ∗ walPreOk a ⊢
      (letI := a.ext; letI := a.semOk; letI := a.has
       iprop(WalFs.walCrashWal a.W W' ∗ WalFs.walDirIsI (W := a.W) a.dir i o)) ∗ walPreOk { a with W := W' } := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨⟨Hcs, Hd⟩, #Hpo⟩
  icases WalFs.walDirIs_crash_preS a.W W' a.dir i o $$ Hcs Hd with
    ⟨Hcs, Hd, (#Hnew | ⟨%d, %H0, %hod, #Hh, Ho⟩)⟩
  · iframe Hcs Hd
    unfold walPreOk; iright; iexact Hnew
  ihave %hH0 : ⌜snapLone H0⌝ $$ [Ho]
  · icases Ho with (%he | ⟨#Hold, #Hst⟩)
    · ipureintro
      rcases he with rfl | rfl
      · exact ho d hod
      · exact snapLone_nil
    · icases walPreOk_old a H0 $$ Hpo Hst Hold with %h2
      ipureintro; exact h2
  iframe Hcs Hd
  unfold walPreOk walPreLone; ileft
  iexists H0; iframe Hh; ipureintro; exact hH0

/-- `walPreOk_crash` at a WAL of the durable state `d` (`walDiskAtI`). -/
theorem walPreOk_crashD (a : WalA GF) (W' : WalFs.WalGS GF) (i : Nat) (d : WalDur) (hd : snapLone d.H) :
    (letI := a.ext; letI := a.semOk; letI := a.has
     iprop(WalFs.walCrashWal a.W W' ∗ WalFs.walDiskAtI (W := a.W) a.dir i d)) ∗ walPreOk a ⊢
      (letI := a.ext; letI := a.semOk; letI := a.has
       iprop(WalFs.walCrashWal a.W W' ∗ WalFs.walDiskAtI (W := a.W) a.dir i d)) ∗ walPreOk { a with W := W' } := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨⟨Hcs, Hd⟩, #Hpo⟩
  iunfold WalFs.walDiskAtI at Hd
  icases walPreOk_crash a W' i (some d) (fun d' h => by cases h; exact hd) $$ [Hcs Hd] with ⟨⟨Hcs, Hd⟩, #Hpo'⟩
  · iframe Hcs Hd Hpo
  iframe Hcs Hpo'
  iunfold WalFs.walDiskAtI; iexact Hd

/-- (#92 D22 part 3, item 6, A1) `walPreLone` at the new generation from its start entry `H1` for the directory: lone,
or the old generation's start entry (lone by `walPreOk_old`). -/
theorem walPreLone_of_entry (a : WalA GF) (W' : WalFs.WalGS GF) (H1 : List (WalOpG WalEnt)) :
    (letI := a.ext; letI := a.semOk; letI := a.has
     iprop(WalFs.walPreH (W := W') a.dir H1 ∗
      (⌜snapLone H1⌝ ∨ (WalFs.walPreH (W := a.W) a.dir H1 ∗ WalFs.walPreStartIn (W := a.W) a.dir H1)))) ∗
      walPreOk a ⊢ walPreLone { a with W := W' } := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨⟨#Hp1, Ho⟩, #Hpo⟩
  ihave %hH1 : ⌜snapLone H1⌝ $$ [Ho]
  · icases Ho with (%h1 | ⟨#Hold, #Hst⟩)
    · ipureintro; exact h1
    · iapply walPreOk_old a H1 $$ Hpo Hst Hold
  unfold walPreLone
  iexists H1; iframe Hp1; ipureintro; exact hH1

/-- `walPreLone_of_entry` as `walPreOk`. -/
theorem walPreOk_of_entry (a : WalA GF) (W' : WalFs.WalGS GF) (H1 : List (WalOpG WalEnt)) :
    (letI := a.ext; letI := a.semOk; letI := a.has
     iprop(WalFs.walPreH (W := W') a.dir H1 ∗
      (⌜snapLone H1⌝ ∨ (WalFs.walPreH (W := a.W) a.dir H1 ∗ WalFs.walPreStartIn (W := a.W) a.dir H1)))) ∗
      walPreOk a ⊢ walPreOk { a with W := W' } := by
  iintro H
  iapply walPreOk_of_lone
  iapply walPreLone_of_entry a W' H1 $$ H

end Robust

/-- **The WAL area `a`, whose WAL directory is `dir`, holding a blank WAL** (case (B)): `walAreaFreshA`'s facts and
resources but `walAbsent`, with half of the root's call permission, and the files of a closed WAL whose history is
`Create`'s (`[]`: no `Save`, no `SaveSnapshot`, no drop record), nothing purged and its incarnation clean
(`walFilesRC` at `walFresh`; `hNT`, 2026-12-05: was `walFilesR`'s never-torn wand, which the token gives,
`walFilesRC_walFilesR`), any member and cluster in its metadata; and the generation's crash token (`walCrashTok`, which
`bootOk`'s new WAL carries, T1); (#92 D22 part 3, item 6, A1, 2026-12-11) the generation's start fact of the WAL
directory (`Robust.walPreOk`). (C-I3's `walAreaUnsaved` restated over the history, as its docstring asks, and
narrowed to what a crash inside `NewServer` leaves: a torn first `Save` is not in it.) -/
def walAreaBlankA (a : WalA GF) (dir : GoString) : IProp GF :=
  iprop(⌜a.dir = dir ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable a.r ∗
      Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaRes a.jr ∗
      Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ WalFs.walCrashTok)) ∗
    (∃ (id cid : w64), walFilesRC a id cid walFresh []) ∗ Robust.walPreOk a)

/-- **The WAL area `a`, whose WAL directory is `dir`, holding a blank WAL whose name may not be durable** (case (C);
B4 S17, 2026-12-04, Frans 2026-12-04, Upamanyu #50 7416967665, conditional; `notes/etcd-crash-b4-trusted.md` §2.1): `walAreaBlankA`'s
text with `walFilesRC`'s parts but `WalFs.walNamed a.dir i` (`hNT`, 2026-12-05: the clean token in place of the wand), and
(#92 D22 part 3, item 6, A1, 2026-12-11) the generation's start fact `Robust.walPreOk`. What a crash in `wal.Create`'s window between its rename
and the parent's fsync leaves (AbsDisk's `walCrash` keeps `named = false`), and `Create`'s error-after-rename arm
(`cleanupWAL`): the WAL may be at `dir`, or moved aside, so `wal.Exist` may answer either way. -/
def walAreaUnnamedA (a : WalA GF) (dir : GoString) : IProp GF :=
  iprop(⌜a.dir = dir ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable a.r ∗
      Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaRes a.jr ∗
      Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ WalFs.walCrashTok)) ∗
    (∃ (id cid : w64),
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI a.dir i d ∗
        WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ∗
        ⌜walFilesFactsC id cid walFresh [] d ∧ d.cut = 0 ∧ d.pur = 0⌝ ∗ WalFs.walCleanI a.dir i))) ∗
    Robust.walPreOk a)

/-- **A blank WAL's files without their disk fragment** (B4 S4, 2026-12-04): `walFilesRC` (`hNT`, 2026-12-05; was
`walFilesR`) but `walDiskAtI a.dir i d`,
which a first start's keep slot holds (`walNoSaveF`) from its allocation on; `d` is the files' durable state at the
allocation, through its facts only. -/
def walFilesRK (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (i : Nat) (d : WalDur), WalFs.walNamed a.dir i ∗
    WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ∗
    ⌜walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0⌝ ∗ WalFs.walCleanI a.dir i)

/-- **`walFilesRC` is `walFilesRK` and the disk fragment** (B4 S4; `hNT`, 2026-12-05: of `walFilesRC`, the clean token
on both sides), at the same incarnation and durable state. -/
theorem walFilesRC_splitK (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) :
    walFilesRC a id cid σ Hs ⊢ walFilesRK a id cid σ Hs ∗
      ∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI (W := a.W) a.dir i d ∗ WalFs.walNamed (W := a.W) a.dir i ∗
        WalFs.walCleanI (W := a.W) a.dir i ∗ ⌜walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0⌝ := by
  unfold walFilesRC walFilesRK
  iintro ⟨%i, %d, Hd, #Hn, Hu, Hc, %hf, #Ht⟩
  isplitr [Hd]
  · iexists i, d
    iframe Hn Hu Hc Ht
    ipureintro; exact hf
  · iexists i, d
    iframe Hd Hn Ht
    ipureintro; exact hf

/-- **The WAL area holding a blank WAL, without its crash token and disk fragment** (B4 S3,
`notes/etcd-crash-b4-trusted.md` §2.2; B4 S4, 2026-12-04: without the WAL directory's disk fragment, `walFilesRK`):
`walAreaBlankA`'s body at some area but `WalFs.walCrashTok` and `walDiskAtI`, which a run over the keep slot finds in
the slot (`srvWalKeep`, `walNoSaveF`; as `walAreaFreshK` of `walAreaFreshA`). -/
def walAreaBlankK (dir : GoString) : IProp GF :=
  iprop(∃ a : WalA GF, ⌜a.dir = dir ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable a.r ∗
      Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaRes a.jr ∗
      Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half)) ∗
    ∃ (id cid : w64), walFilesRK a id cid walFresh [])

/-- **The WAL area holding a blank WAL whose name may not be durable, without its crash token and disk fragment** (B4
S17, 2026-12-04, WN-1 Q4): `walAreaBlankK` with `walFilesRK`'s parts but `walNamed` (as `walAreaUnnamedA` is
`walAreaBlankA`'s), the keep slot's form of case (C). -/
def walAreaUnnamedK (dir : GoString) : IProp GF :=
  iprop(∃ a : WalA GF, ⌜a.dir = dir ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable a.r ∗
      Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaRes a.jr ∗
      Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half)) ∗
    ∃ (id cid : w64),
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(∃ (i : Nat) (d : WalDur), WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ∗
        ⌜walFilesFactsC id cid walFresh [] d ∧ d.cut = 0 ∧ d.pur = 0⌝ ∗ WalFs.walCleanI a.dir i)))

/-- (hNS H7 (p), 2026-12-09, coordinator-E #84 7542353326) **`walAreaBlankK` at the WAL area `a`** (its body, the
area named: `bootstrapContractK`'s pre is at the witness's area, `wal.bootResLeftKA`). -/
def walAreaBlankAK (a : WalA GF) (dir : GoString) : IProp GF :=
  iprop(⌜a.dir = dir ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable a.r ∗
      Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaRes a.jr ∗
      Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half)) ∗
    ∃ (id cid : w64), walFilesRK a id cid walFresh [])

/-- `walAreaBlankK` is `walAreaBlankAK` at some area (hNS H7 (p)). -/
theorem walAreaBlankK_iffAK (dir : GoString) :
    walAreaBlankK (GF := GF) dir ⊣⊢ ∃ a : WalA GF, walAreaBlankAK a dir := by
  unfold walAreaBlankK walAreaBlankAK
  constructor <;> iintro H <;> iexact H

/-- (hNS H7 (p)) **`walAreaUnnamedK` at the WAL area `a`**. -/
def walAreaUnnamedAK (a : WalA GF) (dir : GoString) : IProp GF :=
  iprop(⌜a.dir = dir ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable a.r ∗
      Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaRes a.jr ∗
      Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half)) ∗
    ∃ (id cid : w64),
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(∃ (i : Nat) (d : WalDur), WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ∗
        ⌜walFilesFactsC id cid walFresh [] d ∧ d.cut = 0 ∧ d.pur = 0⌝ ∗ WalFs.walCleanI a.dir i)))

/-- `walAreaUnnamedK` is `walAreaUnnamedAK` at some area (hNS H7 (p)). -/
theorem walAreaUnnamedK_iffAK (dir : GoString) :
    walAreaUnnamedK (GF := GF) dir ⊣⊢ ∃ a : WalA GF, walAreaUnnamedAK a dir := by
  unfold walAreaUnnamedK walAreaUnnamedAK
  constructor <;> iintro H <;> iexact H

/-- **The data directory `d` with a first start's leftovers, at instances and roots of its own** (B4 S3,
`notes/etcd-crash-b4-trusted.md` §2.2): `dataAreaFresh` with `dataLeft h blank` in place of "no name" (the keep
slot's form, `wal.bootResLeftK`, as `dataAreaFresh` is `wal.bootResK`'s). -/
def dataAreaLeft (d : GoString) (blank : Bool) : IProp GF :=
  iprop(∃ (S : ExtSemantics Fs.fsExt) (ok : Fs.FsSemOk (S := S)) (has : HasExt Fs.fsExt) (R : Fs.Roots)
      (j : Fs.Ino) (h : Fs.NamesH),
    ⌜cleanAbsPath d ∧ d.length < 4096⌝ ∗
    (letI := S; letI := ok; letI := has
     iprop(Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osAboveInv ∗ Fs.osPathS R d (DFrac.own 1) j ∗
      Fs.osCallPerm (Fs.callKey R d) 1 ∗ Fs.osNames j (.except []) (DFrac.own 1) h ∗ dataLeft h blank)))

/-- A fresh data directory has no leftovers. -/
theorem dataAreaFresh_left (d : GoString) : dataAreaFresh (GF := GF) d ⊢ dataAreaLeft d false := by
  unfold dataAreaFresh dataAreaLeft
  iintro ⟨%S, %ok, %has, %R, %j, %h, %hp, Hd⟩
  iexists S, ok, has, R, j, h
  isplitr [Hd]
  · ipureintro; exact ⟨hp.1, hp.2.1⟩
  letI := S; letI := ok; letI := has
  icases Hd with ⟨Hinv, Hsh, Hab, Hp, Hc, Hn⟩
  iframe Hinv Hsh Hab Hp Hc Hn
  iapply dataLeft_empty h hp.2.2

/-- **The data directory `d` with a first start's leftovers, at the WAL area `a`'s instances and roots**:
`memberAreasFresh`'s data part (a root `(d, jd)` of `a.R` other than the WAL area's root, the invariants, the spine
and the whole call permission of `d`'s root, the whole claim on `d`'s names) with `dataLeft` in place of "no name". -/
def dataAreaLeftA (a : WalA GF) (d : GoString) (blank : Bool) : IProp GF :=
  iprop(∃ (jd : Fs.Ino) (h : Fs.NamesH),
    ⌜(d, jd) ∈ a.R ∧ d ≠ a.r ∧ cleanAbsPath d ∧ d.length < 4096⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has
     iprop(Fs.osInv ∗ Fs.osSharedInv a.R ∗ Fs.osAboveInv ∗ Fs.osPathS a.R d (DFrac.own 1) jd ∗
      Fs.osCallPerm (Fs.callKey a.R d) 1 ∗ Fs.osNames jd (.except []) (DFrac.own 1) h ∗ dataLeft h blank)))

/-- **A member's areas after crashes inside earlier first starts** (B4 S1): at one WAL area `a` (as
`memberAreasFresh`), (A) the WAL area fresh (`walAreaFreshA`, a `wal.tmp` leftover admitted) and the data directory
with leftovers from before `wal.Create`, or (B) the WAL area holding a blank WAL and the data directory with any
leftovers of a first start (`db` any database), or (C) (B4 S17, 2026-12-04) the WAL area holding a blank WAL whose
name may not be durable (`walAreaUnnamedA`) and the data directory with leftovers from before `wal.Create`. -/
def memberAreasLeft (d : GoString) : IProp GF :=
  iprop(∃ a : WalA GF,
    (walAreaFreshA a (srvWalDirOf d) ∗ dataAreaLeftA a d false) ∨
    (walAreaBlankA a (srvWalDirOf d) ∗ dataAreaLeftA a d true) ∨
    (walAreaUnnamedA a (srvWalDirOf d) ∗ dataAreaLeftA a d false))

/-- **What a first start's `bootstrap` may find, widened to a first start's leftovers** (B4 S1; the proposed
precondition of `bootstrap.wp_proof_dist` in place of `wal.bootRes`, `notes/etcd-crash-b4-trusted.md`): the dedicated
WAL directory the member's, and the member's areas with leftovers (`memberAreasLeft`). `wal.bootRes cfg` is an
instance (`wal.bootRes_bootResLeftD`). -/
def wal.bootResLeftD (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : IProp GF :=
  iprop(⌜cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗ memberAreasLeft cfg.DataDir')

/-- **The fresh areas are leftovers** (case (A) with no name). -/
theorem memberAreasFresh_left (d : GoString) : memberAreasFresh (GF := GF) d ⊢ memberAreasLeft d := by
  unfold memberAreasFresh memberAreasLeft
  iintro ⟨%a, Hw, %jd, %h, %hp, Hd⟩
  iexists a
  ileft
  iframe Hw
  unfold dataAreaLeftA
  iexists jd, h
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  isplitr [Hd]
  · ipureintro; exact ⟨h1, h2, h3, h4⟩
  letI := a.ext; letI := a.semOk; letI := a.has
  icases Hd with ⟨Hinv, Hsh, Hab, Hp, Hc, Hn⟩
  iframe Hinv Hsh Hab Hp Hc Hn
  iapply dataLeft_empty h h5

/-- **The widening only weakens the precondition**: `wal.bootRes cfg ⊢ wal.bootResLeftD cfg`. -/
theorem wal.bootRes_bootResLeftD [go.Semantics] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    wal.bootRes (GF := GF) cfg ⊢ wal.bootResLeftD cfg := by
  refine (wal.bootRes_iff cfg).1.trans ?_
  iintro ⟨%hw, Ha⟩
  unfold wal.bootResLeftD
  isplitr
  · ipureintro; exact hw
  iapply memberAreasFresh_left $$ Ha

namespace bkImage

/-- (hF0e, #84 7467838421 T1; hNS H3, 2026-12-07: moved down here from dist/crash's `BackendKeep.lean`, beside `dbLeft`, for the first-start contract's law (O3)) **`CreateMetaBucket`'s data, or none**: what a first start's backend commits from its
open to `wal.Create`'s success (`bootstrap.go:103`→`:233`; the pre-commit hook writes nothing at index 0, defrag is
off). -/
def bkPreImage (D : backend.Data) : Prop :=
  D = ∅ ∨ D = (∅ : backend.Data).insert go_etcd_io.etcd.server.v3.storage.schema.metaName ∅

end bkImage

end defs

end EtcdGrove
end Perennial
