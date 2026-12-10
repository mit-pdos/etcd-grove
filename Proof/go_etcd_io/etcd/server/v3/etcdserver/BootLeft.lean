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

(F12 (D1), 2026-12-10) And (D): a WAL with a torn first `Save` (the raft loop's, after `NewServer` returned), its
durable history `[]` but not known clean (`walAreaTornA`), beside any data leftovers.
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
the next generation's claim, whose history is its boot entries alone). (#85, 2026-12-10, coordinator-E #85 7589083034)
Likewise no name outside `snap.snapDirNames` that any such state names is longer than 255 bytes (what
`snap.snapDirOwn` asks of a found snapshot directory): a first start names only `.touch` and `db` there
(`snap/db.go:40`'s `tmp*` only after `NewServer`), and ext4 refuses a longer name (`TestNoIoErrNameTooLong`). Its
producers' claims are settled (`snapLeft0_left`, `snapLeft_len_of_settled`). (#85, 2026-12-10, coordinator-E #85
7590110267 (1)) And every snapshot index's name `snap.snapDBName i` is free in every such state (what `snapFreeAll`
asks): index files are made only by `SaveDBFrom` (`snap/db.go:39`, from `rafthttp/http.go:279`), after `NewServer`
(`snapLeft_idx_of_settled`). -/
def snapLeft (js : Fs.Ino) (hs : Fs.NamesH) (blank : Bool) : IProp GF :=
  iprop(⌜namesIn hs [go!".touch", go!"db"]⌝ ∗ touchLeft hs ∗
    (⌜hs.cur !! go!"db" = none⌝ ∨ ∃ i, ⌜hs.cur !! go!"db" = some (.file i)⌝ ∗ dbLeft i blank) ∗
    ⌜∀ (b : GoString) (K : Nat → Prop) (J' : Fs.Ino), (Fs.NameSet.except snap.snapDirNames).Mem b →
      hs.valAfter js K b ≠ some (.dir J')⌝ ∗
    ⌜∀ (b : GoString) (K : Nat → Prop), (Fs.NameSet.except snap.snapDirNames).Mem b →
      hs.valAfter js K b ≠ none → b.length ≤ 255⌝ ∗
    ⌜∀ (i : w64) (K : Nat → Prop), hs.valAfter js K (snap.snapDBName i) = none⌝)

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

/-- **The WAL area `a`, whose WAL directory is `dir`, holding a blank WAL** (case (B)): `walAreaFreshA`'s facts and
resources but `walAbsent`, with half of the root's call permission, and the files of a closed WAL whose history is
`Create`'s (`[]`: no `Save`, no `SaveSnapshot`, no drop record), nothing purged and its incarnation clean
(`walFilesRC` at `walFresh`; `hNT`, 2026-12-05: was `walFilesR`'s never-torn wand, which the token gives,
`walFilesRC_walFilesR`), any member and cluster in its metadata; and the generation's crash token (`walCrashTok`, which
`bootOk`'s new WAL carries, T1). (C-I3's `walAreaUnsaved` restated over the history, as its docstring asks, and
narrowed to what a crash inside `NewServer` leaves: a torn first `Save` is not in it.) -/
def walAreaBlankA (a : WalA GF) (dir : GoString) : IProp GF :=
  iprop(⌜a.dir = dir ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable a.r ∗
      Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaRes a.jr ∗
      Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ WalFs.walCrashTok)) ∗
    ∃ (id cid : w64), walFilesRC a id cid walFresh [])

/-- **The WAL area `a`, whose WAL directory is `dir`, holding a blank WAL whose name may not be durable** (case (C);
B4 S17, 2026-12-04, Frans 2026-12-04, Upamanyu #50 7416967665, conditional; `notes/etcd-crash-b4-trusted.md` §2.1): `walAreaBlankA`'s
text with `walFilesRC`'s parts but `WalFs.walNamed a.dir i` (`hNT`, 2026-12-05: the clean token in place of the wand). What a crash in `wal.Create`'s window between its rename
and the parent's fsync leaves (AbsDisk's `walCrash` keeps `named = false`), and `Create`'s error-after-rename arm
(`cleanupWAL`): the WAL may be at `dir`, or moved aside, so `wal.Exist` may answer either way. -/
def walAreaUnnamedA (a : WalA GF) (dir : GoString) : IProp GF :=
  iprop(⌜a.dir = dir ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable a.r ∗
      Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaRes a.jr ∗
      Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ WalFs.walCrashTok)) ∗
    ∃ (id cid : w64),
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI a.dir i d ∗
        WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ∗
        ⌜walFilesFactsC id cid walFresh [] d ∧ d.cut = 0 ∧ d.pur = 0⌝ ∗ WalFs.walCleanI a.dir i)))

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

/-- (F12 (D1), 2026-12-10, coordinator-E #84 7580423727; ledger "F12 (D1) step 4 of the plan") **The WAL area `a`,
whose WAL directory is `dir`, holding the named blank WAL whose files may hold a torn first `Save`** (case (D)):
`walAreaBlankA`'s text with the files `walFilesRT` (named, history `[]`, nothing purged, **no** clean token
`walCleanI`) in place of `walFilesRC`. What a crash of the raft loop's first `Save` leaves when the `Save` wrote its
frames after `wal.Create`'s fsync and did not sync them: the durable history is `Create`'s, `[]`, and the tail may hold
any per-byte mix of the frames' bytes and zeros (`walCrashWal`, `walDiskAt_crash`; the robust store's twin is area D,
`Robust.walAreaTornAK`).

Go at fork `94728676f` over such an image: `wal.Unsaved` answers `true` at a torn (`io.ErrUnexpectedEOF`) tail, and
`bootstrap` discards the WAL as in case (B); otherwise (a hard decoder stop: a `proto` error or a CRC mismatch,
`TestTornFirstSaveMidSector`, `nonissues/etcd-wal-torn-tail-mid-sector.md`; or a `Type`-0 record from a torn type
byte, WT-1, `nonissues/etcd-wal-torn-type-byte-unbootable.md`) it keeps the WAL, `bootstrapBackend(haveWAL = true)`'s
`recoverSnapshot` may return the error, and else `openWALFromSnapshot`'s `ReadAll` fails with an error that is not
`io.ErrUnexpectedEOF` (`WAL.ReadAll.spec` at the witness `walDecStopI`), so there is no `Repair` and the member
`Fatal`s: no restart at commit 0 over the leftover backend. The first-start path at (D) thus ends **before
`catchUpWithBackend`**. A per-byte mix that decodes as a CRC-valid state, snapshot or snap-drop record (which would
make `Unsaved` answer `(false, nil)` and `ReadAll` succeed) is excluded with no premise by W1: an accepted frame is
either as of the sync (length word `0`, rejected) or every covered byte is the intended one (`tail_frame_matchB`,
`TailCrashPure.lean`, via `tail_decodeB`, `TailCrash`, `crashGood_exists`, `CrashPure.lean`, and `walCrash_pure`);
the type byte W1 leaves uncovered on purpose is WT-1's case, which Go `Fatal`s. -/
def walAreaTornA (a : WalA GF) (dir : GoString) : IProp GF :=
  iprop(⌜a.dir = dir ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable a.r ∗
      Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaRes a.jr ∗
      Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ WalFs.walCrashTok)) ∗
    ∃ (id cid : w64), walFilesRT a id cid walFresh [])

/-- **A clean blank WAL may be torn**: case (B)'s area is case (D)'s (`walFilesRC` less its clean token). -/
theorem walAreaBlankA_tornA (a : WalA GF) (dir : GoString) : walAreaBlankA a dir ⊢ walAreaTornA a dir := by
  unfold walAreaBlankA walAreaTornA walFilesRC walFilesRT
  iintro ⟨%hp, Hr, %id, %cid, %i, %d, Hd, Hn, Hu, Hc, %hf, -⟩
  isplitr [Hr Hd Hn Hu Hc]
  · ipureintro; exact hp
  iframe Hr
  iexists id, cid, i, d
  iframe Hd Hn Hu Hc
  ipureintro; exact hf

/-! ### (D)'s data side: a well-formed database (F12 (D1) dfix, 2026-12-10, coordinator-E #84 7594476060)

d4's text (`i85-bootdist-d` @ `1fcef41835`, `BootLeftDWF.lean`; ledger "F12 (D1) dfix (a)"), names kept. Go's `haveWAL`
path at (D) reads the backend (`bootstrap.go:308` `bootstrapBackend(cfg, true)`): it opens the database and reads its
meta keys (`:326` `ci.ConsistentIndex()`, `schema/cindex.go:39-51`: `binary.BigEndian.Uint64` panics on a value shorter
than 8 bytes, `TestDfixMalformedCIPanics`), then checks them against the WAL (`recoverSnapshot`).
`bootstrapBackend.specRestartAt` asks of the backend exactly: its name holding a database `D` (`backend.fileHolds`),
`D`'s meta keys well formed at `m0` (`metaIs D m0`), and the stored pair `0` or committed
(`⌜m0.1 = 0⌝ ∨ □ srvCIPair cl m0.1 m0.2`). Its other reads (the `confState`, the buckets `Validate` and
`recoverSnapshot` decode) ask nothing more of `D`.

* `bootLeft.dbWF cl D`: `D`'s meta keys well formed at a stored index `i` and its stored term, the pair `0` or committed;
* `bootLeft.dbLeftD cl i`: the file of inode `i` at `member/snap/db` a durable database holding such a `D` (no
  interrupted `init`: at (D) `NewServer`'s `bbolt.Open` finished `init`, with its `fsync`, before the raft loop's first
  `Save`; item 5's window, E #84 7593617885, loses `db`'s name, not the init);
* `snapLeftP`, `memberLeftP`, `dataLeftP`, `dataAreaLeftAP P a d`: `snapLeft`, `memberLeft`, `dataLeft`,
  `dataAreaLeftA` at `blank = true` with `dbLeft i true` replaced by any `P i` (the member and snapshot directories
  present: at `blank = true` their absent arms are `False`; an absent `db` stays, `snapLeftP`'s first arm);
  `dataAreaLeftAD a d cl := dataAreaLeftAP (dbLeftD cl) a d`. `dataAreaLeftAP_left`: at a `P` below `dbLeft … true` it is
  `dataAreaLeftA a d true`. `snapLeftP` also carries #85's two facts of `snapLeft` (coordinator-E #85 7589083034,
  7590110267: names outside `snap.snapDirNames` at most 255 bytes, every `snap.snapDBName i` free), which
  `snapLeftP_left` forgets here.
* `dbSideFP`, `dataMemFP`: d4's pipeline states over `P` (the backend's name `sd/db`; the data directory after
  `TouchDirAll(d/member)`). -/

/-- **A well-formed backend database** (F12 (D1) dfix): its meta keys well formed at a stored index `i` and its stored
term (`metaIs`: each of `consistent_index` and `term` absent or an 8-byte big-endian value, what
`schema.UnsafeReadConsistentIndex` reads without panicking), the pair `0` or a committed entry's (`srvCIPair`). -/
def bootLeft.dbWF (cl : Cluster) (D : backend.Data) : IProp GF :=
  iprop(∃ i : w64, ⌜metaIs D (i, metaTermOf D)⌝ ∗ (⌜i = W64 0⌝ ∨ srvCIPair cl i (metaTermOf D)))

/-- The empty database is well formed (no meta keys: the pair `(0, 0)`). -/
theorem bootLeft.dbWF_empty (cl : Cluster) : ⊢ bootLeft.dbWF (GF := GF) cl ∅ := by
  unfold bootLeft.dbWF
  iexists W64 0
  isplitr
  · ipureintro
    have h0 : ∀ n k, backend.dget (∅ : backend.Data) n k = none := fun _ _ => rfl
    have ht : metaTermOf (∅ : backend.Data) = W64 0 := by unfold metaTermOf; rw [h0]
    rw [ht]
    exact ⟨by rw [h0]; rfl, by rw [h0]; rfl⟩
  ileft; ipureintro; rfl

section inst
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **`member/snap/db`'s file at (D)** (F12 (D1) dfix): a durable database holding well-formed data
(`bootLeft.dbWF`). -/
def bootLeft.dbLeftD (cl : Cluster) (i : Fs.Ino) : IProp GF :=
  iprop(∃ D : bbolt.Data, bbolt.fileHoldsMDur i D ∗ bootLeft.dbWF cl D)

/-- `snapLeft js hs true` with `db`'s file `P`. -/
def bootLeft.snapLeftP (P : Fs.Ino → IProp GF) (js : Fs.Ino) (hs : Fs.NamesH) : IProp GF :=
  iprop(⌜namesIn hs [go!".touch", go!"db"]⌝ ∗ touchLeft hs ∗
    (⌜hs.cur !! go!"db" = none⌝ ∨ ∃ i, ⌜hs.cur !! go!"db" = some (.file i)⌝ ∗ P i) ∗
    ⌜∀ (b : GoString) (K : Nat → Prop) (J' : Fs.Ino), (Fs.NameSet.except snap.snapDirNames).Mem b →
      hs.valAfter js K b ≠ some (.dir J')⌝ ∗
    ⌜∀ (b : GoString) (K : Nat → Prop), (Fs.NameSet.except snap.snapDirNames).Mem b →
      hs.valAfter js K b ≠ none → b.length ≤ 255⌝ ∗
    ⌜∀ (i : w64) (K : Nat → Prop), hs.valAfter js K (snap.snapDBName i) = none⌝)

/-- `memberLeft hm true` with `db`'s file `P` (`member/snap` present). -/
def bootLeft.memberLeftP (P : Fs.Ino → IProp GF) (hm : Fs.NamesH) : IProp GF :=
  iprop(⌜namesIn hm [go!".touch", go!"snap"]⌝ ∗ touchLeft hm ∗
    ∃ (js : Fs.Ino) (hs : Fs.NamesH), ⌜hm.cur !! go!"snap" = some (.dir js)⌝ ∗
      Fs.osNames js (.except []) (DFrac.own 1) hs ∗ bootLeft.snapLeftP P js hs)

/-- `dataLeft h true` with `db`'s file `P` (`member` present). -/
def bootLeft.dataLeftP (P : Fs.Ino → IProp GF) (h : Fs.NamesH) : IProp GF :=
  iprop(⌜namesIn h [go!".touch", go!"member"]⌝ ∗ touchLeft h ∗
    ∃ (jm : Fs.Ino) (hm : Fs.NamesH), ⌜h.cur !! go!"member" = some (.dir jm)⌝ ∗
      Fs.osNames jm (.except []) (DFrac.own 1) hm ∗ bootLeft.memberLeftP P hm)

theorem bootLeft.snapLeftP_left (P : Fs.Ino → IProp GF) (hP : ∀ i, P i ⊢ dbLeft i true) (js : Fs.Ino)
    (hs : Fs.NamesH) : bootLeft.snapLeftP P js hs ⊢ snapLeft js hs true := by
  unfold bootLeft.snapLeftP snapLeft
  iintro ⟨%h1, Ht, Hdb, %h2, %h3, %h4⟩
  iframe Ht
  isplitr [Hdb]
  · ipureintro; exact h1
  isplitl [Hdb]
  · icases Hdb with (%hn | ⟨%i, %hi, Hi⟩)
    · ileft; ipureintro; exact hn
    · iright; iexists i
      isplitr
      · ipureintro; exact hi
      iapply hP i $$ Hi
  ipureintro; first | exact ⟨h2, h3, h4⟩ | exact h2

theorem bootLeft.memberLeftP_left (P : Fs.Ino → IProp GF) (hP : ∀ i, P i ⊢ dbLeft i true) (hm : Fs.NamesH) :
    bootLeft.memberLeftP P hm ⊢ memberLeft hm true := by
  unfold bootLeft.memberLeftP memberLeft
  iintro ⟨%h1, Ht, %js, %hs, %hj, Hn, Hs⟩
  iframe Ht
  isplitr [Hn Hs]
  · ipureintro; exact h1
  iright
  iexists js, hs
  iframe Hn
  isplitr
  · ipureintro; exact hj
  iapply bootLeft.snapLeftP_left P hP $$ Hs

theorem bootLeft.dataLeftP_left (P : Fs.Ino → IProp GF) (hP : ∀ i, P i ⊢ dbLeft i true) (h : Fs.NamesH) :
    bootLeft.dataLeftP P h ⊢ dataLeft h true := by
  unfold bootLeft.dataLeftP dataLeft
  iintro ⟨%h1, Ht, %jm, %hm, %hj, Hn, Hm⟩
  iframe Ht
  isplitr [Hn Hm]
  · ipureintro; exact h1
  iright
  iexists jm, hm
  iframe Hn
  isplitr
  · ipureintro; exact hj
  iapply bootLeft.memberLeftP_left P hP $$ Hm

/-- The (D) file is a leftover of a first start after `wal.Create`. -/
theorem bootLeft.dbLeftD_left (cl : Cluster) (i : Fs.Ino) : bootLeft.dbLeftD (GF := GF) cl i ⊢ dbLeft i true := by
  unfold bootLeft.dbLeftD dbLeft
  iintro ⟨%D, Hf, -⟩
  iright; iright
  iexists D
  iframe Hf
  ipureintro; exact Or.inl rfl

/-- **The backend's name `sd/db` with `db`'s file `P`** (d4's `bootLeft.dbSideF … true`'s text). -/
def bootLeft.dbSideFP (P : Fs.Ino → IProp GF) (sd : GoString) : IProp GF :=
  iprop(∃ (R : Fs.Roots) (dq : DFrac) (j : Fs.Ino) (qc : Qp) (h : Fs.NamesH),
    Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osPathS R sd dq j ∗ Fs.osCallPerm (Fs.callKey R sd) qc ∗
    Fs.osNames j (.only [go!"db"]) (DFrac.own 1) h ∗
    (⌜h.cur !! go!"db" = none⌝ ∨ ∃ i, ⌜h.cur !! go!"db" = some (.file i)⌝ ∗ P i))

/-- **The data directory after `TouchDirAll(d/member)` with `db`'s file `P`** (d4's `bootLeft.dataMemF … true`'s
text, `member/snap` present). -/
def bootLeft.dataMemFP (P : Fs.Ino → IProp GF) (R : Fs.Roots) (r d : GoString) : IProp GF :=
  iprop(∃ (jd : Fs.Ino) (h : Fs.NamesH) (jm : Fs.Ino) (hm : Fs.NamesH),
    ⌜(d, jd) ∈ R ∧ d ≠ r ∧ cleanAbsPath d ∧ d.length < 4096 ∧ namesIn h [go!".touch", go!"member"] ∧
      h.cur !! go!"member" = some (.dir jm) ∧ namesIn hm [go!".touch", go!"snap"] ∧
      hm.cur !! go!".touch" = none⌝ ∗
    Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osAboveInv ∗ Fs.osPathS R d (DFrac.own 1) jd ∗
    Fs.osCallPerm (Fs.callKey R d) 1 ∗ Fs.osNames jd (.except []) (DFrac.own 1) h ∗ touchLeft h ∗
    Fs.osNames jm (.except []) (DFrac.own 1) hm ∗
    ∃ (js : Fs.Ino) (hs : Fs.NamesH), ⌜hm.cur !! go!"snap" = some (.dir js)⌝ ∗
      Fs.osNames js (.except []) (DFrac.own 1) hs ∗ bootLeft.snapLeftP P js hs)

end inst

/-- **The data directory `d` with (D)'s leftovers, `db`'s file `P`** (`dataAreaLeftA a d true`'s text). -/
def bootLeft.dataAreaLeftAP (P : Fs.Ino → IProp GF) (a : WalA GF) (d : GoString) : IProp GF :=
  iprop(∃ (jd : Fs.Ino) (h : Fs.NamesH),
    ⌜(d, jd) ∈ a.R ∧ d ≠ a.r ∧ cleanAbsPath d ∧ d.length < 4096⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has
     iprop(Fs.osInv ∗ Fs.osSharedInv a.R ∗ Fs.osAboveInv ∗ Fs.osPathS a.R d (DFrac.own 1) jd ∗
      Fs.osCallPerm (Fs.callKey a.R d) 1 ∗ Fs.osNames jd (.except []) (DFrac.own 1) h ∗ bootLeft.dataLeftP P h)))

/-- **The data directory `d` with (D)'s leftovers** (F12 (D1) dfix, coordinator-E #84 7594476060):
`dataAreaLeftA a d true` with `db` absent or a durable well-formed database at the cluster `cl`
(`bootLeft.dbLeftD`). -/
def bootLeft.dataAreaLeftAD (a : WalA GF) (d : GoString) (cl : Cluster) : IProp GF :=
  bootLeft.dataAreaLeftAP (letI := a.ext; letI := a.semOk; letI := a.has; bootLeft.dbLeftD cl) a d

/-- At a `P` below `dbLeft … true`, the data side is `dataAreaLeftA a d true`. -/
theorem bootLeft.dataAreaLeftAP_left (P : Fs.Ino → IProp GF) (a : WalA GF) (d : GoString)
    (hP : letI := a.ext; letI := a.semOk; letI := a.has; ∀ i, P i ⊢ dbLeft i true) :
    bootLeft.dataAreaLeftAP P a d ⊢ dataAreaLeftA a d true := by
  unfold bootLeft.dataAreaLeftAP dataAreaLeftA
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨%jd, %h, %hp, Hi, Hs, Ha, Hp, Hc, Hn, Hl⟩
  iexists jd, h
  iframe Hi Hs Ha Hp Hc Hn
  isplitr [Hl]
  · ipureintro; exact hp
  iapply bootLeft.dataLeftP_left P hP $$ Hl

/-- **(D) narrows**: `dataAreaLeftAD a d cl ⊢ dataAreaLeftA a d true`. -/
theorem bootLeft.dataAreaLeftAD_left (a : WalA GF) (d : GoString) (cl : Cluster) :
    bootLeft.dataAreaLeftAD a d cl ⊢ dataAreaLeftA a d true :=
  bootLeft.dataAreaLeftAP_left _ a d (fun i => by
    letI := a.ext; letI := a.semOk; letI := a.has; exact bootLeft.dbLeftD_left cl i)

/-- **A member's areas after crashes inside earlier first starts** (B4 S1): at one WAL area `a` (as
`memberAreasFresh`), (A) the WAL area fresh (`walAreaFreshA`, a `wal.tmp` leftover admitted) and the data directory
with leftovers from before `wal.Create`, or (B) the WAL area holding a blank WAL and the data directory with any
leftovers of a first start (`db` any database), or (C) (B4 S17, 2026-12-04) the WAL area holding a blank WAL whose
name may not be durable (`walAreaUnnamedA`) and the data directory with leftovers from before `wal.Create`, or (D)
(F12 (D1), 2026-12-10) the WAL area holding the named blank WAL whose files may hold a torn first `Save`, not known
clean (`walAreaTornA`, whose docstring gives Go's answer: `Unsaved` `true` and the discard, or an error return or
`Fatal` before `catchUpWithBackend`), and (F12 (D1) dfix, 2026-12-10, coordinator-E #84 7594476060) the data directory with a first start's
leftovers whose `db` is absent or a durable database with well-formed meta keys at the member's cluster `cl`
(`bootLeft.dataAreaLeftAD`: what `bootstrapBackend(cfg, true)` reads without panicking, `bootLeft.dbWF`). (D)'s WAL
area contains (B)'s (`walAreaBlankA_tornA`); it is kept apart because the clean token is what the proved first-start
path of (B) uses. -/
def memberAreasLeft (cl : Cluster) (d : GoString) : IProp GF :=
  iprop(∃ a : WalA GF,
    (walAreaFreshA a (srvWalDirOf d) ∗ dataAreaLeftA a d false) ∨
    (walAreaBlankA a (srvWalDirOf d) ∗ dataAreaLeftA a d true) ∨
    (walAreaUnnamedA a (srvWalDirOf d) ∗ dataAreaLeftA a d false) ∨
    (walAreaTornA a (srvWalDirOf d) ∗ bootLeft.dataAreaLeftAD a d cl))

/-- **What a first start's `bootstrap` may find, widened to a first start's leftovers** (B4 S1; the proposed
precondition of `bootstrap.wp_proof_dist` in place of `wal.bootRes`, `notes/etcd-crash-b4-trusted.md`): the dedicated
WAL directory the member's, and the member's areas with leftovers (`memberAreasLeft`, at the member's cluster `cl`,
F12 (D1) dfix: case (D)'s `db` well formed at `cl`). `wal.bootRes cfg` is an instance (`wal.bootRes_bootResLeftD`). -/
def wal.bootResLeftD (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) : IProp GF :=
  iprop(⌜cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗ memberAreasLeft cl cfg.DataDir')

/-- **The fresh areas are leftovers** (case (A) with no name). -/
theorem memberAreasFresh_left (cl : Cluster) (d : GoString) :
    memberAreasFresh (GF := GF) d ⊢ memberAreasLeft cl d := by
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
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) :
    wal.bootRes (GF := GF) cfg ⊢ wal.bootResLeftD cfg cl := by
  refine (wal.bootRes_iff cfg).1.trans ?_
  iintro ⟨%hw, Ha⟩
  unfold wal.bootResLeftD
  isplitr
  · ipureintro; exact hw
  iapply memberAreasFresh_left cl $$ Ha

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
