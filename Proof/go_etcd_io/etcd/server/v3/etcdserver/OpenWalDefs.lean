/-
(bootstrap restart S2, 2026-11-30, #34's plan) **`openWALFromSnapshot`'s vocabulary.** A restart's `bootstrap`
opens the WAL its stopped member left (`walFilesC`, `WalRecsCrash.lean`) at the newest valid snapshot record
(`recoverSnapshot`'s choice), reads it, writes the drop record the read left pending, and reads the metadata.
Lean-first; defs tier.

- `walFilesSnap a id cid σ Hs s`: the files `walFilesC a id cid σ Hs true` describes, whose newest valid
  snapshot record (`walNewestPair (walValidSnaps …)`, what `ValidSnapshotEntries` and `newestSnapshotEntry`
  pick) is `s`. It names the files' read position (`d.cut`), which `walFilesC` hides: `recoverSnapshot`'s proof
  (S1/S4) makes it from `walFilesC` and `ValidSnapshotEntries`' post (`walFilesSnap_walFilesC` goes back).
- `walAreaHeld a qp`: what the area gives a restart beside the files (`walAreaFresh`'s share at a first start):
  the area's invariants, a share of its root's path, its program part, the other half of the call permission,
  and (S5, A1) the area's pure facts (`walAreaFacts`).
- `walReopened a inj id cid w Hs s σr`: what `openWALFromSnapshot` leaves: the WAL open to append (`walOpenWFI`
  at the server's message model), its history the files' with the drop record appended
  (`walPendDrop`), synced and named, the read `σr` the one `ReadAll` makes from `s`.

The bridge to `wal.restartOk` (`WalApi.lean`), `bootstrap`'s restart contract's WAL half, is not here: it is
`wal.Reopen.specSrv.law` (`WalReopenLaw.lean`), proved in `WalReopenLawHolds.lean` (wal-hdl-room step 4,
2026-12-06): the shared handle by `walOpenWS_alloc` from the reopened handle `walOpenWFI` and the area's `a.satM`
(`walHdl`'s covered arm, no room since wal-hdl-room step 3), the history from `d'`, the read `walRead Hs = some σ`
from the files' facts (`walFilesFactsC`). See `notes/STATUS.md`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecsCrash
public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecsH
public import Proof.go_etcd_io.etcd.server.v3.storage.WalAreaFresh
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.Srv
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.AuFrame
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshot
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__RecordSnapshotDrop
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__ReadAll
public import Proof.go_etcd_io.etcd.server.v3.storage.WalReadAllPost
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateSnap
public import Proof.go_etcd_io.raft.v3.InvPb
import all Proof.go_etcd_io.etcd.server.v3.storage.WalRecsCrash
import all Proof.go_etcd_io.etcd.server.v3.storage.WalRecsH

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- **The `(index, term)` `openWALFromSnapshot` opens the WAL at** for its snapshot argument (`bootstrap.go:827-830`):
`(0, 0)` for none (`walsnap`'s nil fields read as zero), else the snapshot's metadata's. -/
def snapPairOf : Option SnapshotM → w64 × w64
  | none => (W64 0, W64 0)
  | some sn => (sn.Metadata'.Index', sn.Metadata'.Term')

/-- **The pending drop's record makes the restart history** (`walRestartHist`). -/
theorem walDropOps_pendDrop (H : List (WalOpG WalEnt)) :
    (H ++ walDropOps (walPendDrop (H.map WalOpG.toM))).map WalOpG.toM = walRestartHist (H.map WalOpG.toM) := by
  unfold walPendDrop walRestartHist
  split
  · simp only [walDropOps, List.map_append, List.map_cons, List.map_nil]; rfl
  · simp only [walDropOps, List.append_nil]

/-- **The facts of the files a restart reads** (`walFilesC`'s, with the newest valid snapshot record `s`). -/
def walFilesFacts (id cid : w64) (σ : StorContents) (Hs : WalHist) (s : w64 × w64) (d : WalDur) : Prop :=
  walSrvHist d.H = Hs ∧ walRead Hs = some σ ∧ walCommitLe Hs ∧ walCommitMono Hs ∧
    walIdxLe (2 ^ 61 - 1) Hs ∧ d.metadata = walMetaEnc id cid ∧ d.sized = true ∧ walEntsSized d.H ∧
    some s = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)

/-- **The facts of a restart's files**, without the newest pair (`walFilesC`'s, with the entries sized;
`walFilesFacts` is these and the newest pair). (2026-12-12, ledger "SnapPos carried at rest by `walFilesFactsC`",
E #92 7652978697) And every snapshot record above index 0 (`SnapPos`, the last conjunct): what the restart store's
closed arm needs to refute `Unsaved`'s `(true, nil)`. -/
def walFilesFactsC (id cid : w64) (σ : StorContents) (Hs : WalHist) (d : WalDur) : Prop :=
  walSrvHist d.H = Hs ∧ walRead Hs = some σ ∧ walCommitLe Hs ∧ walCommitMono Hs ∧
    walIdxLe (2 ^ 61 - 1) Hs ∧ d.metadata = walMetaEnc id cid ∧ d.sized = true ∧ walEntsSized d.H ∧ SnapPos Hs

/-- **Monotone commits do not see the entries** (`walCommitMono` reads only the hard states). -/
theorem walCommitMono_of_mapE (f : EntryM → EntryM) {I : WalHist}
    (h : walCommitMono (I.map (walOpMapE f))) : walCommitMono I := by
  intro j hj
  have h1 := h j (by simpa using hj)
  rw [List.getElem_map, ← List.map_take, walLastHS_map] at h1
  generalize I[j] = o at h1 ⊢
  cases o <;> simpa [walOpMapE] using h1

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The files a restart reads, at the newest valid snapshot record `s`** (exclusive, timeless; see the file
header). -/
def walFilesSnap (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (s : w64 × w64) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI a.dir i d ∗ WalFs.walNamed a.dir i ∗
    WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ∗
    ⌜walFilesFacts id cid σ Hs s d⌝)

/-- **The files at a snapshot record are the files** (`walFilesC`, forgetting `s`). -/
theorem walFilesSnap_walFilesC (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist)
    (s : w64 × w64) :
    walFilesSnap (GF := GF) a id cid σ Hs s ⊢ walFilesC a id cid σ Hs true := by
  unfold walFilesSnap walFilesC
  iintro ⟨%i, %d, Hd, Hn, Hu, Hc, %hf⟩
  iexists i, d
  iframe Hd Hn Hu Hc
  ipureintro
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hf
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun _ => h8⟩

/-- **A restart's files at the snapshot pair `s`, or torn** (exclusive; 2026-12-02, `RestartSnaps.lean`):
`walFilesSnap` with its newest pair `s` weakened to `s` newest or the incarnation torn (`walTornI`, persistent):
what `ValidSnapshotEntries`' torn disjunct leaves (`walFilesTorn`), and what `ReadAll`'s atomic precondition
takes (`⌜newest⌝ ∨ walTornI`). (AR-10 graceful rows, 2026-12-03) Nothing purged (`d.cut = 0`): the restart's files
are `walFilesRT` (`walFilesRT_walFilesSnapT`), and the reopened WAL keeps it (`walReopened`). -/
def walFilesSnapT (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (s : w64 × w64) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI a.dir i d ∗ WalFs.walNamed a.dir i ∗
    WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ∗
    ⌜walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0⌝ ∗
    (⌜some s = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)⌝ ∨ WalFs.walTornI a.dir i))

/-- (F12 (D1), 2026-12-10, coordinator-E #84 7589517042) **A restart's files at the snapshot pair `s` or torn,
their incarnation's tail at a hard decoder stop when `hard`**: `walFilesSnapT`'s rows and, at `hard`,
`walDecStopI a.dir i` at the same incarnation (`Unsaved`'s or `ValidSnapshotEntries`' pin mints it: the last segment's
reader, after the history, ends at a `proto`/CRC error or a `Type`-0 record, `TailHard`), or (F12 (D1e), coordinator-E
#84 7592991592) `walTornI a.dir i` (the reader meets a crash-recorded `Type`-0 record, WT-1: `ReadAll` fails there,
S/wal.go:756). `walFilesSnapTH false` is `walFilesSnapT` (`walFilesSnapT_TH`, `walFilesSnapTH_T`). -/
def walFilesSnapTH (hard : Bool) (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (s : w64 × w64) :
    IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI a.dir i d ∗ WalFs.walNamed a.dir i ∗
    WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ∗
    ⌜walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0⌝ ∗
    (⌜some s = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)⌝ ∨ WalFs.walTornI a.dir i) ∗
    (if hard then (WalFs.walDecStopI a.dir i ∨ WalFs.walTornI a.dir i) else (True : IProp GF)))

theorem walFilesSnapT_TH (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (s : w64 × w64) :
    walFilesSnapT (GF := GF) a id cid σ Hs s ⊢ walFilesSnapTH false a id cid σ Hs s := by
  unfold walFilesSnapT walFilesSnapTH
  iintro ⟨%i, %d, Hd, Hn, Hu, Hc, %hf, Ho⟩
  iexists i, d
  iframe Hd Hn Hu Hc Ho
  simp only [Bool.false_eq_true, ite_false]
  isplitr
  · ipureintro; exact hf
  ipureintro; trivial

theorem walFilesSnapTH_T (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (s : w64 × w64) :
    walFilesSnapTH (GF := GF) false a id cid σ Hs s ⊢ walFilesSnapT a id cid σ Hs s := by
  unfold walFilesSnapT walFilesSnapTH
  iintro ⟨%i, %d, Hd, Hn, Hu, Hc, %hf, Ho, -⟩
  iexists i, d
  iframe Hd Hn Hu Hc Ho
  ipureintro; exact hf

/-- **A restart's files whose incarnation is torn** (exclusive): `ReadAll` on them fails. (AR-10 graceful rows,
2026-12-03) Nothing purged (`d.cut = 0`), as `walFilesRT`, which they come from. -/
def walFilesTorn (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI a.dir i d ∗ WalFs.walNamed a.dir i ∗
    WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ∗
    ⌜walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0⌝ ∗ WalFs.walTornI a.dir i)

-- (AR-10 graceful rows, 2026-12-03) `walFilesSnap_walFilesSnapT` (unused) is gone: `walFilesSnapT` now says nothing
-- is purged (`d.cut = 0`), which `walFilesSnap` does not.

/-- **Not torn: the files at their newest pair; or torn.** -/
theorem walFilesSnapT_cases (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (s : w64 × w64) :
    walFilesSnapT (GF := GF) a id cid σ Hs s ⊢ walFilesSnap a id cid σ Hs s ∨ walFilesTorn a id cid σ Hs := by
  unfold walFilesSnapT walFilesSnap walFilesTorn
  iintro ⟨%i, %d, Hd, Hn, Hu, Hc, %hf, Hor⟩
  icases Hor with (%hs | #Ht)
  · ileft
    iexists i, d
    iframe Hd Hn Hu Hc
    ipureintro
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩, -⟩ := hf
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hs⟩
  · iright
    iexists i, d
    iframe Hd Hn Hu Hc
    isplitr
    · ipureintro; exact hf
    iexact Ht

-- (AR-10 graceful rows, 2026-12-03) `walAreaFacts`, `walAreaHeld` and `walAreaHeld_facts` moved to
-- `storage/WalAreaFresh.lean`, so that the WAL's boot slot (`wal.bootOk`) can name the share.

/-- (bootstrap restart S4-A, 2026-12-02; moved here from `RestartSnaps.lean` by S5, 2026-12-03) **A restart's files, nothing purged and not torn** (exclusive):
`walFilesC`'s parts at the incarnation `i` and durable state `d`, with two premises `walFilesC` does not give, each
pending a decision to add it there (and to the restart contracts), named here so that `recoverSnapshot.spec` takes
them visibly:
* **nothing purged** (`d.cut = 0`): the files are read from the first record, so the newest valid snapshot record
  is `σ`'s base (`walFilesFacts_base_cut0`). True of every deployment: nothing purges a WAL file while
  `MaxWALFiles = 0` (`walFilesC`'s docstring);
* **not torn** (`□ (walTornI a.dir i -∗ False)`): `ValidSnapshotEntries` returns the files' valid pairs. On a torn
  incarnation its list is any list (`wal.ValidSnapshotEntries.spec`'s torn disjunct), whose newest pair may lie
  above the backend's index with no `.snap.db` the caller holds for it, and `recoverSnapshot` would then take
  `RecoverSnapshotBackend`'s recovery branch and `Panic` on its error (before `openWALFromSnapshot`'s `Fatal`,
  which handles the torn case later). Not provable from `walFilesC`: a crash may tear a frame past the history. -/
def walFilesR (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI a.dir i d ∗ WalFs.walNamed a.dir i ∗
    WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ∗
    ⌜walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0⌝ ∗ □ (WalFs.walTornI a.dir i -∗ False))

/-- **Nothing purged and not torn: the files** (`walFilesC`; moved here with `walFilesR`, S5, 2026-12-03). -/
theorem walFilesR_walFilesC (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) :
    walFilesR a id cid σ Hs ⊢ walFilesC a id cid σ Hs true := by
  unfold walFilesR walFilesC
  iintro ⟨%i, %d, Hd, Hn, Hu, Hc, %hf, -⟩
  iexists i, d
  iframe Hd Hn Hu Hc
  ipureintro
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩, -⟩ := hf
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun _ => h8⟩

/-- (bootstrap restart S5, 2026-12-03, etcd-grove-03's and coordinator-E's correction) **A crash restart's
files: nothing purged, maybe torn** (exclusive): `walFilesR` without its not-torn premise. A crash mid-`Save` can
tear the last record (`walTornI`), and the crash contract covers that image: `openWALFromSnapshot` then reaches
its `Fatal` (`bootstrap.go:843-844`). The graceful files are an instance (`walFilesR_RT`). (B4-R gap 3(a), (A), 2026-12-05, etcd-grove-03 #50 7435169240) Nor ever purged (`d.pur = 0`): only a purge raises
`pur`, a crash keeps `min 0 _ = 0`, and the server never purges (`MaxWALFiles = 0`, `srvMonitorsOff`); so a
crash's read position is `0` too (`walFilesRT_crash`). Kept out of the generic WAL's rows (`storage/wal/`). -/
def walFilesRT (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI a.dir i d ∗ WalFs.walNamed a.dir i ∗
    WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ∗
    ⌜walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0⌝)

/-- (F12 (D1e), coordinator-E #84 7592991592) **A crash restart's files at the incarnation `i`** (exclusive):
`walFilesRT`'s rows with the incarnation named (`walFilesRT_RTI`), so that a caller holding a persistent fact of `i`
(`walTornI a.dir i`) can tie it to the files a call returns (`wal.ValidSnapshotEntries.tornLaw`). -/
def walFilesRTI (a : WalA GF) (i : Nat) (id cid : w64) (σ : StorContents) (Hs : WalHist) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ d : WalDur, WalFs.walDiskAtI a.dir i d ∗ WalFs.walNamed a.dir i ∗
    WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ∗
    ⌜walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0⌝)

/-- **`walFilesRT` is `walFilesRTI` at some incarnation.** -/
theorem walFilesRT_RTI (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) :
    walFilesRT a id cid σ Hs ⊣⊢ ∃ i : Nat, walFilesRTI a i id cid σ Hs := by
  unfold walFilesRT walFilesRTI
  exact .rfl

/-- **The files torn are `walFilesRTI` at a torn incarnation.** -/
theorem walFilesTorn_RTI (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) :
    walFilesTorn a id cid σ Hs ⊣⊢
      ∃ i : Nat, walFilesRTI a i id cid σ Hs ∗ (letI := a.W; WalFs.walTornI a.dir i) := by
  unfold walFilesTorn walFilesRTI
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  constructor
  · iintro ⟨%i, %d, Hd, Hn, Hu, Hc, %hf, #Ht⟩
    iexists i
    iframe Ht
    iexists d
    iframe Hd Hn Hu Hc
    ipureintro; exact hf
  · iintro ⟨%i, ⟨%d, Hd, Hn, Hu, Hc, %hf⟩, #Ht⟩
    iexists i, d
    iframe Hd Hn Hu Hc Ht
    ipureintro; exact hf

/-- **Not torn: maybe torn.** -/
theorem walFilesR_RT (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) :
    walFilesR a id cid σ Hs ⊢ walFilesRT a id cid σ Hs := by
  unfold walFilesR walFilesRT
  iintro ⟨%i, %d, Hd, Hn, Hu, Hc, %hf, -⟩
  iexists i, d
  iframe Hd Hn Hu Hc
  ipureintro; exact hf

/-- (AR-10 graceful rows, 2026-12-03) **Nothing purged, maybe torn: the files** (`walFilesC`, forgetting `d.cut = 0`;
as `walFilesR_walFilesC`). -/
theorem walFilesRT_walFilesC (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) :
    walFilesRT a id cid σ Hs ⊢ walFilesC a id cid σ Hs true := by
  unfold walFilesRT walFilesC
  iintro ⟨%i, %d, Hd, Hn, Hu, Hc, %hf⟩
  iexists i, d
  iframe Hd Hn Hu Hc
  ipureintro
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩, -⟩ := hf
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun _ => h8⟩

/-- (AR-10 graceful rows, 2026-12-03) **A closed WAL's files are a restart's files, nothing purged** (`walFilesRT`;
as `walFilesAt_walFilesC`, under its premises, at `sized = true`): `walFilesAt`'s `d.cut = 0` (`walHistH`'s, kept by
`Close`), its synced mark forgotten. What the graceful image's files row is made of. -/
theorem walFilesAt_walFilesRT (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist)
    (hidx : walIdxLe (2 ^ 61 - 1) Hs) (hcl : walCommitLe Hs) (hmono : walCommitMono Hs) (hsp : SnapPos Hs) :
    walFilesAt (GF := GF) a id cid σ Hs true ⊢ walFilesRT a id cid σ Hs := by
  unfold walFilesAt walFilesRT
  iintro ⟨%i, %d, Hd, -, Hn, -, Hu, Hc, %hf⟩
  iexists i, d
  iframe Hd Hn Hu Hc
  ipureintro
  obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := hf
  exact ⟨⟨h1, h2, hcl, hmono, hidx, h3, h4, h5 rfl, hsp⟩, h7⟩

/-- (2026-12-28) **A closed WAL's files are a restart's files, nothing purged and not torn** (`walFilesR`; as
`walFilesAt_walFilesRT`): `Close` recorded their incarnation clean (`WAL.Close.specClean`). What the graceful image's
files row is made of, so that a graceful restart needs nothing of torn files (`wal.ValidSnapshotEntries.tornLaw`). -/
theorem walFilesAt_walFilesR (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist)
    (hidx : walIdxLe (2 ^ 61 - 1) Hs) (hcl : walCommitLe Hs) (hmono : walCommitMono Hs) (hsp : SnapPos Hs) :
    walFilesAt (GF := GF) a id cid σ Hs true ⊢ walFilesR a id cid σ Hs := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walFilesAt walFilesR
  iintro ⟨%i, %d, Hd, -, Hn, #Hcln, Hu, Hc, %hf⟩
  iexists i, d
  iframe Hd Hn Hu Hc
  obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := hf
  isplitr
  · ipureintro
    exact ⟨⟨h1, h2, hcl, hmono, hidx, h3, h4, h5 rfl, hsp⟩, h7⟩
  iapply WalFs.walCleanI_not_torn (W := a.W) a.dir i $$ Hcln

/-- (B4-R gap 3(a), (A), 2026-12-05, etcd-grove-03 #50 7435169240) **The WAL's files after a crash, nothing purged**
(`walFilesC_crash` at `walFilesRT`): when nothing was purged before the crash (`d.pur = 0`, what the server's rows
carry: `MaxWALFiles = 0`, `srvMonitorsOff`), the crash's read position `k ≤ min d.pur |I|` is `0` and the new state's
`pur` is `0`, so the files a crash leaves are `walFilesRT`'s, at a position `j` between the synced mark `n` and the
history's length. Which prefix `j` reads as is the caller's (as `walFilesC_crash`). (B4-R gap 3(b), 2026-12-05) The
new generation's history is synced to its end (`walSyncedLb … 0 j`: its marks start raised, `walCrashWal`). -/
theorem walFilesRT_crash (a : WalA GF) (W' : WalFs.WalGS GF) (i : Nat) (d : WalDur) (n : Nat) (id cid : w64)
    (hmd : d.metadata = walMetaEnc id cid) (hsz : d.sized = true) (hes : walEntsSized d.H) (hpur : d.pur = 0) :
    letI := a.ext; letI := a.semOk; letI := a.has
    WalFs.walCrashWal a.W W' ∗ WalFs.walDiskAtI (W := a.W) a.dir i d ∗
      WalFs.walSyncedLb (W := a.W) a.dir i n ∗ WalFs.walNamed (W := a.W) a.dir i ∗
      WalFs.walUnlockedTok (W := W') ∗ Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ⊢
      WalFs.walDiskAtI (W := a.W) a.dir i d ∗ ∃ j : Nat, ⌜n ≤ j ∧ j ≤ d.H.length⌝ ∗
        WalFs.walSyncedLb (W := W') a.dir 0 j ∗ ∀ σ : StorContents, ⌜walRead ((walSrvHist d.H).take j) = some σ ∧
            walCommitLe ((walSrvHist d.H).take j) ∧ walCommitMono ((walSrvHist d.H).take j) ∧
            walIdxLe (2 ^ 61 - 1) ((walSrvHist d.H).take j) ∧ SnapPos ((walSrvHist d.H).take j)⌝ -∗
          walFilesRT { a with W := W' } id cid σ ((walSrvHist d.H).take j) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨Hcs, Hd, #Hs, #Hn, Hu, Hc⟩
  icases WalFs.walDiskAt_crash_keepS a.W W' a.dir i d n $$ Hcs Hd Hs Hn with
    ⟨Hd, %I, %k, ⟨%hI, %hk⟩, Hd', #Hs', #Hn'⟩
  obtain ⟨j, hj1, hj2, rfl⟩ := hI
  have hk0 : k = 0 := by rw [hpur] at hk; omega
  subst hk0
  iframe Hd
  iexists j
  isplitr
  · ipureintro; exact ⟨hj1, hj2⟩
  isplitr
  · have e : (d.H.take j).length = j := by rw [List.length_take]; exact Nat.min_eq_left hj2
    irevert Hs'; rw [e]; iintro #Hs'; iexact Hs'
  iintro %σ ⟨%hr, %hcl, %hmono, %hidx, %hsp⟩
  unfold walFilesRT
  let d' : WalDur := { d with
    H := d.H.take j
    cut := 0
    unl := min d.unl (d.H.take j).length
    pur := min d.pur (d.H.take j).length }
  iexists 0, d'
  iframe Hd' Hn' Hu Hc
  ipureintro
  refine ⟨⟨walSrvHist_take_eq d.H j, hr, hcl, hmono, hidx, hmd, hsz, walEntsSized_take hes j, hsp⟩, rfl, ?_⟩
  show min d.pur (d.H.take j).length = 0
  rw [hpur]; exact Nat.zero_min _

/-- (B4-R gap 3(a), (A), 2026-12-05) **The history across a crash, nothing purged** (`walHistH_crash` at
`walFilesRT`): `walHistH`'s `pur = 0` (the server never purges) makes the files a crash leaves `walFilesRT`'s
(`walFilesRT_crash`). -/
theorem walHistH_crashRT (h : WalH GF) (W' : WalFs.WalGS GF) (Hs : WalHist) (n : Nat)
    (id cid : w64) (hmd : h.md = walMetaEnc id cid) :
    letI := h.ext; letI := h.semOk; letI := h.has
    WalFs.walCrashWal h.W W' ∗ walHistH h Hs true ∗ WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc n ∗
      WalFs.walUnlockedTok (W := W') ∗ Fs.osCallPerm (Fs.callKey h.R h.dir) (1 : Qp).half ⊢
      walHistH h Hs true ∗ ∃ j : Nat, ⌜n ≤ j ∧ j ≤ Hs.length⌝ ∗
        WalFs.walSyncedLb (W := W') h.dir 0 j ∗ ∀ σ' : StorContents, ⌜walRead (Hs.take j) = some σ' ∧ walCommitLe (Hs.take j) ∧
            walCommitMono (Hs.take j) ∧ walIdxLe (2 ^ 61 - 1) (Hs.take j) ∧ SnapPos (Hs.take j)⌝ -∗
          walFilesRT { h.toWalA with W := W' } id cid σ' (Hs.take j) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  unfold walHistH
  iintro ⟨Hcs, ⟨%d, Hd, Ha, #Hn, %hf⟩, #Hs, Hu, Hc⟩
  obtain ⟨hm, hsz, hes, hH, hcut⟩ := hf
  icases walFilesRT_crash h.toWalA W' h.γ.inc d n id cid (by rw [hm]; exact hmd) hsz (hes rfl) hcut.2 $$
    [Hcs Hd Hs Hn Hu Hc] with ⟨Hd, %j, %hj, #Hs', Hf⟩
  · iframe Hcs Hd Hs Hn Hu Hc
  isplitl [Hd Ha]
  · iexists d
    iframe Hd Ha Hn
    ipureintro; exact ⟨hm, hsz, hes, hH, hcut⟩
  iexists j
  isplitr
  · ipureintro; rw [← hH]; simpa [walSrvHist] using hj
  iframe Hs'
  iintro %σ' %hr
  rw [← hH]
  iapply Hf
  ipureintro; rw [← hH] at hr; exact hr

/-- (S5, 2026-12-03, eighth session) **A form of the files that opens at an incarnation and closes back at it**: the
pieces of `walFilesRT` at some `i`, `d`, and the wand that gives the form back from the pieces a probe returns
(`wal.Exist`, `wal.Unsaved` keep `i` and `d`). What `bootstrap.specRestartBranch` asks of its files' form, so that the
probes before `bootstrapBackend` (steps 6, 8) give the form back for it; `walFilesR` and `walFilesRT` have it. -/
def walFilesOpens (Fw : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) : Prop :=
  ∀ (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist),
    Fw a id cid σ Hs ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI a.dir i d ∗ WalFs.walNamed a.dir i ∗
        WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ∗
        ⌜walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0⌝ ∗
        (WalFs.walDiskAtI a.dir i d -∗ WalFs.walUnlockedTok -∗
          Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half -∗ Fw a id cid σ Hs)))

theorem walFilesRT_opens : walFilesOpens (GF := GF) walFilesRT := by
  intro a id cid σ Hs
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walFilesRT
  iintro ⟨%i, %d, Hd, #Hn, Hu, Hc, %hf⟩
  iexists i, d
  iframe Hd Hu Hc Hn
  isplitr
  · ipureintro; exact hf
  iintro Hd Hu Hc
  iexists i, d
  iframe Hd Hu Hc Hn
  ipureintro; exact hf

theorem walFilesR_opens : walFilesOpens (GF := GF) walFilesR := by
  intro a id cid σ Hs
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walFilesR
  iintro ⟨%i, %d, Hd, #Hn, Hu, Hc, %hf, #Ht⟩
  iexists i, d
  iframe Hd Hu Hc Hn
  isplitr
  · ipureintro; exact hf
  iintro Hd Hu Hc
  iexists i, d
  iframe Hd Hu Hc Hn Ht
  ipureintro; exact hf

/-- An opening form gives the files nothing purged, maybe torn. -/
theorem walFilesOpens_RT {Fw : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF} (h : walFilesOpens Fw)
    (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) : Fw a id cid σ Hs ⊢ walFilesRT a id cid σ Hs := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  refine (h a id cid σ Hs).trans ?_
  unfold walFilesRT
  iintro ⟨%i, %d, Hd, #Hn, Hu, Hc, %hf, -⟩
  iexists i, d
  iframe Hd Hu Hc Hn
  ipureintro; exact hf

section reopened
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The WAL `openWALFromSnapshot` leaves open** (see the file header): the handle `w` to append at the
incarnation `i`, the purge right, the durable state `d'` (the files' `d` with the pending drop record
appended), synced and named, the area's invariants and the client's half of the call permission. (2026-12-02)
The files' facts without the newest pair (`walFilesFactsC`), and the newest pair or the incarnation torn, as
`walFilesSnapT` gave them: `ReadAll.spec`'s success arm does not say the incarnation was not torn. (AR-10 graceful
rows, 2026-12-03) Nothing purged (`d.cut = 0`, `walFilesSnapT`'s; `d'.cut = d.cut`): what `wal.restartOk`'s history
(`walHistH`) claims. -/
def walReopened (a : WalA GF) (inj : go.BasicIntoValInj) (id cid : w64) (w : Loc) (σ : StorContents)
    (Hs : WalHist) (s : w64 × w64) (σr : StorContents) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; letI := inj
  iprop(∃ (i : Nat) (d d' : WalDur), WalFs.walOpenWFI walSrvP walSrvMr w a.dir i ∗ WalFs.walPurgeW w a.dir ∗
    WalFs.walDiskAtI a.dir i d' ∗ WalFs.walNamed a.dir i ∗ WalFs.walSyncedLb a.dir i d'.H.length ∗
    WalFs.walLenLb w a.dir i d'.H.length ∗ WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗
    Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗
    ⌜walFilesFactsC id cid σ Hs d ∧ d'.H = d.H ++ walDropOps (walPendDrop (d.H.map WalOpG.toM)) ∧
      d'.metadata = d.metadata ∧ d'.sized = d.sized ∧ d'.cut = d.cut ∧ d'.pur = d.pur ∧
      WalEnc.walReadAllOk (d.H.map WalOpG.toM) d.cut s σr ∧ d.cut = 0 ∧ d.pur = 0⌝ ∗
    (⌜some s = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)⌝ ∨ WalFs.walTornI a.dir i))

end reopened

/-- **An exclusively held state commits an atomic update at once** (no change of the state's owner: the update's
abort gives it back, its commit gives the new state and says the state was `x0`). For the WAL callees' updates
`openWALFromSnapshot` runs on its own WAL directory. (A fact of Iris's atomic updates: a candidate for
Perennial.) -/
theorem au_own {X : Type} (P : X → IProp GF) (x0 : X) (f : X → X) (E : CoPset) :
    P x0 ⊢ AU <{ ∃∃ x : X, P x }> @ E, ∅ <{ P (f x), COMM ⌜x = x0⌝ ∗ P (f x0) }> := by
  iintro Hp
  iauintro
  unfold atomic_acc
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists x0
  iframe Hp
  isplit
  · iintro Hp
    imod Hclose with -
    imodintro
    iexact Hp
  · iintro Hp
    imod Hclose with -
    imodintro
    iframe Hp
    ipureintro; rfl

/-- `au_own` with a pure fact of the state. -/
theorem au_ownP {X : Type} (P : X → IProp GF) (φ : X → Prop) (x0 : X) (hφ : φ x0) (f : X → X)
    (E : CoPset) :
    P x0 ⊢ AU <{ ∃∃ x : X, P x ∗ ⌜φ x⌝ }> @ E, ∅ <{ P (f x), COMM ⌜x = x0⌝ ∗ P (f x0) }> := by
  iintro Hp
  iauintro
  unfold atomic_acc
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists x0
  isplitl [Hp]
  · iframe Hp; ipureintro; exact hφ
  isplit
  · iintro ⟨Hp, -⟩
    imod Hclose with -
    imodintro
    iexact Hp
  · iintro Hp
    imod Hclose with -
    imodintro
    iframe Hp
    ipureintro; rfl

/-- `au_ownP` with a disjunction `⌜ψ x⌝ ∨ T x` besides the pure fact, given by its left side (`WAL.ReadAll.spec`'s
`⌜newest pair⌝ ∨ walTornI`). -/
theorem au_ownPor {X : Type} (P : X → IProp GF) (φ ψ : X → Prop) (T : X → IProp GF) (x0 : X) (hφ : φ x0)
    (hψ : ψ x0) (f : X → X) (E : CoPset) :
    P x0 ⊢ AU <{ ∃∃ x : X, P x ∗ ⌜φ x⌝ ∗ (⌜ψ x⌝ ∨ T x) }> @ E, ∅
      <{ P (f x), COMM ⌜x = x0⌝ ∗ P (f x0) }> := by
  iintro Hp
  iauintro
  unfold atomic_acc
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists x0
  isplitl [Hp]
  · iframe Hp
    isplitr
    · ipureintro; exact hφ
    ileft; ipureintro; exact hψ
  isplit
  · iintro ⟨Hp, -, -⟩
    imod Hclose with -
    imodintro
    iexact Hp
  · iintro Hp
    imod Hclose with -
    imodintro
    iframe Hp
    ipureintro; rfl

/-- `au_ownPor` with the disjunction given (`□`, either side): `openWALFromSnapshot`'s `ReadAll` on files at their
newest pair or torn (`walFilesSnapT`). -/
theorem au_ownPorP {X : Type} (P : X → IProp GF) (φ ψ : X → Prop) (T : X → IProp GF) (x0 : X) (hφ : φ x0)
    (f : X → X) (E : CoPset) :
    □ (⌜ψ x0⌝ ∨ T x0) ∗ P x0 ⊢ AU <{ ∃∃ x : X, P x ∗ ⌜φ x⌝ ∗ (⌜ψ x⌝ ∨ T x) }> @ E, ∅
      <{ P (f x), COMM ⌜x = x0⌝ ∗ P (f x0) }> := by
  iintro ⟨#Hor, Hp⟩
  iauintro
  unfold atomic_acc
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists x0
  isplitl [Hp]
  · iframe Hp
    isplitr
    · ipureintro; exact hφ
    iexact Hor
  isplit
  · iintro ⟨Hp, -, -⟩
    imod Hclose with -
    imodintro
    iexact Hp
  · iintro Hp
    imod Hclose with -
    imodintro
    iframe Hp
    ipureintro; rfl

/-- `au_ownPorP` at an update `f` that fixes `x0` (`WAL.ReadAll.spec`'s raise of `unl`, at a state `Open`'s update
already raised): the commit gives `P x0` back. -/
theorem au_ownPorPfix {X : Type} (P : X → IProp GF) (φ ψ : X → Prop) (T : X → IProp GF) (x0 : X) (hφ : φ x0)
    (f : X → X) (hf : f x0 = x0) (E : CoPset) :
    □ (⌜ψ x0⌝ ∨ T x0) ∗ P x0 ⊢ AU <{ ∃∃ x : X, P x ∗ ⌜φ x⌝ ∗ (⌜ψ x⌝ ∨ T x) }> @ E, ∅
      <{ P (f x), COMM ⌜x = x0⌝ ∗ P x0 }> := by
  have h := au_ownPorP P φ ψ T x0 hφ f E
  rw [hf] at h
  exact h

section drop
variable [ExtSemantics Fs.fsExt] [W : WalFs.WalGS GF]

/-- **The synced and length bounds after the drop**: `RecordSnapshotDrop`'s for a drop written, `ReadAll`'s
else (the WAL tester's `walSyncedLb_drop`, at any incarnation). -/
theorem walSyncedLb_dropI (dir : GoString) (w : Loc) (i : Nat) (H : List (WalOpG WalEnt))
    (pd : Option HardStateM) :
    (WalFs.walSyncedLb (W := W) dir i H.length ∗ WalFs.walLenLb (W := W) w dir i H.length) ∗
      (match pd with
       | some _ => WalFs.walSyncedLb (W := W) dir i (H.length + 1) ∗
           WalFs.walLenLb (W := W) w dir i (H.length + 1)
       | none => True) ⊢
      WalFs.walSyncedLb (W := W) dir i (H ++ walDropOps pd).length ∗
        WalFs.walLenLb (W := W) w dir i (H ++ walDropOps pd).length := by
  cases pd with
  | none =>
    simp only [walDropOps, List.append_nil]
    iintro ⟨H1, -⟩; iexact H1
  | some h =>
    simp only [walDropOps, List.length_append, List.length_singleton]
    iintro ⟨-, H2⟩; iexact H2

end drop

/-- **The history after the reopen is the restart history** of the files' (`walRestartHist`, unwrapped as the
server reads it on the files' side): `d'`'s raft history is `walRestartHist` of `d`'s. -/
theorem walReopened_hist {d d' : WalDur}
    (h : d'.H = d.H ++ walDropOps (walPendDrop (d.H.map WalOpG.toM))) :
    d'.H.map WalOpG.toM = walRestartHist (d.H.map WalOpG.toM) := by
  rw [h]; exact walDropOps_pendDrop d.H

end defs

section lit
open _root_.Perennial.go_etcd_io.etcd.server.v3.storage.wal _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3.storage.wal WalEnc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [walpb_sem : go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

/-- **`walpb.Snapshot{Index: p, Term: q}` frozen** (`openWALFromSnapshot`'s `walsnap`, its cells set or `nil`):
its getters read the cells' values (`0` for `nil`). As the WAL tester's `walSnapIdTerm_lit`, at optional cells. -/
theorem walSnapIdTerm_litO (l pi pt : Loc) (st : google_golang_org.protobuf.internal.impl.MessageState)
    (sc : w32) (oi ot : Option w64) :
    ⊢ l ↦ (walpb.Snapshot.mk st pi pt null slice.nil sc) -∗ recCell pi oi -∗ recCell pt ot ={⊤}=∗
      walSnapIdTerm (GF := GF) l (oi.getD (W64 0), ot.getD (W64 0)) := by
  iintro Hl #Hi #Ht
  ihave ⟨Hl, %Hln⟩ := typedPointsto_not_null_dup _ _ _ $$ Hl
  iStructNamed Hl
  ipersist Index
  ipersist Term
  ipersist ConfState
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  imod snapHidden_alloc l st sc slice.nil [] ⊤ (ufWire_nil _) $$ state sizeCache unknownFields Hnil
    with #Hinv
  imodintro
  iunfold walSnapIdTerm
  iexists (⟨oi, ot, none, []⟩ : WalSnapC)
  isplitl
  · iunfold walSnapRoC
    iexists pi, pt, null
    simp only [walCsOptRoC]
    isplitr
    · ipureintro; exact Hln
    iframe #
  ipureintro
  cases oi <;> cases ot <;> rfl

/-- `walSnapIdTerm_litO` over the struct's fields (`walsnap`'s, assigned one by one). -/
theorem walSnapIdTerm_litF (l pi pt pc : Loc) (st : google_golang_org.protobuf.internal.impl.MessageState)
    (us : GoSlice) (sc : w32) (oi ot : Option w64) (hl : l ≠ null) (hpc : pc = null) (hus : us = slice.nil) :
    ⊢ l.[walpb.Snapshot, go!"state"] ↦ st -∗ l.[walpb.Snapshot, go!"Index"] ↦ pi -∗
      l.[walpb.Snapshot, go!"Term"] ↦ pt -∗ l.[walpb.Snapshot, go!"ConfState"] ↦ pc -∗
      l.[walpb.Snapshot, go!"unknownFields"] ↦ us -∗ l.[walpb.Snapshot, go!"sizeCache"] ↦ sc -∗
      recCell pi oi -∗ recCell pt ot ={⊤}=∗
      walSnapIdTerm (GF := GF) l (oi.getD (W64 0), ot.getD (W64 0)) := by
  subst hpc hus
  iintro state Index Term ConfState unknownFields sizeCache #Hi #Ht
  ipersist Index
  ipersist Term
  ipersist ConfState
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  imod snapHidden_alloc l st sc slice.nil [] ⊤ (ufWire_nil _) $$ state sizeCache unknownFields Hnil
    with #Hinv
  imodintro
  iunfold walSnapIdTerm
  iexists (⟨oi, ot, none, []⟩ : WalSnapC)
  isplitl
  · iunfold walSnapRoC
    iexists pi, pt, null
    simp only [walCsOptRoC]
    isplitr
    · ipureintro; exact hl
    iframe #
  ipureintro
  cases oi <;> cases ot <;> rfl

end lit

end EtcdGrove
end Perennial
