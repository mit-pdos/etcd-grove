/-
**A member's stop and restart: the server's vocabulary, drafted** (the restart plan's R2a,
2026-11-02, `notes/restart-plan.md`). Lean-first (no Rocq counterpart).

R2a states what the example (`examples/etcd/restart`) needs of the server at a stop and a restart, over
the predicates named here. Their content is the later sub-steps' (R2a: `opaque` placeholders; since
defined: the stop's in R2b-2 and R2c, the image in R2c).

* `srvStopRight s E γ ρ id dd` (exclusive): the right to stop the server `s` (apply environment
  `E`) of member `id` of the cluster `γ`, started at the request names `ρ` (`HardStop`). R2b-2 (2026-11-02): defined, the
  stop channel (at the stop request, `srvStopReq`, R2c-2), `done` with the image escrowed
  (`srvDoneInv`) and the escrow's claim; `Start` gives it (`start` makes the channels, at the
  slot's `DataDir` field, `srvStop.dataDirField`). Sealed (R2c review F5): its law for clients is
  `srvStopRight_dd`. (Until R2b-2 opaque and `NewServer`'s, without `ρ`.)
* `srvDiskImage γ ρ id dd` (exclusive): member `id`'s data directory, as its last incarnation's stop
  left it, that incarnation's request names `ρ` recorded: raft's hard state, log and last snapshot
  record (the WAL), the backend's buckets at its consistent index, the member and cluster ids. R2c
  (L2): the ghost image handed from one incarnation to the next; graceful stops only (the plan's
  Q4). It holds what the restarted member's `NewServer` takes of the ghost state in place of a
  first start's `memberBoot` (`examples/lib/etcdstart/Defs.lean`): the node API's restart token in place
  of `nodeBoot` (R2e, raft's restart from a durable state), the cluster's invariants at the
  recorded names. (R2c, 2026-11-02: no id state. A restart makes its incarnation's id share anew,
  at a fresh incarnation key, `idutil/Incarnations.lean`'s `idIncarnation_alloc`, with its new
  store's floor `srvFloorFact E₀'` as the key's claim facts; the ids' freshness across incarnations
  is the trusted `Next`'s assumption, `nonissues/etcd-request-id-restart-reuse.md`.) R2c and R2d split it between the image and
  `NewServer`'s restart premise. (2026-11-02, `Run`'s glue: until then a separate `srvRestartBoot`
  bundle the example supplied; the restarted member's own names, its wait registry and its store's
  index, are new, so the server allocates them, not the example.)
* `restartNames ρ ρ'` (pure, defined): the restarted incarnation's names `ρ'` agree with the stopped
  one's `ρ` on what the rest of the cluster and its clients see: raft's names, the KV state's ghost
  variable (`etcdKV`, the clients' invariants), the KV model of the committed log, the cluster's
  map of issued request ids and the member's id prefix. Its other names are its own. (Once the
  id state is keyed by incarnation, R2c, the agreement is on the cluster's id maps and the prefix,
  and the key is the one `idIncarnation_alloc` gives.)
* `bootstrapRestartContract cfg U γ id ctxs N dir`: `bootstrap`'s contract on a data directory that
  holds member `id`'s image (`bootstrapContract`'s restart case, L3): with the image, an error or
  the record of a restart (`bootOk`'s restart case). R2c.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvStart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvReqRd
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBoot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvImage
public import Spec.go_etcd_io.raft.v3.Api
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseRestartStor
public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecsCrash
public import Proof.go_etcd_io.etcd.server.v3.storage.SnapHeld
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RenStep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.OpenWalDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}


/-- **The files of a stopped member's data directory hold `σ` and `D`** (made of the two closes'
trust-boundary tokens; DRAFT R2c, defined in R2b-3c): the WAL in `<dd>/member/wal` reads back (`ReadAll` from its newest
valid snapshot record: of the highest index at or below the last hard state's commit,
`wal.ValidSnapshotEntries`, `newestSnapshotEntry`, `bootstrap.go:437-462`; 2026-11-03, the final
whole-`bootOk` review: until then "its last snapshot record", which Go does not read when the apply
loop's snapshot record follows a newer received one, and which did not exclude `recoverSnapshot`'s
panic, `bootstrap.go:482`) as the records `σ` -- the snapshot record at `σ.b`, the hard state `σ.hs`, the
entries `σ.ents` -- and the bbolt file at `<dd>/member/snap/db` holds `D`; the WAL's metadata names the member `id`
(R2c review, second tier 1: `bootOkR`'s `cv.ID' = id` comes from it). (2026-11-04, R2b-3c part 2b:
defined, as `WalApi.lean`'s plan (3) says: the closed WAL's files in the configuration's WAL
directory with no dedicated one, `walFiles`, and the bbolt file, `fileHolds`, the two closes'
outputs.) Exclusivity per directory
(two tokens of one directory) is not stated: an open question for R2b, which makes it. Made by the stop's
closes (R2b: `wal.Close`, `backend.Close`, axioms at the trust boundary, from what the server's
`Save`s and the backend's commits wrote), consumed by `bootstrap`'s restart contract. A graceful
stop in the same process: every write is visible to the next open, synced or not (the plan's
Q4). (walfiles-fold, 2026-11-28) The records `σ` are also the WAL history's eager fold (`walFiles`' second
conjunct), as a graceful stop leaves them: without it `srvFiles` admitted a WAL ending with a synced snapshot
record above the saved commit, on which `bootstrap` succeeds while the restart contract's post (`walRecs h σ`,
the eager fold) cannot hold (`notes/axiom-review/bootstrap-restart-eagerfold.md`). (walcommitle,
2026-11-28) Every prefix of that fold has its commit within its last index (`walFiles`' `walCommitLeFrom`,
raft's `committed ≤ lastIndex`, which every `Save` of the raft loop keeps): without it `srvFiles` admitted a
WAL with a `Save` whose commit is above its last index, whose `ReadAll` returns entries the fold dropped
(C1, `notes/axiom-review/bootstrap-restart-commitle.md`). (R3-31, 2026-11-29) The crash-or-stop files
`walFilesC` (row 3: their records the reader's, `walRead`, not the eager fold) carry the reader's form instead,
`walCommitLe Hs`: the eager form admits a history with a dangling snapshot record on which the reader and
`ReadAll` part ways (`/shared/tmp/r3-review/review.md` F1).

(out_size C3, 2026-11-12; freeze-c2 §4 MAJ-1, MAJ-2, MIN-3) **The WAL's files are sized**
(`walFiles … true`). What that asserts (`walFiles`' trusted docstring): every entry record a
*successful* `Save` wrote is the encoding of an entry object whose content had `entSizeOk`; a failed
`Save` may leave other records, so the restart contract that reads these files takes
`storage.walSaveOk` (no `Save` failed). It is a statement of provenance: the files were written by
this repository's server, an incarnation whose cluster bounded proposed data (`maxData = some 2^30`,
which rests on the server's configuration premise `etcdMaxRequestBytesOk`, `InvRequest.lean`, and
the allocation's `maxData`, `NewServerAlloc.lean`; Go's `--max-request-bytes` is itself unbounded),
whose raft loop saved every `Ready`'s entries as handed-out objects of bounded size
(`walSaveRn_spec`; the durability invariant's records are sized, `walAsViewed`) and whose stop
closed them (`rnWalClosedW`). Every member of the cluster ran under the same bounded configuration
(each meets `etcdMaxRequestBytesOk`; the entries a follower appends are sized through the peers'
`Sz` on the network, `rafthttp/Net.lean`, since msgappv2's decoder enforces no limit itself). A
data directory written by an etcd with a larger
`--max-request-bytes`, or by any other program, is outside what these files describe. -/
def srvFiles (dd : GoString) (id : w64) (σ : StorContents) (D : backend.Data) : IProp GF :=
  -- (wal-link L3, 2026-11-19: until then the trusted `walFiles (config.walDirOf dd "") id cid σ true`) the WAL's
  -- files over the real file system (`walFiles`, a definition over layer 1's disk state, `WalA`), (wal-link P2)
  -- in the member's dedicated WAL directory (`srvWalDirOf dd`; until then `config.walDirOf dd ""`)
  iprop((∃ (a : WalA GF) (cid : w64), ⌜a.dir = srvWalDirOf dd⌝ ∗ walFiles a id cid σ true) ∗
    backend.fileHolds (config.backendPathOf dd) D)

/-- (bkarea, 2026-11-22) **The data directory of the server's files is shorter than `2^60` bytes**: the
WAL area's directory `srvWalDirOf dd` fits (`WalA.fits`), and it holds all of `dd` past `dataBase`. -/
theorem srvFiles_dataDir_len (dd : GoString) (id : w64) (σ : StorContents) (D : backend.Data) :
    srvFiles (GF := GF) dd id σ D ⊢ ⌜dd.length < 2 ^ 60⌝ ∗ srvFiles dd id σ D := by
  unfold srvFiles
  iintro ⟨⟨%a, %cid, %ha, Hw⟩, Hb⟩
  have hf := a.fits
  rw [ha] at hf
  have hl : (srvWalDirOf dd).length < 3800 := hf.1
  simp only [srvWalDirOf, walAreaOf, List.length_append, List.length_drop] at hl
  have hdb : dataBase.length = 20 := by decide
  isplitr
  · ipureintro; omega
  iframe Hb
  iexists a, cid
  iframe Hw
  ipureintro; exact ha

/-- (Row 3, 2026-11-28, approved by coordinator-E on #50 with F1) **`srvFilesC` at the WAL files' history
`Hs`** (`walFilesC`'s, named: its reader's fold's commit-le `walCommitLe Hs`, F1, included), which `bootstrap`'s restart
contract passes through to its post (`bootOkR`'s `wal.restartOk`). -/
def srvFilesCH (dd : GoString) (id : w64) (σ : StorContents) (Hs : WalHist) (D : backend.Data) : IProp GF :=
  iprop((∃ (a : WalA GF) (cid : w64), ⌜a.dir = srvWalDirOf dd⌝ ∗ walFilesC a id cid σ Hs true) ∗
    backend.fileHolds (config.backendPathOf dd) D)

/-- (CS-19, packet §3 tie 7, decided by etcd-grove-03 2026-12-02) **`srvFilesCH` at a named WAL area `a`**, so
that what a crash leaves at the area (`srvCrashRows`) can be tied to the files; `srvFilesCH` is `∃ a`
of it (`srvFilesCH_A`). -/
def srvFilesCHA (dd : GoString) (id : w64) (σ : StorContents) (Hs : WalHist) (D : backend.Data)
    (a : WalA GF) : IProp GF :=
  iprop((∃ cid : w64, ⌜a.dir = srvWalDirOf dd⌝ ∗ walFilesC a id cid σ Hs true) ∗
    backend.fileHolds (config.backendPathOf dd) D)

theorem srvFilesCH_A (dd : GoString) (id : w64) (σ : StorContents) (Hs : WalHist) (D : backend.Data) :
    srvFilesCH (GF := GF) dd id σ Hs D ⊣⊢ ∃ a, srvFilesCHA dd id σ Hs D a := by
  unfold srvFilesCH srvFilesCHA
  constructor
  · iintro ⟨⟨%a, %cid, Hd, Hw⟩, Hb⟩
    iexists a; iframe Hb; iexists cid; iframe Hd Hw
  · iintro ⟨%a, ⟨%cid, Hd, Hw⟩, Hb⟩
    iframe Hb; iexists a, cid; iframe Hd Hw

/-- (AR-10 graceful rows, 2026-12-03) **A pure fact of `srvFilesCH`, of `srvFilesCHA` at its area** (kept): for the
`srvFilesCH` fact lemmas (`srvFilesCH_idxLe`, ...) at a named area. -/
theorem srvFilesCHA_pure {φ : Prop} (dd : GoString) (id : w64) (σ : StorContents) (Hs : WalHist)
    (D : backend.Data) (a : WalA GF) (h : srvFilesCH (GF := GF) dd id σ Hs D ⊢ ⌜φ⌝) :
    srvFilesCHA (GF := GF) dd id σ Hs D a ⊢ srvFilesCHA dd id σ Hs D a ∗ ⌜φ⌝ := by
  have h1 : srvFilesCHA (GF := GF) dd id σ Hs D a ⊢ ⌜φ⌝ := by
    iintro H
    iapply h
    iapply (srvFilesCH_A dd id σ Hs D).2
    iexists a; iexact H
  exact persistent_entails_left h1

/-- (bootstrap restart S5, 2026-12-03, G1/G2: `notes/bootstrap-restart-s5.md`) **`srvFilesCHA` with the restart's
files nothing purged and not torn** (`walFilesR`, `OpenWalDefs.lean`: `d.cut = 0` and `□ (walTornI a.dir i -∗ False)`
of `walFilesC`'s own incarnation `i` and durable state `d`). Those two facts are about `walFilesC`'s existential
witnesses, so they cannot be a conjunct beside `srvFilesCHA`: the restart contracts take the files in this form,
which gives `srvFilesCHA` (`srvFilesRA_CHA`). Needed by `recoverSnapshot` (`ValidSnapshotEntries` on a torn
incarnation returns any list; a purged WAL's newest valid record need not be the base). -/
def srvFilesRA (dd : GoString) (id : w64) (σ : StorContents) (Hs : WalHist) (D : backend.Data)
    (a : WalA GF) : IProp GF :=
  iprop((∃ cid : w64, ⌜a.dir = srvWalDirOf dd⌝ ∗ walFilesR a id cid σ Hs) ∗
    backend.fileHolds (config.backendPathOf dd) D)

theorem srvFilesRA_CHA (dd : GoString) (id : w64) (σ : StorContents) (Hs : WalHist) (D : backend.Data)
    (a : WalA GF) : srvFilesRA (GF := GF) dd id σ Hs D a ⊢ srvFilesCHA dd id σ Hs D a := by
  unfold srvFilesRA srvFilesCHA
  iintro ⟨⟨%cid, Hd, Hw⟩, Hb⟩
  iframe Hb; iexists cid; iframe Hd
  iapply walFilesR_walFilesC $$ Hw

/-- (bootstrap restart S5, 2026-12-03, G1/G2 for the crash contract: `notes/bootstrap-restart-s5.md`, Packet)
**The files of a crashed member's data directory at the named WAL area `a`, nothing purged, maybe torn**:
`srvFilesCHA` (etcd-grove-03's, `InvRestart.lean`) with `walFilesRT` in place of `walFilesC` (`d.cut = 0`: nothing
purges a WAL file while `MaxWALFiles = 0`; a crash mid-`Save` may have torn the last record), what
`bootstrapCrashContract` takes. The graceful restart's `srvFilesRA` is an instance (`srvFilesRA_RTA`). (AR-10 graceful
rows, step 4, 2026-12-03) Moved here from `InvCrashImage.lean`: the graceful image (`srvDiskImageAt`) and
`bootstrapRestartContract` take the files in this form too (a stop's files are, `walFilesAt_walFilesRT`). -/
def srvFilesRTA (dd : GoString) (id : w64) (σ : StorContents) (Hs : WalHist) (D : backend.Data)
    (a : WalA GF) : IProp GF :=
  iprop((∃ cid : w64, ⌜a.dir = srvWalDirOf dd⌝ ∗ walFilesRT a id cid σ Hs) ∗
    backend.fileHolds (config.backendPathOf dd) D)

theorem srvFilesRA_RTA (dd : GoString) (id : w64) (σ : StorContents) (Hs : WalHist) (D : backend.Data)
    (a : WalA GF) : srvFilesRA (GF := GF) dd id σ Hs D a ⊢ srvFilesRTA dd id σ Hs D a := by
  unfold srvFilesRA srvFilesRTA
  iintro ⟨⟨%cid, Hd, Hw⟩, Hb⟩
  iframe Hb; iexists cid; iframe Hd
  iapply walFilesR_RT $$ Hw

/-- (AR-10 graceful rows, 2026-12-03) **Nothing purged, maybe torn: the files row** (`srvFilesCHA`, forgetting
`d.cut = 0`; `walFilesRT_walFilesC`). -/
theorem srvFilesRTA_CHA (dd : GoString) (id : w64) (σ : StorContents) (Hs : WalHist) (D : backend.Data)
    (a : WalA GF) : srvFilesRTA (GF := GF) dd id σ Hs D a ⊢ srvFilesCHA dd id σ Hs D a := by
  unfold srvFilesRTA srvFilesCHA
  iintro ⟨⟨%cid, Hd, Hw⟩, Hb⟩
  iframe Hb; iexists cid; iframe Hd
  iapply walFilesRT_walFilesC $$ Hw

/-- (AR-10 graceful rows, step 4, 2026-12-03) **A pure fact of `srvFilesCH`, of `srvFilesRTA` at its area** (kept):
for the `srvFilesCH` fact lemmas (`srvFilesCH_idxLe`, ...) on the files nothing purged (as `srvFilesCHA_pure`). -/
theorem srvFilesRTA_pure {φ : Prop} (dd : GoString) (id : w64) (σ : StorContents) (Hs : WalHist)
    (D : backend.Data) (a : WalA GF) (h : srvFilesCH (GF := GF) dd id σ Hs D ⊢ ⌜φ⌝) :
    srvFilesRTA (GF := GF) dd id σ Hs D a ⊢ srvFilesRTA dd id σ Hs D a ∗ ⌜φ⌝ := by
  have h1 : srvFilesRTA (GF := GF) dd id σ Hs D a ⊢ ⌜φ⌝ := by
    iintro H
    iapply h
    iapply (srvFilesCH_A dd id σ Hs D).2
    iexists a
    iapply srvFilesRTA_CHA $$ H
  exact persistent_entails_left h1

/-- (2026-12-12, ledger "SnapPos carried at rest by `walFilesFactsC`") **Every snapshot record of the kept files'
history is above index 0** (`walFilesRT`'s `walFilesFactsC`). -/
theorem srvFilesRTA_snapPos (dd : GoString) (id : w64) (σ : StorContents) (Hs : WalHist) (D : backend.Data)
    (a : WalA GF) : srvFilesRTA (GF := GF) dd id σ Hs D a ⊢ srvFilesRTA dd id σ Hs D a ∗ ⌜SnapPos Hs⌝ := by
  have h1 : srvFilesRTA (GF := GF) dd id σ Hs D a ⊢ ⌜SnapPos Hs⌝ := by
    unfold srvFilesRTA walFilesRT
    letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    iintro ⟨⟨%cid, -, %i, %d, -, -, -, -, %hf⟩, -⟩
    ipureintro; exact hf.1.2.2.2.2.2.2.2.2
  exact persistent_entails_left h1

/-- (2026-12-28) **A pure fact of `srvFilesRTA`, of `srvFilesRA`** (kept): the not-torn files are an instance. -/
theorem srvFilesRA_pureRTA {φ : Prop} (dd : GoString) (id : w64) (σ : StorContents) (Hs : WalHist)
    (D : backend.Data) (a : WalA GF)
    (h : srvFilesRTA (GF := GF) dd id σ Hs D a ⊢ srvFilesRTA dd id σ Hs D a ∗ ⌜φ⌝) :
    srvFilesRA (GF := GF) dd id σ Hs D a ⊢ srvFilesRA dd id σ Hs D a ∗ ⌜φ⌝ :=
  persistent_entails_left ((srvFilesRA_RTA dd id σ Hs D a).trans (h.trans sep_elim_right))

/-- (2026-12-28) `srvFilesRTA_pure` at the not-torn files. -/
theorem srvFilesRA_pure {φ : Prop} (dd : GoString) (id : w64) (σ : StorContents) (Hs : WalHist)
    (D : backend.Data) (a : WalA GF) (h : srvFilesCH (GF := GF) dd id σ Hs D ⊢ ⌜φ⌝) :
    srvFilesRA (GF := GF) dd id σ Hs D a ⊢ srvFilesRA dd id σ Hs D a ∗ ⌜φ⌝ :=
  srvFilesRA_pureRTA dd id σ Hs D a (srvFilesRTA_pure dd id σ Hs D a h)

/-- (2026-12-28) `srvFilesRTA_snapPos` at the not-torn files. -/
theorem srvFilesRA_snapPos (dd : GoString) (id : w64) (σ : StorContents) (Hs : WalHist) (D : backend.Data)
    (a : WalA GF) : srvFilesRA (GF := GF) dd id σ Hs D a ⊢ srvFilesRA dd id σ Hs D a ∗ ⌜SnapPos Hs⌝ :=
  srvFilesRA_pureRTA dd id σ Hs D a (srvFilesRTA_snapPos dd id σ Hs D a)

/-- **The files of a member's data directory hold `σ` and `D`, as a crash or a stop leaves them**
(`srvFiles` with the WAL's files `walFilesC`: without the WAL's synced mark at its whole history,
which a crash keeps at the old mark (`walCrash`'s `m`); nothing on the restart path reads the mark).
(P8, 2026-11-25: the graceful image `srvDiskImageAt` and `bootstrap`'s restart contract take these,
so that a crash image is a graceful one; a stopped member's files are an instance, from `Close`'s
`walFilesAt` with the index bound, `walFilesAt_walFilesC`; item 2, 2026-11-28: `srvFiles_srvFilesC` is gone,
`walFiles` not naming its history.) (Row 3: at some history,
`srvFilesCH`.) -/
def srvFilesC (dd : GoString) (id : w64) (σ : StorContents) (D : backend.Data) : IProp GF :=
  iprop(∃ Hs : WalHist, srvFilesCH dd id σ Hs D)

/-- (Item 2, 2026-11-28) **The files' history's indices are within raft's room** (`walFilesC`'s). -/
theorem srvFilesCH_idxLe (dd : GoString) (id : w64) (σ : StorContents) (Hs : WalHist) (D : backend.Data) :
    srvFilesCH (GF := GF) dd id σ Hs D ⊢ srvFilesCH dd id σ Hs D ∗ ⌜walIdxLe (2 ^ 61 - 1) Hs⌝ := by
  unfold srvFilesCH
  iintro ⟨⟨%a, %cid, %ha, Hw⟩, Hb⟩
  icases walFilesC_idxLe _ _ _ _ _ _ $$ Hw with ⟨Hw, %hidx⟩
  isplitl [Hw Hb]
  · iframe Hb
    iexists a, cid
    isplitr
    · ipureintro; exact ha
    iexact Hw
  · ipureintro; exact hidx

/-- (Row 3, 2026-11-29) **The files' history's read has its commit within its last index**
(`walFilesC`'s `walCommitLe`, for the restart's handover). -/
theorem srvFilesCH_commitLe (dd : GoString) (id : w64) (σ : StorContents) (Hs : WalHist) (D : backend.Data) :
    srvFilesCH (GF := GF) dd id σ Hs D ⊢ srvFilesCH dd id σ Hs D ∗ ⌜walCommitLe Hs⌝ := by
  unfold srvFilesCH
  iintro ⟨⟨%a, %cid, %ha, Hw⟩, Hb⟩
  icases walFilesC_commitLe _ _ _ _ _ _ $$ Hw with ⟨Hw, %hcl⟩
  isplitl [Hw Hb]
  · iframe Hb
    iexists a, cid
    isplitr
    · ipureintro; exact ha
    iexact Hw
  · ipureintro; exact hcl

/-- (R3-38, review F1) **The files' history's saved commits are monotone** (`walFilesC`'s `walCommitMono`,
for the restart's handover). -/
theorem srvFilesCH_commitMono (dd : GoString) (id : w64) (σ : StorContents) (Hs : WalHist) (D : backend.Data) :
    srvFilesCH (GF := GF) dd id σ Hs D ⊢ srvFilesCH dd id σ Hs D ∗ ⌜walCommitMono Hs⌝ := by
  unfold srvFilesCH
  iintro ⟨⟨%a, %cid, %ha, Hw⟩, Hb⟩
  icases walFilesC_commitMono _ _ _ _ _ _ $$ Hw with ⟨Hw, %hcm⟩
  isplitl [Hw Hb]
  · iframe Hb
    iexists a, cid
    isplitr
    · ipureintro; exact ha
    iexact Hw
  · ipureintro; exact hcm

/-- **The data directory of a crashed member's files is shorter than `2^60` bytes**
(`srvFiles_dataDir_len`'s; item 3, 2026-11-28: at the files' history). -/
theorem srvFilesCH_dataDir_len (dd : GoString) (id : w64) (σ : StorContents) (Hs : WalHist)
    (D : backend.Data) :
    srvFilesCH (GF := GF) dd id σ Hs D ⊢ ⌜dd.length < 2 ^ 60⌝ ∗ srvFilesCH dd id σ Hs D := by
  unfold srvFilesCH
  iintro ⟨⟨%a, %cid, %ha, Hw⟩, Hb⟩
  have hf := a.fits
  rw [ha] at hf
  have hl : (srvWalDirOf dd).length < 3800 := hf.1
  simp only [srvWalDirOf, walAreaOf, List.length_append, List.length_drop] at hl
  have hdb : dataBase.length = 20 := by decide
  isplitr
  · ipureintro; omega
  iframe Hb
  iexists a, cid
  iframe Hw
  ipureintro; exact ha

/-- **`cs` is a conf state `buildConfStateFromV3store` builds from the `members` bucket of `D`**
(R2c's draft opaque `v3ConfState`, defined 2026-11-04, the restart plan's R2b-3d gap 3; R2c review
F4: from the bucket, not the in-memory members): the bucket's entries are those of some members
`ms` with distinct ids, each under its id's key with its JSON (`memberKey mm.id ↦ memberEnc mm`, the
shape `membersDecode` states and the apply thread writes; `MustReadMembersFromBackend` unmarshals
each value back to its member). `cs`'s voters are the non-learners' ids and its learners the
learners', in any order (Go ranges over a map), with no joint state. A relation, not a
function, because of that order. -/
def v3ConfStateIs (D : backend.Data) (cs : ConfStateM) : Prop :=
  ∃ ms : List apply.MemberM,
    (∀ k v, ((D.lookup go!"members").getD ∅).lookup k = some v ↔
      ∃ mm ∈ ms, k = apply.memberKey mm.id ∧ v = apply.memberEnc mm) ∧
    (ms.map (·.id)).Nodup ∧
    cs.Voters' ≡ₚ (ms.filter (fun mm => !mm.isLearner)).map (·.id) ∧
    cs.Learners' ≡ₚ (ms.filter (·.isLearner)).map (·.id) ∧
    cs.VotersOutgoing' = [] ∧ cs.LearnersNext' = [] ∧ cs.AutoLeave' = false

/-- (R3-34, 2026-11-29: moved here from `InvCrashImage.lean`, text unchanged, for `srvDiskImageAt` too) **The snapshot row of a crash image** (T10, 2026-11-25, B2: the received-snapshot window): the WAL's
snapshot is at or below the backend's index `i`, with the removal counter `c` at most one past it; or it
is above it (index `j`), its `.snap.db` was saved (durably) in the member's snapshot directory
(`snapSaved`), and either the install has not taken it (`c ≤ j`: the directory's invariant still holds
it) or the install took it and the crash undid the rename (`c = j + 1`; the rename onto `db` and its
directory sync not durable): the file, back under its name, is an image at `j` (`fileAtDurS`, durable and settled,
what a crash leaves of it and what the sealed take `storage.snapHeld` holds: the durable take, 2026-12-05, until then
`fileAt`; with its certificate). (The fork syncs the directory before it opens the new backend, so nothing has committed
to the snapshot's file in that window.)

The `.snap.db` case of `bootstrapCrashContract` needs, beside this row (review
`notes/axiom-review/c-i2-snapdb.md`, the caller's obligations): (1) in the `c ≤ σ.b` branch, the file itself,
which the directory's invariant (`snapDirKeep`'s body `snapDirBody`) still holds: `j` is saved (`E`) and its
removal fact `Rm j = monoNatLbOwn γm (j + 1)` is refuted by the counter's authority at `c ≤ j`, so `j ∈ M`, a file
with its image; the restart takes it out (`snapDir_take`) as `fileAt`. Nothing removes it in between: the
fork's `purgeFile` no longer purges `.snap.db` files (`a4d2bb172`, in the pin's history;
`nonissues/etcd-purge-snapdb-unopened.md`), `ReleaseSnapDBs` removes only below the released index (and then
gives `Rm`). (2) The file's stored index is `j` exactly: the image certificate `srvImageM … j Ds` (the
invariant's `img`, and this row's `□ srvImageM`) has `imageRestAt … j …`, the receiver's save gives it. -/
def snapRowB2 (γ : SrvRaft) (dd : GoString) (σ : StorContents) (i : w64) (γd : GName) (c : Nat) :
    IProp GF :=
  iprop(⌜σ.b ≤ uint.nat i ∧ c ≤ uint.nat i + 1⌝ ∨
    ∃ j : w64, ⌜uint.nat j = σ.b ∧ uint.nat i < σ.b⌝ ∗ snapSaved γd j ∗
      (⌜c ≤ σ.b⌝ ∨ ⌜c = σ.b + 1⌝ ∗ ∃ Ds : backend.Data,
        backend.fileAtDurS (snap.snapDBPath (config.snapDirOf dd) j) Ds ∗ □ srvImageM γ j Ds))

/-- **Member `id`'s data directory as its last stop left it, at that incarnation's request names
`ρ`** (DRAFT, R2c; see the file header and `notes/restart-plan.md`, "R2c: the image's content"):
- raft's part (the WAL): the id vacant (`node.Stop`'s `nodeVacant`), the node's durable state
  `S` (`raftState`, which the stopped raft loop held), and the WAL's records `σ` holding it, in the
  WAL's slot (`wal.stopImage`, in `WalApi.lean` since the Freeze 1 review's F5; R2d review F7:
  with the order below and the snapshot certificate);
- the backend's part (the bbolt file): `D` is the image of a committed prefix `A` of the server's
  log through the consistent index `i` (`imageAt`, the snapshot path's certificate, `dbImage`'s
  content at the stopped incarnation's names), its stored term `t` (`metaIs`);
- between them (in the WAL's slot): the WAL's snapshot at or below the backend's index, so that
  `bootstrap` keeps the file (`recoverSnapshot` opens a `.snap.db` only when the file's index is
  below the snapshot's), and the backend's index at or below the WAL's commit (the raft loop saves
  every batch it handed to apply before it stops; `wal.stopImage`);
- the configuration point raft restarts with: `bootstrap` replaces the WAL snapshot's `ConfState`
  by the backend's (`buildConfStateFromV3store`, `v3ConfStateIs`): every conf state it can build is the
  membership at `i`; `RestartNode` takes any point from the storage's base to its commit;
- the bootstrap log applied (`γ.cl.bootLen ≤ i`; R2c review F4, a scope restriction: a member
  stopped before its first `Ready` was applied would restart with an empty members bucket, which
  etcd copes with and these statements do not; `restart3`'s stop must provide it);
- the storage registry's authority (R2c review F3: the restart registers its new `MemoryStorage`
  in the same registry, `restartNames` keeping raft's names), handed back by the stop;
- the files holding `σ` and `D` (`srvFiles`; S5, 2026-11-18: the backend file's with the claim
  on its name, until then also the opaque `pathOwn` of the entry, which a first start's `bootOk`
  gave and the stop returned), in the directory `dd` the right to stop records (`srvStopRight`;
  R2c review F2). (R2c review F5: the KV names' `c0` is `0`, as
  `restModel (W64 0)` reads the image's buckets.)

(#7-cmp's Freeze, 2026-11-02, the user's approval: `imageAt` restated in place, by the KV names'
compaction mode at records of the committed log's compaction revision. **Open, the restart path's
(RESTART-RCPT, `notes/image-cmp-plan.md`):** in compaction mode a restart restores the image, whose
`restoreRcptM` needs the image's KV log's receipt `⧖ (logCh (kvModel ρ.rd.kv A))`, which `dbImage`
carries and this predicate does not yet.) (R6, 2026-11-07, the `lean` merge: the backend's part
over mvcc's API, as `dbImage`'s since strict M1: the server's parts `imageRestAt`, the state reachable
and short `imageStOk`, and mvcc's `mvccImage` of the KV model's history at its compaction revision
(the receipt inside), in place of `imageAt`'s key image `keyImageM` and `IdxWf`, mvcc's internals;
which also settles RESTART-RCPT's receipt.) (Restart S6a, (b′), decided by etcd-grove-81 2026-11-13:
the member's snapshot directory, so that a restart reuses the first start's invariant, which a
stopped incarnation's snapshot handler may still update: the invariant over some snapshotter `ssₒ` of
the stopped incarnation at `γ.snapLoc id` (`srvSnapRO`'s), and the removal counter's authority
(`snapRmM γm`, written out: this module does not import `SnapRO`), at most `i + 1`, from the apply
thread's `srvSnapOwn` at the graceful stop's ghost applied index (route (C), 2026-11-13: `i` itself,
so a restart's `srvBuiltRestartR` row at `ai₀ + |A| = i` follows); (S6a-2) `ssₒ`'s paths are `dd`'s
(from `srvSnapRO`, `bootOk`'s `Hssp`), so that the restart reuses the invariant at its own
snapshotter.) (wal-link, 2026-11-19, approved by the user via etcd-grove-03: the invariant over the
directory `config.snapDirOf dd`, no snapshotter in it: `notes/snapdir-crossworld.md`.) -/
def srvDiskImageAt (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) (S : RaftState)
    (σ : StorContents) (i : w64) (A : List EntryModel) (D : backend.Data) (m : Membership)
    (M : GMap Loc MemStorNamesRec) : IProp GF :=
  iprop((∃ x, nodeVacantA γ.cl id x) ∗ raftState γ.cl id S ∗
    ⌜ρ.rd.raft.raft = γ ∧ ρ.rd.kv.c0 = W64 0⌝ ∗ srvRLogLb ρ.rd.raft A ∗
    ⌜uint.Z i = uint.Z ρ.rd.raft.ai0 + A.length ∧
      imageRestAt ρ.rd.kv γ.boot i (ρ.rd.raft.pre ++ A) D ∧
      imageStOk (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) ∧
      -- (claim tie A3 G2(a), 2026-12-08) the stored claim is its log's (beside `imageRestAt`)
      (claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρ.rd.kv (ρ.rd.raft.pre ++ A) ∧ mvcc.svKeyOk D)⌝ ∗
    (∃ u : Bool, mvcc.api.mvccImage D (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) u) ∗
    -- (keepfix (c) step 1, (b), 2026-11-28) the stored pair is a committed entry, or the index 0: what the
    -- stopped backend's lock resource said of its meta keys (`metaTMR`'s S5 row), the restart contracts' premise
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) ∗
    ⌜γ.cl.bootLen ≤ uint.nat i⌝ ∗
    confAt γ.cl (uint.nat i) m ∗ ⌜∀ cs, v3ConfStateIs D cs → confStateIs cs m⌝ ∗
    -- (R2d review F7, 2026-11-06; DRAFT) the WAL's slot: `StorageHoldsHF S σ`, `σ.b ≤ i ≤ σ.commit`
    -- and the records' snapshot certificate (Q14 (a); its margin, a static cluster, in its docstring)
    wal.stopImage γ.cl S σ i ∗
    (letI : MemStorReg GF := ⟨γ.reg⟩; memStorRegAuth M) ∗
    -- (AR-10 graceful, 2026-12-03) the registered storages' cells, the witness that a restart's fresh
    -- storage is not in `M` (`memStorCells_fresh`): what the stop kept beside the registry
    memStorCells M ∗
    -- (item 3, 2026-11-28, approved by coordinator-E on #50 22:57:17Z) the files at their history `Hs`,
    -- and its dangling snapshot records valid snapshots of the cluster (`walDanglingValid`)
    -- (AR-10 graceful rows, 2026-12-03; etcd-grove-03's form, coordinator-E #50 7392699907) at a named WAL
    -- area `a`, with the area's share (the stopped WAL's, `srvStop.imagePart`'s), which the restart lends `bootstrap`
    -- (AR-10 graceful rows, step 4, 2026-12-03) nothing purged (`d.cut = 0`, what the restart contract's post claims
    -- of the reopened WAL) and (2026-12-28) not torn (`srvFilesRA`: a stop's `Close` recorded the incarnation clean,
    -- `walFilesAt_walFilesR`)
    (∃ (Hs : WalHist) (a : WalA GF), srvFilesRA dd id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) ∗
      walDanglingValid γ.cl (γ.snapLoc id) Hs) ∗
    -- (AR-10 graceful rows, 2026-12-03; coordinator-E #50 7394149881) the data and member directories as a restart's
    -- `TouchDirAll`s take them (the stop's slot's, `srvStop.imagePart`), which the restart hands `bootstrap`
    srvRestartDirs dd ∗
    -- (restart S6a, (b′)) the member's snapshot directory: the invariant its first start allocated
    -- (at raft's names for the member, its images' certificate the cluster's auth mode's), and the
    -- member's removal counter, at most one past the image's index; (S6a-2) the invariant's
    -- snapshotter's paths the data directory `dd`'s, which a restarted snapshotter's are (`bootOkR`)
    -- (wal-link, 2026-11-19: the invariant of the directory `config.snapDirOf dd` itself)
    (∃ (γd γm : GName) (c : Nat),
      ⌜γ.snapLoc id = some γd⌝ ∗ snapRowB2 γ dd σ i γd c ∗
      -- (F1 option 2, 2026-12-04) the handle: the restart prefix's (`snapDirPre`, a crash image's,
      -- `srvCrashImageAt_disk`) or the open one (a graceful stop's); `bootstrap`'s restart takes either and
      -- gives the open one back
      -- (row 6b-2, 2026-12-19, #98 7858996445) a graceful stop's only: the open handle with the defragmentation
      -- names (`snap.defragTmpOwn`, the stop slot's), which a graceful restart lends `bootstrap` (`g = true`); a crash
      -- image (names in their crash home) is never one of these
      snapDirInvH (config.snapDirOf dd) γd (srvImageM γ)
          (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗ snap.defragTmpOwn (config.snapDirOf dd) ∗
      -- (2026-12-28) with every share of the open directory: no snapshot receive is left, so the restart may pin it
      snapDirAll γd ∗
      monoNatAuthOwn γm 1 c))

/-- **Member `id`'s data directory as its last stop left it** (`srvDiskImageAt`'s body, above, at
some witnesses: the raft state `S`, the WAL's records `σ`, the consistent index `i`, the applied log
`A`, the backend file's data `D`, the membership `m` at `i` and the storage registry `M`). (Restart
S6, 2026-11-13: the body moved verbatim into `srvDiskImageAt`, so that a restart's `NewServer.specR`
names the witnesses; the meaning is unchanged.) -/
def srvDiskImage (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) : IProp GF :=
  iprop(∃ (S : RaftState) (σ : StorContents) (i : w64) (A : List EntryModel)
      (D : backend.Data) (m : Membership) (M : GMap Loc MemStorNamesRec),
    srvDiskImageAt γ ρ id dd S σ i A D m M)

omit raftAsm in
/-- The image records the raft names it is at (`ρ.rd.raft.raft = γ`). -/
theorem srvDiskImage_raft (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) :
    srvDiskImage (GF := GF) γ ρ id dd ⊢ ⌜ρ.rd.raft.raft = γ⌝ ∗ srvDiskImage γ ρ id dd := by
  refine (persistent_entails_left ?_).trans sep_comm.1
  unfold srvDiskImage srvDiskImageAt
  iintro ⟨%S, %σ, %i, %A, %D, %m, %M, -, -, %Hρ, -⟩
  ipureintro; exact Hρ.1

/-- **The server `s`'s data directory is `dd`, its WAL in `dd`'s dedicated WAL directory**
(persistent; R2b-2): the configuration's `DataDir` field is `dd` and its `DedicatedWALDir` field
`srvWalDirOf dd`, so that the WAL is there (`ServerConfig.WALDir`), as `srvFiles` says (wal-link P2,
2026-11-19: until then the field empty and the WAL `<dd>/member/wal`). Per field (as the snapshot path's
`srvSnapRes`): `start` writes other fields of `Cfg` (`SnapshotCount`, ...), whose whole struct is
read-only only after it (R2b-2 review F1: a read-only points-to of the whole `Cfg` contradicted
`memberBuilt`'s ownership of those fields). `NewServer` gives it, and `Start`'s stop right names
`dd` (R2c review F2). -/
def srvDataDir (s : Loc) (dd : GoString) : IProp GF :=
  iprop(srvCfgFieldAddr s go!"DataDir" ↦□ dd ∗
    srvCfgFieldAddr s go!"DedicatedWALDir" ↦□ srvWalDirOf dd)

instance srvDataDir_persistent (s : Loc) (dd : GoString) :
    Persistent (srvDataDir (GF := GF) s dd) := by
  unfold srvDataDir; infer_instance

/-- **The server at the request names `ρ` has applied the cluster's bootstrap log** (persistent;
R2b-2 review F2): an applied-index lower bound (`appliedAtLeast`, what `AppliedIndex()` returns) at
least the bootstrap log's length. What a stop request carries (`srvStopRight`'s stop bag): the image
needs `bootLen ≤ i` (R2c review F4), and `run`, shut down by a request sent right after `Start`,
could not give it otherwise. `restart3`'s `stop` gets it by waiting on `AppliedIndex()`. -/
def srvBootApplied (ρ : ReqNames) : IProp GF :=
  iprop(∃ v : w64, appliedAtLeast ρ.rd v ∗ ⌜ρ.rd.raft.raft.boot.length ≤ uint.nat v⌝)

instance srvBootApplied_persistent (ρ : ReqNames) : Persistent (srvBootApplied (GF := GF) ρ) := by
  unfold srvBootApplied; infer_instance

/-- **The boot evidence from an applied index** (R2c review F4): an index the server applied at
least, past the bootstrap log. -/
theorem srvBootApplied_of_applied (ρ : ReqNames) (v : w64)
    (h : ρ.rd.raft.raft.boot.length ≤ uint.nat v) :
    appliedAtLeast ρ.rd v ⊢ srvBootApplied (GF := GF) ρ := by
  unfold srvBootApplied
  iintro H
  iexists v
  iframe H
  ipureintro; exact h

/-- A reader's view of the server holds the applied index's invariant (`AppliedIndex()`'s
premise). -/
theorem isServerRead_applied (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    isServerRead (GF := GF) s E γr ⊢ srvAppliedInv s E γr := by
  iintro #H
  iunfold isServerRead at H
  icases H with ⟨%v, H⟩
  iunfold srvReadFieldsAt at H
  icases H with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hai, -⟩
  iexact Hai

/-- The namespace of the stopped server's escrowed image (R2b-2). -/
def srvStopN : Namespace := nroot.@"srvStop"

/-- **What a plain stop hands back** (stop with auth on, 2026-12-24): the image of member `id`'s data directory `dd` at the
names `ρ` (`srvDiskImage`), if the deployment never enables auth (`ρ.rd.kv.au = false`). At auth on the member stops just the
same, and nothing is said of its files here: `srvDiskImage`'s auth buckets are those of a store where auth was never
enabled, and no program restarts a member from a plain stop with auth on. (Until 2026-12-24 the stop's scope
`srvStop.scope`, a premise of the stop itself.) -/
def srvStopImage (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) : IProp GF :=
  iprop(⌜ρ.rd.kv.au = false⌝ -∗ srvDiskImage γ ρ id dd)

/-- **What `done`'s close announces** (R2b-2; `notes/restart-plan.md`, "R2b: the stop"):
what the stop hands back of member `id`'s data directory `dd` at the names `ρ` (`srvStopImage`), escrowed for the
holder of the claim `c` (the stop right's): `run`'s deferred shutdown puts it in before it
closes `done`; the claim's holder takes it out, once. -/
def srvDoneInv (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) (c : GName) : IProp GF :=
  inv srvStopN iprop(srvStopImage γ ρ id dd ∨ token c)

instance srvDoneInv_persistent (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString)
    (c : GName) : Persistent (srvDoneInv (GF := GF) γ ρ id dd c) := by
  unfold srvDoneInv; infer_instance

/-- **A stop request** (2026-11-05, R2c-2; what `HardStop` sends on `s.stop` and `run` receives):
evidence that the server at the request names `ρ` applied the bootstrap log (`srvBootApplied`,
R2b-2 review F2), and the server's data directory `dd` with no dedicated WAL directory (`srvDataDir`, which the image
names). At any auth setting (until 2026-12-24 also `srvStop.scope`, auth off). (#102 item 6, C0, 2026-12-22) Until then it also carried the store's readers of the serving stocks
(R2c-4), which a member that serves cannot give: `run` has them back after
`wg.Wait()` (`srvReqRd_collect`), as the hash monitors' (`srvMonOwed`). Persistent. -/
def srvStopReq (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (dd : GoString) :
    IProp GF :=
  iprop(srvBootApplied ρ ∗ srvDataDir s dd)

/-- The stop request names only the request names' read side (`ρ.rd`): the same at the wait
registry `start` makes (R2c-4). -/
theorem srvStopReq_wait (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (w : GName) (dd : GoString) :
    srvStopReq (GF := GF) s E { ρ with wait := w } dd = srvStopReq s E ρ dd := rfl

/-- (G2 route (b) keep mode, 2026-12-02) **The stop request at mode `K`**: in keep mode (`K = true`) it also carries
the WAL stop's claim `token w` (`w = γn.wal.stop`), which `run` then does not keep from its loop share
(`rnWalTokLM`); else `srvStopReq`. (#102 item 6, 2026-12-22) `Start`'s specs state it at `lent.isNone && K`: at a lent
start the request is `srvStopReq` in keep mode too, the stop taking no claim (`RNEnv.keep`). -/
def srvStopReqK (K : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (dd : GoString) (w : GName) : IProp GF :=
  bif K then iprop(srvStopReq s E ρ dd ∗ token w) else srvStopReq s E ρ dd

/-- A stop request at mode `K` and what `run` kept (`rnWalTokLM_split`): the request and the stop's claim. -/
theorem srvStopReqK_split (K : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (dd : GoString)
    (w : GName) :
    srvStopReqK (GF := GF) K s E ρ dd w ∗ (bif K then emp else token w) ⊢
      srvStopReq s E ρ dd ∗ token w := by
  cases K
  · simp only [srvStopReqK, cond_false]; exact .rfl
  · simp only [srvStopReqK, cond_true]; exact sep_emp.1

theorem srvStopReqK_wait (K : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (w' : GName) (dd : GoString)
    (w : GName) :
    srvStopReqK (GF := GF) K s E { ρ with wait := w' } dd w = srvStopReqK K s E ρ dd w := rfl

/-- **A stop request made** (R2c review F4): the boot evidence and the data directory. -/
theorem srvStopReq_intro (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (dd : GoString) :
    srvBootApplied ρ ∗ srvDataDir s dd ⊢ srvStopReq (GF := GF) s E ρ dd := by
  unfold srvStopReq; exact .rfl

/-- The escrow names only the request names' read side (`ρ.rd`) (R2c-4). -/
theorem srvDoneInv_wait (γ : SrvRaft) (ρ : ReqNames) (w : GName) (id : w64) (dd : GoString)
    (c : GName) : srvDoneInv (GF := GF) γ { ρ with wait := w } id dd c = srvDoneInv γ ρ id dd c :=
  rfl

/-- **The right to stop the started server `s`** (R2b-2; defined in R2c-2; see the file header): `s.stop` (a
channel a stop request is sent on, `srvStopReq` at the server's apply environment `E`: R2c-2; until
then the request carried `srvBootApplied ρ` only; `run` receives it), and
`s.done`, whose close announces the image escrowed for the claim `c` (`srvDoneInv`), with the claim.
`start` makes both channels, so `Start` gives the right (R2b-2: until then `NewServer`, in the
draft). The data directory `dd` is the configuration's `DataDir` (R2c review F2; R2c-2: the right
records the field, so that a holder who knows the directory, `srvDataDir`, learns `dd`). Sealed (R2c
review F5, 2026-11-06; round 2's N2): a client sees the name and its law `srvStopRight_dd`; the
package's two proofs that make and open it, `start`'s and `HardStop`'s, `import all` this module
(`etc/import-all.txt`). (#102 item 6, 2026-12-23) With the stop's hold (`goHold`, at the server's names `γg`), which goes to
`run` with the request: a holder that will never stop the server can give it up instead (`srvStopRight_giveUp`). -/
@[no_expose] def srvStopRight (s : Loc) (γg : GoNames) (E : apply.AEnv GF) (γ : SrvRaft) (ρ : ReqNames) (id : w64)
    (dd : GoString) (SR : IProp GF := srvStopReq s E ρ dd) : IProp GF :=
  iprop(∃ (stc dnc : Loc) (γst γd : ChanNames) (c : GName),
    goHold γg ∗ srvStopAddr s ↦□ stc ∗ isChanBag γst stc (V := Unit) (fun _ => iprop(goHold γg ∗ SR)) ∗
    srvDoneAddr s ↦□ dnc ∗ ownBroadcastChan dnc γd (srvDoneInv γ ρ id dd c) .Unknown ∗
    token c ∗ srvCfgFieldAddr s go!"DataDir" ↦□ dd)

/-- The stop right's data directory is the server's (`srvDataDir`'s). -/
theorem srvStopRight_dd (s : Loc) (γg : GoNames) (E : apply.AEnv GF) (γ : SrvRaft) (ρ : ReqNames) (id : w64)
    (dd dd' : GoString) (SR : IProp GF := srvStopReq s E ρ dd) :
    srvStopRight (GF := GF) s γg E γ ρ id dd SR ∗ srvDataDir s dd' ⊢
      ⌜dd = dd'⌝ ∗ srvStopRight s γg E γ ρ id dd SR := by
  unfold srvStopRight srvDataDir
  iintro ⟨⟨%stc, %dnc, %γst, %γd, %c, Hh, #Hs, #Hb, #Hd, Hdn, Hc, #Hdd⟩, #Hdd', -⟩
  icombine Hdd Hdd' gives %Heq
  isplitr
  · ipureintro; exact Heq
  iexists stc, dnc, γst, γd, c
  iframe Hh Hs Hb Hd Hdn Hc Hdd

/-- **What `done`'s close announces, generalized** (etcd_safe P5, 2026-11-26, `notes/etcd-dist-p5s.md` §2.1): the
escrow `Img`, for the holder of the claim `c`. `srvDoneInv` is its instance at the stopped member's image
(`srvDoneInv_eq_G`); at a lent start (`Start.spec`'s `IL`) it is the stop's leftovers `srvStopLeft` (the
member's image comes back through the crash). -/
def srvDoneInvG (Img : IProp GF) (c : GName) : IProp GF :=
  inv srvStopN iprop(Img ∨ token c)

instance srvDoneInvG_persistent (Img : IProp GF) (c : GName) : Persistent (srvDoneInvG (GF := GF) Img c) := by
  unfold srvDoneInvG; infer_instance

theorem srvDoneInv_eq_G (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) (c : GName) :
    srvDoneInv (GF := GF) γ ρ id dd c = srvDoneInvG (srvStopImage γ ρ id dd) c := rfl

/-- **The right to stop the started server `s`, at the escrow `Img`** (etcd_safe P5, `notes/etcd-dist-p5s.md`
§2.1): `srvStopRight`'s rows with `done` announcing `srvDoneInvG Img c`. `srvStopRight` is its instance at the
stopped member's image (`srvStopRight_eq_G`). Sealed as `srvStopRight`. -/
@[no_expose] def srvStopRightG (s : Loc) (γg : GoNames) (E : apply.AEnv GF) (ρ : ReqNames) (dd : GoString) (Img : IProp GF)
    (SR : IProp GF := srvStopReq s E ρ dd) : IProp GF :=
  iprop(∃ (stc dnc : Loc) (γst γd : ChanNames) (c : GName),
    goHold γg ∗ srvStopAddr s ↦□ stc ∗ isChanBag γst stc (V := Unit) (fun _ => iprop(goHold γg ∗ SR)) ∗
    srvDoneAddr s ↦□ dnc ∗ ownBroadcastChan dnc γd (srvDoneInvG Img c) .Unknown ∗
    token c ∗ srvCfgFieldAddr s go!"DataDir" ↦□ dd)

/-- The stop right's data directory is the server's, at any escrow and request (`srvStopRight_dd`'s, #102 item 6). -/
theorem srvStopRightG_dd (s : Loc) (γg : GoNames) (E : apply.AEnv GF) (ρ : ReqNames) (dd dd' : GoString) (Img SR : IProp GF) :
    srvStopRightG (GF := GF) s γg E ρ dd Img SR ∗ srvDataDir s dd' ⊢
      ⌜dd = dd'⌝ ∗ srvStopRightG s γg E ρ dd Img SR := by
  unfold srvStopRightG srvDataDir
  iintro ⟨⟨%stc, %dnc, %γst, %γd, %c, Hh, #Hs, #Hb, #Hd, Hdn, Hc, #Hdd⟩, #Hdd', -⟩
  icombine Hdd Hdd' gives %Heq
  isplitr
  · ipureintro; exact Heq
  iexists stc, dnc, γst, γd, c
  iframe Hh Hs Hb Hd Hdn Hc Hdd

/-- **The right to stop given up** (#102 item 6, 2026-12-23): its server is never stopped
(`goNeverStops`), so `attach` never refuses a request (`goStopped_never`), and gRPC's handlers can borrow the requests'
readers. A choice of the right's holder, member by member. That `run` does not stop the server for another reason, its `errorc` exit (the member removed from the
cluster), is not this fact's: `run.spec` excludes that exit (D19m, `srvRunFieldsAt`). -/
theorem srvStopRightG_giveUp (s : Loc) (γg : GoNames) (E : apply.AEnv GF) (ρ : ReqNames) (dd : GoString) (Img SR : IProp GF) :
    srvStopRightG (GF := GF) s γg E ρ dd Img SR ⊢ |==> goNeverStops γg := by
  unfold srvStopRightG
  iintro ⟨%stc, %dnc, %γst, %γd, %c, Hh, -⟩
  iapply goHold_giveUp γg $$ Hh

/-- `srvStopRight` is `srvStopRightG` at the stopped member's image. -/
theorem srvStopRight_eq_G (s : Loc) (γg : GoNames) (E : apply.AEnv GF) (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString)
    (SR : IProp GF := srvStopReq s E ρ dd) :
    srvStopRight (GF := GF) s γg E γ ρ id dd SR = srvStopRightG s γg E ρ dd (srvStopImage γ ρ id dd) SR := by
  unfold srvStopRight srvStopRightG srvDoneInv srvDoneInvG; rfl

/-- `srvStopRightG_giveUp` at the stopped member's image. -/
theorem srvStopRight_giveUp (s : Loc) (γg : GoNames) (E : apply.AEnv GF) (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString)
    (SR : IProp GF := srvStopReq s E ρ dd) :
    srvStopRight (GF := GF) s γg E γ ρ id dd SR ⊢ |==> goNeverStops γg := by
  rw [srvStopRight_eq_G s γg E γ ρ id dd SR]; exact srvStopRightG_giveUp s γg E ρ dd _ SR

/-- (R2b-2's draft; defined 2026-11-05, R2b-3d stage 5b) **What `Cleanup` closes besides the apply
thread's resources**: the server's auth store with its `Close` (`authCloseOk`, `NewAuthStore`'s
with auth off, the user's decision: `notes/axiom-review/auth-close.md`), what `Cleanup`'s closer is
(`authCloser` at no resource). Auth off only, `restart3`'s mode: with auth on, the closer is the
apply thread's, at the token provider's admin share (`authCloser_of_inv`). (The lessor's stop right
is in the stop's slot, `srvStop.keep`; the KV store's closer and the backend's come back from the apply thread through
`sched.Stop`'s last job's post, R2b-2 review F3.) -/
def srvCleanupOwn (s : Loc) : IProp GF :=
  iprop(∃ stl : Loc, srvAuthStoreAddr s ↦□ auth.authIface stl ∗ authCloseOk stl)

instance srvCleanupOwn_persistent (s : Loc) : Persistent (srvCleanupOwn (GF := GF) s) := by
  unfold srvCleanupOwn; infer_instance

/-- **What `Cleanup` closes the auth store with** (no-mode N3 m5a, 2026-12-06: every server's auth
applier is on, `isServerM`): in the mode `on γa`, the store's invariant at the server's `authStore`
field, which `authStore.Close.spec` takes (`authCloser_of_inv`, with the apply thread's admin share of
the token provider); the store's history closed off is `stop_authOpen`'s. -/
def srvCleanupOn (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(□ ∀ γa : auth.AuthNames, ⌜E.authMode = .on γa⌝ → ∃ (stl : Loc) (R : IProp GF),
    srvAuthStoreAddr s ↦□ auth.authIface stl ∗ auth.authInv stl R (.on γa))

instance srvCleanupOn_persistent (s : Loc) (E : apply.AEnv GF) : Persistent (srvCleanupOn (GF := GF) s E) := by
  unfold srvCleanupOn; infer_instance

/-- (2026-11-05, R2b-3d gap 4) **The store's reader tokens `NewServer` keeps for the stop**: of
the `mvccReaderN` tokens `mvcc.New` gives, all but the compactor's and the apply thread's
(`apply.applyTok`). With every other token, `mvccClosed_rest.law` gives the backend's `Close` the
storage's shares of its open token, as `NewServer`'s own error path does (R-D1). (The `lean` merge,
2026-11-06, the reader tokens: until then of mvcc's `storeReader`s, `rdStockN - nJobRd -
wsLoopN - 64 - 64 - 1 - 1 - 1 - 1`, the monitor's and the apply thread's backend readers retired
among them; those are now the two counted slots `etcdStorage_open.law` hands the server.)
(Per-type stage B2, 2026-11-11, r5 §3.2's row of the store's readers) Also less the gRPC run pool's
raw stock, `srvRevokePoolN` (`srvServeStock`); #102 item 6, 2026-12-22: these and the token until then the compactor's (one
`- 1`) are the requests' readers (`srvReqRdN`), which `run` collects at the stop. The other `- 1` is the apply thread's. (Until per-type stage B3, 2026-11-11, also less the request goroutines' and the
watch service's run slots, 64 each: the gRPC runs now borrow the run pool.) Written
over `backend.rdStockN - 7` (`mvcc.api.mvccReaderN_eq`), not the sealed `mvccReaderN`: a kernel
`whnf` of `mvccReaderN - srvRevokePoolN` unfolds `Nat.sub` on the literal `srvRevokePoolN` step by
step (deep recursion), while `rdStockN` evaluates. -/
abbrev srvKeepRdN : Nat := backend.rdStockN - 7 - srvRevokePoolN - 1 - 1

/-- (#102 item 6, C0, 2026-12-22) The keep has the two readers the hash monitors borrow. -/
theorem srvKeepRdN_two : ∃ m, srvKeepRdN = m + 1 + 1 := by
  refine ⟨srvKeepRdN - 2, ?_⟩
  have hP : srvRevokePoolN = 268435455 := by unfold srvRevokePoolN backend.rdPoolN; omega
  have := backend.rdStockN_val
  unfold srvKeepRdN
  omega

/-- The store's reader tokens the stop counts make all of them: those `NewServer` kept (`srvKeepRdN`), the apply
thread's, and the requests' (`srvReqRdN`). -/
theorem srvKeepRdN_total :
    srvKeepRdN + 1 + srvReqRdN = mvcc.api.mvccReaderN := by
  -- (`srvRevokePoolN` an atom: no `Nat.sub` of a large literal is evaluated)
  have hP : srvRevokePoolN = 268435455 := by unfold srvRevokePoolN backend.rdPoolN; omega
  have := backend.rdStockN_val
  rw [mvcc.api.mvccReaderN_eq]
  unfold srvKeepRdN srvReqRdN
  omega

end defs

section boot
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

-- `memStorRestarted` (the `MemoryStorage` `bootstrappedWAL.MemoryStorage` rebuilds from the WAL's
-- records `σ` and the backend's conf state `cs`): defined in `BaseRestartStor.lean` (restart S3,
-- 2026-11-11, D2 (b)) as that method's proved post (`bootstrappedWAL__MemoryStorage.lean`); until
-- then an opaque here.

-- (hNS H3, 2026-12-07) `srvRowShare` moved down to `InvBoot.lean` (`bootOkK`'s crash-mode `Hpath` names it too).

/-- **The bootstrapped record of a restart** (DRAFT, R2c; `bootOk`'s restart case, L3): `bootOk`
with the changes marked `[R2c]`: no peers (so `RestartNode`), the storage rebuilt from the WAL's
records `σ` (`memStorRestarted`), the cluster's members recovered from the image's buckets at its
committed log `L`, the consistent index loaded at the image's `i` (`γA.m0`, `ciApplying`), the
backend file's data the image `D` (no fresh file's facts: `HD`, `HDr`, `HmEmpty` gone), the
batch lock's resource the first start's, the store's write invariant `mvcc.api.mvccW` (2026-11-03,
the whole-`bootOk` review, T1-B: until then `lateWB`, whose unregistered arm, an empty `Key` bucket, a
restart does not meet; then the alias `lateWBR`, deleted by restart S5, 2026-11-13). Kept as a first start's:
the remotes (`Hrms0`: `bootstrapClusterWithWAL` sets none either), the directory's members (a
static cluster, the plan's scope: the restart contract's premise). (2026-11-03, the whole-`bootOk`
review: the write-back stock `bootLeft N`, the hooks stated once, as `bootOk`.) (Restart S6 B2, 2026-11-14,
decided by etcd-grove-81: three rows copied from `bootOk`, which `NewServer.wp_proofR` needs: the
wrapper's logger the configuration's, the backend file `bFile`, the registration as `mvccWReg`.) -/
def bootOkRK (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64)
    (N : Nat) (dir : w64 → List GoString) (σ : StorContents) (Hs : WalHist) (i : w64) (L : List EntryModel)
    (D : backend.Data) (M : GMap Loc MemStorNamesRec) (b : Loc) (t : Option Fs.Ino)
    (Rw : TRow GF := TRow.triv) (Lk : TLink GF := TLink.triv)
    (Ir : backend.BNames → IProp GF := fun _ => iprop(True)) (hw : Option (WalH GF) := none)
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (γo : Option backend.BNames := none) (rd : Bool := false)
    (Pr : ApplyNames → GMap GoString backend.BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True))
    (HkOk : ApplyNames → backend.BParams → (backend.Data → IProp GF) → Prop := fun _ _ _ => True)
    (qo : Option Qp := none)
    -- (2026-12-14, #92 7694157961; ledger) the consistent index's pair predicate and the batch lock's hook data:
    -- the defaults are the plain restart's (`srvCIP`, `metaTMR`); the saved-CI restart passes `ciSaved gBoot` and
    -- `rtMeta` (`CISaved.lean`, `m1/SaveRtCert.lean`)
    (CIP : ApplyNames → w64 → w64 → w64 → IProp GF := fun γA => srvCIP γ.cl γA.reg γA.dn)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      fun π γB P Ir' Q' => metaTMR γ.cl π γB P Ir' Q')
    -- (etcd-grove#94 pinH interp-reach, 2026-12-16) the round tripper's predicate, as `bootOkK`'s
    (Prt : GoInterface → IProp GF := transport.peerRtOk) : IProp GF :=
  iprop(∃ (bs : bootstrappedServer) (sto : bootstrappedStorage) (bk : bootstrappedBackend)
      (bw : bootstrappedWAL) (bc : bootstrappedCluster) (bv : bootstrappedRaft) (cv : Config)
      (lok : GoInterfaceOk) (γs : MemStorNames) (pv : List Peer) (ps : List w64)
      (rms : List Loc) (cid : w64) (cil : Loc) (γA : ApplyNames)
      (d : mvcc.KBReal),
    -- the records
    "Hb" ∷ b ↦ bs ∗ "Hsto" ∷ bs.storage' ↦ sto ∗ "Hbk" ∷ sto.backend' ↦ bk ∗
    "Hbw" ∷ sto.wal' ↦ bw ∗ "Hbc" ∷ bs.cluster' ↦ bc ∗ "Hbv" ∷ bs.raft' ↦ bv ∗
    -- (the keep-alive stage's K7, 2026-11-01, the user's decision) the peers' round tripper a
    -- `*http.Transport` (`bootstrap`'s `prt`, from `rafthttp.NewRoundTripper`, `bootstrap.go:72`:
    -- `transport.NewTimeoutTransport`'s), which `NewServer` stores in `peerRt` and `LeaseRenew`
    -- forwards a follower's renewal through (`srvPeerRt`)
    -- (T5(b) (i), 2026-12-05) and a round tripper of every network (`transport.peerRtOk`)
    -- (etcd-grove#94 pinH interp-reach, 2026-12-16) at the parameter `Prt`, `transport.peerRtOk` by default (`bootOkK`'s)
    "#Hprt" ∷ Prt bs.prt' ∗
    -- (restart S6, 2026-11-13; D2, approved by the user via etcd-grove-81, 2026-11-12) the WAL
    -- `bootstrapWAL` opened and read (`wal.Open`, `ReadAll`), in its slot (`wal.restartOk`, sealed,
    -- `WalApi.lean`): open, read, its records exactly the files' `σ`, sized, the member's metadata
    -- (the cluster id `#Hcid`'s), the purge right, and `σ`'s read facts (the interface's I1-I4).
    -- Until then `"%HwalR" ∷ ⌜storage.walReady bw.w'⌝ ∗ "Hwalo" ∷ storage.walOpen bw.w' 1`
    -- (2026-10-31), which gave no records, so no source for the durability at the restart's view
    -- (row 3, 2026-11-28, approved by coordinator-E on #50 with F1) at the files' history `Hs`, passed
    -- through (`ReadAll` does not change it), read by the reader (`walRead Hs = some σ`)
    -- (B4-R R10 (W)+(H), 2026-12-06; coordinator-E #50 7456282612, etcd-grove-03 #50 7456297652) at the open's mode
    -- tag `t`: plain (`none`, `bootOkR`), the whole slot as before; crash mode (`some _`), the lent form
    -- `wal.restartOkL` at an open WAL `h` with the area's share: the history handle `walHistH h …` stays with the keep
    -- slot's rows (`srvWalRowT … .handle`), so code never holds the whole `wal.restartOk`
    -- (`wal.restartOkL_bundle` rebuilds it from the three). `h` is the parameter `hw` when one is given (the crash
    -- contract passes the rows' handle, `bootstrapCrashContractK`, and states the tie to the rows outside)
    "Hwal" ∷ (match t with
      | none => wal.restartOk cfg id cid bw.w' σ Hs
      | some _ => ∃ h : WalH GF, ⌜hw = none ∨ hw = some h⌝ ∗ wal.restartOkL cfg id cid bw.w' h σ Hs ∗
          (∃ qp, walAreaHeld h.toWalA qp)) ∗
    -- (D22 S-i, 2026-10-19) the snapshotter (`bootstrapSnapshot`'s `snap.New(lg, cfg.SnapDir())`,
    -- its fields set once), which the transport's snapshot handler and `applySnapshot` use
    -- (restart S6a, approved by the user 2026-11-13 via etcd-grove-81) in the data directory's
    -- snapshot directory (`cfg.SnapDir()`, a function of `DataDir`: `config.snapDirOf`), so that a
    -- restart's snapshotter writes the files of the first start's (wal-link, 2026-11-19, approved
    -- by the user via etcd-grove-03: the directory is the snapshotter's `dir` field, inside
    -- `isSnapshotter`; until then the opaque `snap.snapDBPath bs.ss'` and an equation `Hssp`, a pure
    -- function of the run's location, which made the premise of a cluster of several members
    -- unsatisfiable: `notes/snapdir-crossworld.md`)
    "#Hss" ∷ snap.isSnapshotter bs.ss' (config.snapDirOf cfg.DataDir') ∗
    -- `b.raft`: the raft configuration (as `bootOk`'s, but `RestartNode`'s path: no peers)
    -- (2026-11-03, S2: until then `heartbeat ≠ 0`) the heartbeat as Go computes it
    -- (`bootstrap.go:574`, wrapping)
    -- (restart S6, 2026-11-13, CP2: the restart's configuration `rnRestartCfg`, `InvNodeStart.lean`,
    -- in place of its conjuncts spelled out, which lacked `maxMsg`, `uint.Z cv.MaxSizePerMsg' ≤
    -- 2^20`: both constructions build `b.config` with `raftConfig`, `bootstrap.go:580-592` at the
    -- fork's `2eaeb872b`, whose `MaxSizePerMsg` is `maxSizePerMsg`, 1 MiB, `raft.go:38`, as
    -- `rnStartCfg.maxMsg`'s; checked by
    -- `examples/entsize`'s `TestMaxSizePerMsg`, in `etc/gates.sh`; `rnRestartCfg`'s `peersNil` is
    -- `pv = []`: [R2c] no peers, `bootstrapRaftFromWAL` sets none, so `newRaftNode` calls
    -- `RestartNode`, `len(b.peers) == 0`; `ps` is the cluster's members, `Hmembers`, not peers)
    -- (restart S6 B2, 2026-11-14, decided by etcd-grove-81) the wrapper's logger the configuration's
    -- (`bootOk`'s; Go: `bootstrapRaftFromWAL`'s `lg: cfg.Logger`), for `NodeStartSpecR`'s `zapLoggerOk`
    "%Hraft" ∷ ⌜rnRestartCfg bv cv lok pv ∧ bv.heartbeat' = cfg.TickMs' * W64 1000000 ∧
      bv.lg' = cfg.Logger' ∧
      cv.ID' = id ∧ ps ≠ [] ∧ ps.Nodup ∧ W64 0 ∉ ps ∧
      cv.ID' ∈ ps ∧ γ.vs = ps ∧ srvBootLogOk ps γ.boot⌝ ∗
    "Hc" ∷ bv.config' ↦ cv ∗ "#Hlok" ∷ isLogger lok ∗
    -- (#94 pin32 G1, 2026-12-17) the logger's type: `NewRaftLoggerZap`'s `*zapRaftLogger` (`bootstrap.go:590`
    -- `Logger: NewRaftLoggerZap(cfg.Logger.Named("raft"))`, `zap_raft.go:39-42` its only return), so the pin gate
    -- keys `isLogger`'s calls to that type's methods
    "%Hlty" ∷ ⌜lok.ty = go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.zapRaftLogger.ty⌝ ∗
    "#Hreg" ∷ memStorReg bv.storage' γs ∗
    -- (D19r (B), 2026-10-18) the registry's authority, given empty, back with the new storage
    -- [R2c] (review F3) the registry's authority given at `M`, back with the new storage, a
    -- location not registered before
    "Hrauth" ∷ memStorRegAuth (GMap.insert bv.storage' γs.tuple M) ∗ "%HMn" ∷ ⌜M !! bv.storage' = none⌝ ∗
    -- the storage's lock
    "#Hmlock" ∷ memStorLock bv.storage' γs ∗
    -- [R2c] the storage `bootstrappedWAL.MemoryStorage` rebuilds from the WAL's records `σ`
    -- (`ApplySnapshot` of the WAL snapshot with the backend's `ConfState`, `SetHardState`,
    -- `Append`), in place of the fresh storage's tokens; R2d derives `RestartNode`'s
    -- `restartStorage` from it, as kvdurable's `kd_restartStorage`
    "Hrest" ∷ (∃ cs : ConfStateM, ⌜v3ConfStateIs D cs⌝ ∗ memStorRestarted bv.storage' γs σ cs) ∗
    -- (out_size C3, 2026-11-12; freeze-c2 §4, D5) the rebuilt storage is sized (its ghost flag,
    -- `MemStorNames.sz`): `bootstrappedWAL.MemoryStorage` (`bootstrap.go:741-753`, proved:
    -- `bootstrappedWAL.MemoryStorage.spec` at `sz := true`) holds `NewMemoryStorage`'s dummy,
    -- `ApplySnapshot`'s (data-less) dummy and the `Append`ed entries `ReadAll` decoded from the
    -- files (`srvFiles`, sized: each record a successful `Save` wrote, `storage.walSaveOk` in the
    -- premise, from an object at a content with `entSizeOk`; `pbutil.MustUnmarshalMessage`'s round
    -- trip gives a fresh object at that content, `entBytes` not increased); what `NodeStart`'s
    -- restart branch gives `memStorage_isStorage`'s `hsz`
    "%Hγsz" ∷ ⌜γs.sz = true⌝ ∗
    "Hpeers" ∷ bv.peers' ↦* pv ∗
    -- the cluster
    -- (prove-ps2-bootstage1, 2026-11-23, #34 stage 1, I1-I2: the approved interim claim) `Hrc`'s lock
    -- invariant now holds the cluster's version slot (`rcVerSlot`: `c.version` nil, or read-only and
    -- known); at boot `NewCluster` leaves it nil (`rcLockInv_boot`)
    "#Hcl" ∷ rnClusterOk bc.cl' ∗ "#Hrc" ∷ membership.isRaftCluster bc.cl' ∗
    -- (lease 7(b), 2026-12-09, coordinator-E #84 7554080062: an exception to #92's pause) the members' peer
    -- URLs the directory's (`srvClusterDir`): the request path's plain leader URLs
    "#Hrcd" ∷ srvClusterDir bc.cl' dir ∗
    "#Hcid" ∷ membership.clusterCid bc.cl' cid ∗ "%Hid" ∷ ⌜bc.nodeID' = id⌝ ∗
    -- (D43 M5e, 2026-10-26, the user's decision) its logger, read-only, not nil
    -- (`bootstrapClusterWithWAL`'s `NewCluster` sets `lg` from the configuration's logger): what
    -- `AddMember` and `RemoveMember` log through, `applyConfChange`'s
    "#Hclg" ∷ (∃ lgc : Loc, membership.rcLgAddr bc.cl' ↦□ lgc ∗ zapLoggerOk lgc) ∗
    -- (audit B4a, 2026-10-18) its `versionChanged` field, owned (the cluster not yet shared):
    -- `NewServer`'s `SetVersionChangedNotifier` writes it without the lock, and the cluster's
    -- apply contract `Hisc` (whose `SetVersion` reads it) is for after, the field read-only
    "Hvcn" ∷ (∃ v : Loc, membership.rcVersionChangedAddr bc.cl' ↦ v) ∗
    "#Hrms" ∷ bc.remotes' ↦*□ rms ∗ "#Hrmsi" ∷ ([∗list] m ∈ rms, memberRO dir m) ∗
    -- no remotes: `bootstrapClusterWithWAL` sets none (`bootstrap.go:430-433`), so `NewServer`
    -- calls `AddRemote` never
    "%Hrms0" ∷ ⌜rms = []⌝ ∗
    -- (2026-11-03, the final whole-`bootOk` review's M2: until then `Hdirps`, a fact of the
    -- caller's `dir` and `γ.vs`; a restart's `NewServer`, when one is stated, will take it as a premise, `rafthttp.bootCfg`)
    -- (D21 M2, 2026-10-19) the members' records name each member's own URLs (`dir`, D21b's
    -- deployment fact): `Members()` returns members whose peer URLs are the directory's;
    -- (2026-10-24, rafthttp stage 6d) raft's peers, in order (both sorted by id: `Members()`'s
    -- `MembersByID`, `bootstrapRaftFromCluster`'s peers from `MemberIDs()`)
    -- (F12 (A3), 2026-12-10, coordinator-E #84 7579347796) the recovered members' ids: the boot ids' first
    -- `min i bootLen` (`Recover` loads the `members` bucket; `ps` is the boot voters, `Hraft`'s `γ.vs = ps`, sorted, so
    -- the prefix is sorted); all of `ps` at `bootLen ≤ i` (`srvBootLogOk`'s lengths)
    -- (2026-12-11, ledger "`bootClusterRows.spec` …": until then the persistent `Members()` contract) the
    -- recovered members (`Hmem`'s) the directory's, at those ids (`membersDirOk`)
    "#Hmembers" ∷ ⌜membersDirOk (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem
      (ps.take (min (uint.nat i) γ.boot.length)) dir⌝ ∗
    -- the cluster's apply contract (unit N4, 2026-10-17) at the backend's batch lock and any frozen
    -- hook (its writes: one write-back each, `membershipBackend`'s `LockInsideApply`/`Unlock`, as the
    -- stores', D14f); (D22, 2026-10-23: the backend over every bucket) its writes' effect on the
    -- tracked buckets and its in-memory members (`srvRestOwn`), `SetDowngradeInfo` with the write
    -- right (`srvRestRW`); (D22 receiver epochs, S7e, 2026-10-23) on whichever backend its `be` field
    -- names, which `bootstrap` set to the boot backend and gives owned (`clusterBeOn`: no lock guards
    -- it, the apply thread is its only user); until then for the boot backend's batch lock only.
    -- (prove-ps2-bootstage1, 2026-11-23, #34 stage 1, `notes/bootstrap-proof-plan.md` §7.1 I3) Only
    -- its rows not yet proved (`clusterApplyRest`: `SetVersion`, `UpdateAttributes`,
    -- `SetDowngradeInfo`, the cluster not nil); its `Version`/`ID` rows, the lessor's contract
    -- (`lease.clusterOk`, until then `Hclok`) and the monotone `Version()` (`clusterVersionMono`,
    -- until then `Hcvm`) are proved of `Hrc` (the lock's version slot) and `Hcid`: `ClusterLaws.lean`
    -- (cluster-writers, 2026-12-08, coordinator-E #84 7525570448) the rows themselves no longer here:
    -- proved (`clusterApplyRest_of`, `ClusterLaws.lean`, of the writers' specs); only the cluster not nil
    "%Hclnn" ∷ ⌜bc.cl' ≠ null⌝ ∗
    "HclBe" ∷ clusterBeOnU bc.cl' d.be (membership.memUrls (memBoot γ.boot)) ∗
    -- [R2c] the cluster's in-memory members, recovered from the backend's buckets (`Finalize`'s `cl.Recover`), the image's
    -- members at its committed log `L` (`bkRestAt`), in place of the boot log's
    -- (F12 (A3)) at the applied prefix's members (`restModelAt`; `restModel`'s at `bootLen ≤ i`, `restModelAt_full`)
    -- (2026-12-22) with the apply thread's half of the version field
    "Hmem" ∷ (membership.clusterMem bc.cl' (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem ∗
      membership.clusterVerTie bc.cl' (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).bk) ∗
    -- the consistent index and the apply protocol
    "%Hci" ∷ ⌜bk.ci' = ciIface cil⌝ ∗
    -- (keepfix (c), step 1) the certificate-free triple predicate (step 2: `srvCITriple`); (bootstrap restart
    -- S4-A, 2026-12-02) the pair predicate `srvCIP` (a boot index at raft term 0), the boot ended
    "#HisCI" ∷ isCI cil γA.ci (CIP γA) ∗ "#HbtEnd" ∷ bootEnded γA ∗
    "#Hcons" ∷ inv applyN (consInv γA Rw Lk) ∗
    -- (D43 M5e, 2026-10-26, the user's decision) the backend's hooks, as `NewBackendHooks(cfg.Logger,
    -- ci)` makes them (`bootstrapBackend`, `bootstrap.go:258`): the server's `s.beHooks`, whose
    -- `SetConfState` `applyConfChange` calls, and (D22 J1a) which the snapshot path's
    -- `OpenSnapshotBackend` installs on each new backend (stated once, 2026-11-03)
    "#Hbh" ∷ (∃ lgh : Loc, storage.isBackendHooks bk.beHooks'
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #cil⟩
      lgh) ∗
    -- (2026-11-01: `consInv_alloc`'s state, processed through the stored index `γA.m0.1`; until
    -- then `⟨0, 0, 0, false⟩`, a hidden copy of the literal)
    -- (keepfix-d, Hthr correction, 2026-11-27) the consistent index as Go leaves it: `bootstrapBackend` loads
    -- it (`bootstrap.go:316/324`, `recoverSnapshot` `:537/:542` at the pin 251a430ce), so its value is the
    -- stored index `γA.m0.1` (until then `0`, which a restart's loaded field contradicts)
    -- (AR-9, 2026-12-02, the coordinator's decision, #50: a weakening) loaded (`k = γA.m0.1`) or not
    -- (`k = 0`): `recoverSnapshot`'s recovery without a backend file swaps in the snapshot's backend and
    -- loads nothing (`recoverSnapshot`: `ci.SetBackend(be)`, then `ci.ConsistentIndex()` only `if beExist`), and Go
    -- loads nothing before the apply loop; with the load's supply (`ciLoadSup`: the stored pair a
    -- committed entry and the boot index, `boot_mint`'s), which the loaded state has outright. Until then
    -- `applyThread γA ⟨γA.m0.1, γA.m0.1, W64 0, false⟩`, false of that recovery
    "Hthr" ∷ (∃ k : w64, applyThreadOpt γA qo ⟨k, γA.m0.1, W64 0, false⟩ ∗ ⌜k = γA.m0.1 ∨ k = W64 0⌝ ∗
      ciLoadSup γ.cl γA ⟨k, γA.m0.1, W64 0, false⟩) ∗
    -- (R2c review, F1: the applying index and term are the apply loop's own fields, which
    -- `NewConsistentIndex` leaves at 0 and `SetBackend` does not set: as on a first start)
    "Happ" ∷ ciApplying cil (W64 0) (W64 0) ∗ "Hown" ∷ ciOwner cil bk.be' ∗
    -- (keepfix (c), 2026-11-28, R3/7e, approved) the apply thread's mirror of the raft term field: the seed
    -- `bootstrap.go:726`, the post-catch-up hard state's term
    "Hrt" ∷ ciRaftTerm γA.ci σ.hs.Term' ∗
    -- the boot backend's meta reads: `#HmetaSnap`'s output at the boot open (`boot_create`,
    -- `SnapApplyOpen.lean`: from the fresh keys and payment rights inside `OpenBackend`'s `openPre`,
    -- with `Hm0`), which `bootstrap`, names-only, does not let `NewServer` derive
    -- (2026-11-29, the meta-read fix: a wand the caller pays with one of the backend's reader slots,
    -- `metaSlot` (`mvcc.bkRTx`), which `applyMeta` owns: its `RLock` takes it, its `RUnlock` gives it
    -- back, its unlocked reads hold it with the batch lock's token, and a `Close` takes its open share
    -- back; until then `#Hmeta`, `isMetaBackend bk.be' (⊤ \ ↑applyN) (readView γA)`, persistent,
    -- whose token-free `RLock`/`RUnlock`/reads the real `readTx` does not meet)
    "HmetaB" ∷ (metaSlot d.γB d.P d.be -∗ applyMeta γA bk.be') ∗
    -- (2026-11-29, the meta-read fix) the protocol's physical names carry the boot backend's open
    -- token's names (`bootstrap` makes `γA` as `γ0.withPh (futPhys π0 γB)`, `bootstrapBackend.lean`,
    -- and `futPhys` sets them from `γB`): what a `Close` of the backend needs to take the meta
    -- reader's open share back (`applyMeta_share`)
    "%HγB" ∷ ⌜γA.ph.bopn = d.γB.opn ∧ γA.ph.bcls = d.γB.cls ∧ γA.ph.bn = d.γB ∧ γA.ph.bP = d.P ∧
      -- (I-R; D67 lead 10) the names' meta-read mode, `consInv_alloc`'s
      γA.rd = rd⌝ ∗
    -- (J8a-4, 2026-11-01, the user's decision: `notes/decisions.md`, "J8a-4") the meta reads of a
    -- backend the apply thread opens (`applySnapshot`'s `OpenSnapshotBackend`) at the protocol's
    -- names `π`, over an image whose meta keys are `π.m0`, at its fresh keys and payment rights
    -- (they come back): what `applySnapshot.specSnapM` takes
    "#HmetaSnap" ∷ □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        -- (keepfix (c), R1f) and the raft-term key the one it was opened with
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
        backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
          -- (keepfix (c), R1e) the server's meta-keys resource with the raft-term key
          backend.isBackend γB P W (batchLockInv (γA.withPh π) (TM π γB P Ir' Q')) b -∗ metaSlot γB P b -∗
          applyMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) ∗
    -- the backend of the real instance, with the server's hooks (2026-11-01, J8a-1, approved: and
    -- its parameters `newBackend` configures, well-formed with the batch limit `openLimit cfg`, as
    -- `OpenSnapshotBackend`'s `openPre` requires of a snapshot's backend)
    "%Hbe" ∷ ⌜bk.be' = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be ∧
      mvcc.bridgeParams d.P ∧ ciKeys d.P ∧ storage.hooksParams d.P ∧
      d.P.Wf ∧ d.P.limit = storage.openLimit cfg ∧
      -- (the lease-revoke plan, 2026-10-31) the `Lease` bucket in the table, tracked, no hook
      -- keys: what a revocation's deletions from it take (`mvcc.storeRb`)
      mvcc.leaseParams d.P ∧
      -- (2026-11-02, the backend-auth-split stage, item E of the approved restatements) the alarm
      -- and auth buckets in the table (schema's `Alarm`, `Auth`, `AuthUsers`, `AuthRoles`, of
      -- `MustCreateBackendBuckets`' `AllBuckets`): what `NewAlarmStore` and `NewAuthStore` take of
      -- the buckets they create, so that they are among the backend's ghost names
      d.P.has mvcc.alarmBI ∧ d.P.has mvcc.authBI ∧ d.P.has mvcc.authUsersBI ∧
      d.P.has mvcc.authRolesBI ∧
      -- (2026-11-22, the user's approval, branch `prove-ps2-members`) the membership's buckets in the
      -- table (schema's `Members`, `MembersRemoved`, `Cluster`, which a restart's `bootstrap`'s
      -- `cl.SetBackend` creates again, `MustCreateBackendBuckets`): what `RaftCluster.SetBackend`
      -- and `MustDeleteMemberFromBackend` take of them since they were proved, so that they are among
      -- the backend's ghost names
      d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI⌝ ∗
    -- (2026-11-02, the user's approval, branch `snap-window`) the backend's hooks are the server's
    -- `s.beHooks` (`bootstrapBackend`'s `OpenBackend(cfg, beHooks)`: `bcfg.Hooks = hooks`, which
    -- `New` stores in `b.hooks`): what the merged snapshot's window needs of its commit
    "#HhkAt" ∷ backend.hooksAt d.be (storage.hooksIface bk.beHooks') ∗

    -- (the integration with `construct`, 2026-10-17) what `backend.New` gives (item 6's
    -- `newPostK`, at the server's batch-lock resources: its hooks the server's, so its
    -- `isBackend` names the apply protocol's batch lock), over the image's data `D`, the stopped
    -- file; (2026-11-03, the whole-`bootOk` review) `N + 7` write-back tokens and the open token
    -- (`bootLeft`, A), the batch lock's resource, the first start's `mvccW` (T1-B); and what `bootstrap` adds: the
    -- store's registration right
    -- (B2, bootstrap restart S5, 2026-12-03, the coordinator's decision, #50 7367082983) its reader slots split
    -- for the boot (`bootNewPool`: the pool, a spare slot, the auth share, the stock): `bootstrap` builds the
    -- backend's reader pool itself, for `buildConfStateFromV3store`'s read; until then the raw slots
    -- (`backend.newPostK`), from which `NewServer` built the pool (`boot_storageR`)
    -- (B4-R R4 point 3, Q4) at the open's mode tag `t` (`none` plain, `bootOkR`; `some i0` the crash-mode open's)
    "Hnew" ∷ (match t with
      | none => bootNewPoolM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
          (fun γB => batchLockInv γA (TM γA.ph γB d.P (Ir γB) (Q γB))) (bootLeft N) d.be D none
      | some _ => bootNewPoolM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
          (fun γB => batchLockInv γA (TM γA.ph γB d.P (Ir γB) (Q γB))) (bootLeft N) d.be D t (Pr γA) Hk ∗
          ⌜HkOk γA d.P Hk⌝) ∗
    -- (claim tie step 4, ledger 2026-12-08) the apply thread's half of the backend's claim ghost, at `D`'s claim
    "Hck" ∷ dghostVar γA.ph.ck (DFrac.own (1 : Qp).half)
      (claimOfP d.P D) ∗
    -- [R2c] the file is the image (`srvDiskImage`), at the consistent index `i`
    -- (2026-11-01, the user's decision, "bootOk's boot metadata") the boot data's meta keys are the
    -- protocol's initial ones: the consistent index and term stored in `D`'s `Meta` bucket are
    -- `γA.m0` (what `HmetaB`'s reads return and `batchLockInv γA`'s mirror starts at; a restart's
    -- `D` holds the last commit's)
    "%Hm0" ∷ ⌜metaIs D γA.m0 ∧ γA.m0.1 = i ∧
      -- (keepfix (c), R1f) the raft-term key the protocol's opened one
      metaRaftTermOf D = γA.rk0⌝ ∗
    -- (premise fixes 5, 2026-11-10) no `#Hsz`: the Key bucket's size bound `mvcc.keySized` is proved
    -- (`mvcc.keySized_at`, from bbolt's `rtxSnap_size`); until then assumed here (D22 J1a)
    -- (restart S6 B2, 2026-11-14) in `bootOk`'s form, the sealed `mvccWReg` (by definition `lateReg`)
    "Hlate" ∷ mvcc.api.mvccWReg d.gx ∗
    -- (D22 S-j2, 2026-10-20; an environment assumption the user approved, "D22's environment
    -- assumptions approved") the backend file's directory entry is the server's: nothing else
    -- creates, renames or deletes a file at `<DataDir>/member/snap/db`. `applySnapshot`'s
    -- `storage.OpenSnapshotBackend` renames a received image onto it (`os.Rename`'s axiom takes it)
    -- (S5, 2026-11-18) the claim on that name, naming the backend's file (`backend.bPath`, made of
    -- the stopped image's `srvFiles` file, which the restart's `bootstrap` opens)
    -- (B4-R R4 (G1) = (B1), 2026-12-06, coordinator-E #50 7448393024) at the open's mode tag `t`: plain (`none`,
    -- `bootOkR`), the whole claim as before; crash mode (`some _`), code's half (`srvRowShare`) in the directory `J`:
    -- the slot's rows keep the other half through the restart (the crash law needs it)
    "Hpath" ∷ (match t with
      | none => backend.bPath d.γB.db (config.backendPathOf cfg.DataDir')
      | some _ => ∃ J : Fs.Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J) ∗
    -- (restart S6 B2, 2026-11-14) the backend's file at the backend path (`bootOk`'s; Go: both paths
    -- open the backend in the shared `bootstrapBackend(cfg, haveWAL)` at `cfg.BackendPath()`), for
    -- the snapshot path's `srvSnapRes`
    "#Hbfile" ∷ backend.bFile d.γB (config.backendPathOf cfg.DataDir') ∗
    -- (AR-10 graceful rows, 2026-12-03; coordinator-E #50 7394149881) the data and member directories as a
    -- I-F. The crash store owns the directory names throughout. Plain restart returns the claims.
    "HrDirs" ∷ (match hw with
      | none => srvRestartDirs cfg.DataDir'
      | some _ => ⌜cfg.DataDir'.length < 2 ^ 60⌝) ∗
    -- (I-B; data-r5 lead 9, ledger "The install ticket indexed by the backend's names") the backend names `γo` names,
    -- when given, are the opened backend's: the restart contract states its seam's rows at them
    "%HγBo" ∷ ⌜∀ γ' : backend.BNames, γo = some γ' → d.γB = γ'⌝)
    -- (R-D1, 2026-11-04) no row for the error paths' close: `bootstrappedServer.Close` is
    -- translated and proved (`bootstrappedServer.Close.spec`, one-shot: it takes the backend's whole
    -- open token), and `NewServer`'s proof reassembles what it takes; until then the opaque
    -- `"#Hclose" ∷ □ {{ True }} b.Close() {{ True }}`, false (a second call panics)

/-- (B4-R R4 point 3, Q4, 2026-12-05, decided by etcd-grove-03 #50 7435969234: one source) **The restart's bootstrapped
record at the plain open's tag**: `bootOkRK … none`, the text it had before Q4 (`bootOkR_eq`, `rfl`); the crash
contract's is `bootOkRK … (some i0)`. -/
def bootOkR (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64)
    (N : Nat) (dir : w64 → List GoString) (σ : StorContents) (Hs : WalHist) (i : w64) (L : List EntryModel)
    (D : backend.Data) (M : GMap Loc MemStorNamesRec) (b : Loc)
    (Rw : TRow GF := TRow.triv) (Lk : TLink GF := TLink.triv)
    (Ir : backend.BNames → IProp GF := fun _ => iprop(True)) (rd : Bool := false)
    (Prt : GoInterface → IProp GF := transport.peerRtOk) : IProp GF :=
  bootOkRK cfg γ id N dir σ Hs i L D M b none Rw Lk Ir (rd := rd) (Prt := Prt)

theorem bootOkR_eq (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64)
    (N : Nat) (dir : w64 → List GoString) (σ : StorContents) (Hs : WalHist) (i : w64) (L : List EntryModel)
    (D : backend.Data) (M : GMap Loc MemStorNamesRec) (b : Loc) (Rw : TRow GF) (Lk : TLink GF)
    (Ir : backend.BNames → IProp GF) (rd : Bool := false) :
    bootOkR (GF := GF) cfg γ id N dir σ Hs i L D M b Rw Lk Ir rd =
      bootOkRK cfg γ id N dir σ Hs i L D M b none Rw Lk Ir (rd := rd) := rfl

/-- **`bootstrap`'s contract on a stopped member's data directory** (DRAFT, R2c; L3; a premise, as
`bootstrapContract`): with the configuration's URLs, the storage registry's authority, and the
directory's files holding the WAL's records `σ` and the backend's data `D` (`srvFiles`, with the
claim on the backend path's name; S5: until then also its entry's opaque `pathOwn`) of an image (`imageAt` at `L`, the index `i` between the WAL's snapshot and
commit, the bootstrap log applied), `bootstrap` returns an error, or the record of a restart
(`bootOkR`). (2026-11-03, the whole-`bootOk` review) For the configurations it covers (`bootCfgOk`,
not forcing a new cluster, `bootstrapWALFromSnapshot`'s `ForceNewCluster` rewriting the WAL's log,
`bootstrap.go:628-650`; (wal-link P2) the WAL in the data directory's dedicated WAL directory,
`DedicatedWALDir = srvWalDirOf dd`: `cfg.WALDir()`, `config.go:302-307`, is the dedicated directory
when set, where `srvFiles` places the WAL), a write budget `bootstrap`'s own sessions leave (`N + 7 + bootWB ≤ wbInit`),
and (G, a scope restriction: the restart plan's static cluster) the image's members the boot log's,
at the same peer URLs (what `Members()`, `Hmembers`, reports through `memberDirIs dir`; their names
and client URLs may differ, `publishV3`, `server.go:1828`, updating them once a member has
started). As a first start's, the contract may always return an error, after which `restart3`
does nothing more: it does not promise the restart succeeds (R2c review, second tier 6).
(#7-cmp's Freeze: `imageAt` by the mode, in place; the compaction-mode receipt, RESTART-RCPT, as
`srvDiskImage`'s.) (R6, 2026-11-07: the image as `srvDiskImage`'s, over mvcc's API: the store's part,
`mvccImage` at some image names `γk` and log `A`, with the server's parts; until then `imageAt`
inside the pure premise.)

**The cluster version** (restart S6, 2026-11-13, CP2; decided by etcd-grove-81: derived from the
image, not assumed of the world). `bootstrap`'s `Finalize` runs `cl.Recover`, whose `UnsafeLoad`
reads the `cluster` bucket's version (`ClusterVersionFromBackend`, `semver.MustParse` of the stored
string) and the downgrade record (`DowngradeInfoFromBackend`, a JSON record whose target version must
parse), and then `MustDetectDowngrade(lg, serverVersion, c.version)` panics if the stored version is
above the binary's `major.minor.0` (it truncates the server version to `semver.New(Major, Minor, 0)`
and panics when that is below the stored one: on a `3.8.0-alpha.0` binary, a stored `3.8.1` panics;
`semverAtMostServer`'s docstring; CP2 review, minor (c)) (`api/membership/cluster.go:256-279`, `schema/membership.go:190-240`,
`version/downgrade.go:42-55`, at the fork's `2eaeb872b`). The image's `cluster` bucket is the model's at `L` (`imageRestAt`'s
`bkRestAtL`, `restModel`: `restSetVersion` stores `semverNorm v` of each committed `ClusterVersionSet`
`v`; the only other writer of the bucket, `SetDowngradeInfo`, is a `DowngradeInfoSet`'s), so the contract takes `clusterVerLogOk L`: every such `v` parses
and is not above the server's version (`semverValid`, `semverAtMostServer`), and no committed request is
a `DowngradeInfoSet`. The restart restarts the same binary on the data directory its own earlier
incarnation wrote, so `semverAtMostServer` is about the same version; the restart's caller derives
the premise from the KV invariant's workload fact (`kv_log_verOk`, `SnapRecvFacts.lean`: only the
monitors propose `ClusterVersionSet`, with the minimum of the members' versions, all the binary's), as
`membership.clusterImageOk_restModel`'s callers do. (Until then nothing in the contract excluded
`Recover`'s panic on a newer stored version; the CP2 package's §5 listed it as a world assumption.)

**The WAL's read facts** (restart S6, CP2 review, minor (a), 2026-11-13; a premise since 2026-11-27, the
review of the axiom `bootstrap.wp_proofRestart`, retired 2026-12-28, R2: `notes/axiom-review/bootstrap-restart-walreadfacts.md`). `bootOkR`'s WAL slot (`wal.restartOk`) includes
`walReadFacts σ` (the WAL interface's I1-I4: entries consecutive from the base, the last index within raft's
room `2^61 - 1`, base ≤ commit ≤ last, the snapshot record at the base). `bootstrap` neither establishes
nor checks them, and Go's `ReadAll` does not enforce I3: files whose WAL got a later `Save` of a hard state
with a commit past the last entry make `bootstrap` succeed and raft's `RestartNode` panic (`loadState`,
"commit is out of range"; the reviewer's Go test). So the contract takes them as a premise of the records
`σ`, the caller's, from the stopped image (`srvDiskImageAt`), and `wal.restartOk` passes them on. Until
2026-11-27 the post asserted them for every `σ` that `srvFiles` admits: false of Go.

**The WAL's history passes through; the reader, not the eager fold** (row 3, 2026-11-28, approved by
coordinator-E on #50 with F1; `notes/axiom-review/row3-reader-packet.md`). The files are named at their
history `Hs` (`srvFilesCH`), and the post's `wal.restartOk` holds the WAL open at the same `Hs`, its records
`σ` what Go's `ReadAll` computes (`walRead Hs = some σ`: the snapshot records above the last saved commit
dropped, `ValidSnapshotEntries`), not the eager fold (`walFoldChkFrom walFresh Hs`), which differs from it on
a dangling `SaveSnap` (`examples/axiomcx/row3reader/`); the post no longer asserts the history's index bound
and commit-le (`bootstrap` checks neither; the caller proved them of `Hs`). (F1; R3-31, 2026-11-29) The pre
keeps the reader's fold's commit-le `walCommitLe Hs` (in `walFilesC`): without it the reader and `ReadAll` part
ways (the review's counterexample, the same directory). Until R3-31 it was the eager fold's `walCommitLeFrom
walFresh Hs`, which does not exclude that counterexample once a dangling snapshot record above the final commit
is inserted (`/shared/tmp/r3-review/review.md` F1, Go test `TestR3EagerCommitLe`); the callers prove the reader's
form from `HistReadOk`. `bootstrap` writes no record on this contract's images: its
`catchUpWithBackend` (fork, `bootstrap.go:761`) saves only when the backend's index is above the WAL's commit,
which `i ≤ σ.commit` excludes. (Hardening) A crash just after the WAL's creation (no state record, commit 0)
would send Go to the first-start branch (`wal.Unsaved`, `Discard`): `γ.cl.bootLen ≤ i ≤ σ.commit` excludes
it, the bootstrap log being non-empty (`bootPremiseR`'s members, `ps ≠ []`).

**In the cores' form** (AR-10 graceful, 2026-12-04): the two cases are `bootstrapCrashContract.kept`/`.recover`'s
statements (`InvCrashImage.lean`, whose docstrings say why each conjunct is there), so that the restart's core proves
them (`bootstrapRestartContract_of_core`, `wp_bootstrapRestartContract` in the server `Link`), except that (1) no
`M = ∅` premise: the registered storages' cells `memStorCells M` are lent and given back (the rebuilt storage is not one
of them, `bootRaftBuiltR_fresh`); (2) the snapshot directory's removal counter `monoNatAuthOwn γm 1 c` is lent with the
directory's handle and given back on success (a torn restart's revival takes a `.snap.db` with it and never returns);
in the recovery case its bound is the WAL's base plus one (the caller's own take of the snapshot's file keeps the
raised counter, `snapDir_takeQ`), so the case is satisfiable from the stopped image's row in both its branches. The new
premises are the crash contract's: (B4) a base at index 0 has term 0, the bootstrap log non-empty and the server's,
`snapOpensOk`, the cluster's positive terms, and in the recovery case the old backend's meta keys (`metaIs`, G14) and
file (`D ≠ ∅`) and its stored pair; the caller (`NewServer.wp_proofRG`) proves each from the stopped image and the
raft log invariant.

**The defragmentation names** (row 6b-2, 2026-12-19, coordinator-E #98 7857031620; codex-1 7857005443, 7857093978).
After the carve the snapshot directory's invariant claims every name but the snapshot files and `backend.defragTmpList`
(`db.tmp.<uint32>`, `os.CreateTemp`'s names for the defragmentation's copy); `bootstrapSnapshot`'s cleaner removes
them (`bootstrap.go:261-263`). A graceful stop lends them (`snap.defragTmpOwn`) and gets them back. A crash image's
pinned prefix still holds them inside the invariant's pinned arm. At its end it hands them, in the same ghost step, to the
caller's publication (`snapDirPublish`, inside `snapDirPre`), which puts them in the caller's crash home and gives
the capability `C` the post returns. They are never in a thread's hands, so a crash at any point finds them in an
invariant (the crash-image arm cannot return the raw names: the caller's crash home holds them at fraction 1 from
the publication on). `C` is the caller's: it is whatever the caller's own obligation produces from the names and the
prefix's half marker, so the post claims nothing the caller did not supply (the producers take codex-1's `tmpCell`, the
ticket for the next defragmentation's first `CreateTemp`). `bootstrap` touches none of these names after its cleaner:
`snap.New` (`:284`), the backend's open of `db`, `recoverSnapshot`'s rename of a `.snap.db` onto `db`
(`storage/backend.go:71`), and its defragmentation is off (`:343`, `BootstrapDefragThresholdMegabytes = 0` by
`bootCfgOk`).

**Alarms in the image** (#89 piece E, 2026-12-24; reviewed independently the same day, no counterexample). `D` is related
to `L` by the models that follow an alarm request: its `alarm` bucket is the image of the log's alarm set (`kvAlarms`,
through `imageRestAt`'s `restModel`; until then always empty), and its keys and leases are the fold of what the appliers
let through (`kvMask`): a put, a grant or a transaction with a put logged while `NOSPACE` is raised is refused by the
capped applier (`apply/capped.go`) and counts for nothing. So the contract now also covers a restart on a data directory
that holds alarms, and says that `bootstrap` leaves them there: it reads the alarm bucket nowhere (`NewServer` loads it
later, `NewAlarmStore`). The members and the cluster version it reports do not depend on alarms. Nothing here restricts
the alarms of `L` to `NOSPACE`; the proposers' invariant does (`apply.alarmKindOk`). With `CORRUPT` raised the KV model is
not claimed to be right (the corrupt applier refuses more than `kvMask` drops), so such an image need not match any `L`. -/
def bootstrapRestartContract (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString)
    (Prt : GoInterface → IProp GF := transport.peerRtOk) : IProp GF :=
  iprop((□ ∀ (σ : StorContents) (Hs : WalHist) (i : w64) (L : List EntryModel) (D : backend.Data)
      (M : GMap Loc MemStorNamesRec) (a : WalA GF)
      (γd γm : GName) (c : Nat) (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (rd : Bool) (g : Bool) (C : IProp GF),
    ⌜σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧
      -- (B4) a base at index 0 has term 0 (`bootstrapRaft`'s; the crash contract's)
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      γ.cl.bootLen ≤ uint.nat i ∧
      -- (G13) the bootstrap log not empty; (G12c) the cluster's bootstrap log the server's (the crash contract's)
      0 < γ.cl.bootLen ∧ γ.cl.bootLen = γ.boot.length ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      -- (2026-11-03, the final whole-`bootOk` review's M1) bbolt opens the backend file (else
      -- `newBackend`'s `lg.Panic`); (AR-10 graceful, 2026-12-04) and a torn restart's revival opens a `.snap.db`
      -- (`snapOpensOk`, the crash contract's: the files' form, `srvFilesRTA`, does not say they are not torn)
      storage.dbOpensOk ∧ storage.snapOpensOk ∧
      N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot L).mem.lookup f).map apply.MemberM.peerURLs =
        ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      -- (#84 (ii), 2026-12-05) and voters (`committed_voters`: the lock invariant's `allVoters` at `Finalize`)
      membership.allVoters (restModel (W64 0) γ.boot L).mem ∧
      -- (restart S6, 2026-11-13, CP2) the image's committed log's cluster requests are ones `Recover` accepts
      (clusterVerLogOk L ∧
        -- (F12, 2026-12-10, #84 7579604207) the rest model's buckets at the log an image of its members
        membership.clusterImageOk (restModel (W64 0) γ.boot L).bk (restModel (W64 0) γ.boot L).mem) ∧
      -- (A-1, 2026-11-28) the hard state's term is non-zero when the index is
      (uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
      -- (B2, bootstrap restart S5, 2026-12-03) the thread bound within the backend's reader pool
      threadBound GF ≤ backend.rdPoolN⌝ -∗
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot i L D ∧ imageStOk (kvModel γk A) (crevOf γk A) ∧ mvcc.svKeyOk D⌝ ∗
      mvcc.api.mvccImage D (kvModel γk A) (crevOf γk A) u) -∗
    -- (keepfix-d) the stored term is the committed term of the stored index (T10's `bkTermRow`)
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        -- (AR-10 graceful, 2026-12-03/04) the registered storages' cells: the rebuilt storage is not one of them
        -- (`bootRaftBuiltR_fresh`), given back on success
        bootCfgRO cfg U ∗ memStorRegAuth M ∗ memStorCells M ∗
        -- the files at the named area `a`, nothing purged, maybe torn (`srvFilesRTA`), the area's share, and the
        -- cluster's positive committed terms (`bootstrapBackend`'s)
        srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) ∗ srvTermPos γ.cl ∗
        -- the data and member directories, lent (`bootOkR`'s `HrDirs` gives them back)
        srvRestartDirs cfg.DataDir' ∗
        -- (AR-10 graceful, 2026-12-04; the crash contract's) the member's snapshot directory's handle, at its images
        -- and removal counter `γm`, the counter's authority at most the backend's index plus one: what a torn
        -- restart's revival takes a `.snap.db` with; given back on success
        (⌜γ.snapLoc id = some γd ∧ c ≤ uint.nat i + 1⌝ ∗
          -- (F1 option 2, 2026-12-04) the prefix's handle (a crash image's) or the open one (a graceful stop's)
          -- (row 6b-2, 2026-12-19) a crash image's pinned handle with the caller's publication `C` (`g = false`),
          -- or a graceful stop's open handle with the defragmentation names (`g = true`)
          (⌜g = false⌝ ∗ snapDirPre (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
              (fun j => monoNatLbOwn γm (uint.nat j + 1)) C ∨
            ⌜g = true⌝ ∗ snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
              (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗ snapDirAll γd ∗
              snap.defragTmpOwn (config.snapDirOf cfg.DataDir')) ∗
          monoNatAuthOwn γm 1 c) ∗
        -- (B2) the boot thread's token, lent and given back
        threadTok ∗
        -- (d6 §13.10) the caller's link (its boot part) and row (at every backend's names): `bootstrap` puts
        -- the link into the apply protocol's invariant and the row into the boot backend's batch-lock resource
        Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ bootOkR cfg γ id N dir σ Hs i L D M b (Lk := Lk) (rd := rd) (Ir := Ir) (Prt := Prt) ∗
          memStorCells M ∗ monoNatAuthOwn γm 1 c ∗
          snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
            (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗ snapDirAll γd ∗
          -- (row 6b-2) the crash image's: what the caller's publication gave at the prefix's end; the graceful
          -- stop's: the defragmentation names it lent
          (⌜g = false⌝ ∗ C ∨ ⌜g = true⌝ ∗ snap.defragTmpOwn (config.snapDirOf cfg.DataDir'))) }}) ∗
  -- the `.snap.db` recovery (R3-34; `bootstrapCrashContract.recover`'s, with the changes of the first case)
  (□ ∀ (σ : StorContents) (Hs : WalHist) (i : w64) (D : backend.Data) (j : w64) (Ls : List EntryModel)
      (Ds : backend.Data) (M : GMap Loc MemStorNamesRec) (R' : IProp GF) (a : WalA GF)
      (γd γm : GName) (c : Nat) (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (rd : Bool) (g : Bool) (C : IProp GF),
    ⌜uint.nat i < σ.b ∧ uint.nat j = σ.b ∧
      -- (G14) the old backend's meta keys at its stored term: `bootstrapBackend` opens it before the recovery
      (metaIs D (i, metaTermOf D) ∧ mvcc.svKeyOk D) ∧
      walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧ γ.cl.bootLen = γ.boot.length ∧
      -- (G12b) the bootstrap log inside the snapshot
      γ.cl.bootLen ≤ σ.b ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧ storage.snapOpensOk ∧
      N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot Ls).mem.lookup f).map apply.MemberM.peerURLs =
        ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      -- (#84 (ii), 2026-12-05) and voters (`committed_voters`: the lock invariant's `allVoters` at `Finalize`)
      membership.allVoters (restModel (W64 0) γ.boot Ls).mem ∧
      (clusterVerLogOk Ls ∧
        -- (F12, 2026-12-10, #84 7579604207) the rest model's buckets at the log an image of its members
        membership.clusterImageOk (restModel (W64 0) γ.boot Ls).bk (restModel (W64 0) γ.boot Ls).mem) ∧
      (uint.nat j = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
      -- (G7) the backend file exists
      D ≠ ∅ ∧
      threadBound GF ≤ backend.rdPoolN⌝ -∗
    -- (G14) the old backend's stored pair committed, or its index `0`
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot j Ls Ds ∧ imageStOk (kvModel γk A) (crevOf γk A) ∧ mvcc.svKeyOk Ds⌝ ∗
      mvcc.api.mvccImage Ds (kvModel γk A) (crevOf γk A) u) -∗
    -- (keepfix-d) the snapshot file's stored term is the committed term of its index
    (⌜j = W64 0⌝ ∨ srvCIPair γ.cl j (metaTermOf Ds)) -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth M ∗ memStorCells M ∗
        srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) ∗ srvTermPos γ.cl ∗
        -- (AR-7) the snapshot's file, sealed with the taker's `R'` (returned on success)
        storage.snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) Ds R' ∗
        srvRestartDirs cfg.DataDir' ∗
        -- (AR-10 graceful, 2026-12-04) the handle as the first case's, the counter at most the WAL's base plus one
        -- (the revival takes above it); given back on success
        (⌜γ.snapLoc id = some γd ∧ c ≤ σ.b + 1⌝ ∗
          -- (F1 option 2, 2026-12-04) the prefix's handle (a crash image's) or the open one (a graceful stop's)
          -- (row 6b-2, 2026-12-19) a crash image's pinned handle with the caller's publication `C` (`g = false`),
          -- or a graceful stop's open handle with the defragmentation names (`g = true`)
          (⌜g = false⌝ ∗ snapDirPre (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
              (fun j => monoNatLbOwn γm (uint.nat j + 1)) C ∨
            ⌜g = true⌝ ∗ snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
              (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗ snapDirAll γd ∗
              snap.defragTmpOwn (config.snapDirOf cfg.DataDir')) ∗
          monoNatAuthOwn γm 1 c) ∗
        threadTok ∗
        -- (d6 §13.10) the caller's link and row, as the first case's
        Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ bootOkR cfg γ id N dir σ Hs j Ls Ds M b (Lk := Lk) (rd := rd) (Ir := Ir) (Prt := Prt) ∗ R' ∗
          memStorCells M ∗ monoNatAuthOwn γm 1 c ∗
          snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
            (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗ snapDirAll γd ∗
          -- (row 6b-2) the crash image's: what the caller's publication gave at the prefix's end; the graceful
          -- stop's: the defragmentation names it lent
          (⌜g = false⌝ ∗ C ∨ ⌜g = true⌝ ∗ snap.defragTmpOwn (config.snapDirOf cfg.DataDir'))) }}))

/-- (row 6b-2, 2026-12-19) **The restart contract's handle, as the core takes it**: the arm tag `g` picks the core's
capability (`cond g T C`: the prefix's publication's `C`, or the lent names `T`), with the bare handle for the torn law
and the take. -/
theorem snapDirArm_split (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF)
    (g : Bool) (C : IProp GF) :
    (⌜g = false⌝ ∗ snapDirPre sd γd img Rm C ∨ ⌜g = true⌝ ∗ snapDirInvH sd γd img Rm ∗ snapDirAll γd ∗
        snap.defragTmpOwn sd) ⊢
      snapDirInvB sd γd img Rm ∗
        (snapDirPre sd γd img Rm (cond g (snap.defragTmpOwn sd) C) ∨
          snapDirReopen sd γd img Rm (cond g (snap.defragTmpOwn sd) C)) := by
  iintro (⟨%hg, H⟩ | ⟨%hg, #H, Ha, HT⟩)
  · subst hg
    simp only [Bool.cond_false]
    icases snapDirPre_bare sd γd img Rm C $$ H with ⟨#Hb, H⟩
    iframe Hb
    ileft; iexact H
  · subst hg
    simp only [Bool.cond_true]
    ihave #Hb := snapDirInvH_bare sd γd img Rm $$ H
    iframe Hb
    iright; iunfold snapDirReopen; iframe H Ha HT
    iintro HT; iexact HT

/-- (row 6b-2) **A graceful restart's handle as the contract's `g = true` arm.** -/
theorem snapDirArm_grace (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF)
    (C T : IProp GF) :
    snapDirInvH sd γd img Rm ∗ snapDirAll γd ∗ T ⊢ (⌜true = false⌝ ∗ snapDirPre sd γd img Rm C ∨ ⌜true = true⌝ ∗
      snapDirInvH sd γd img Rm ∗ snapDirAll γd ∗ T) := by
  iintro H; iright; iframe H; ipureintro; rfl

/-- (row 6b-2) **The core's capability back as the contract's arm.** -/
theorem snapDirArm_join (g : Bool) (C T : IProp GF) :
    cond g T C ⊢ (⌜g = false⌝ ∗ C ∨ ⌜g = true⌝ ∗ T) := by
  cases g
  · simp only [Bool.cond_false]; iintro H; ileft; iframe H
  · simp only [Bool.cond_true]; iintro H; iright; iframe H

end boot

/-- **A restarted incarnation's names agree with the stopped one's where the cluster sees them**
(see the file header): raft's names, the KV names wherever the KV invariant reads them
(`kvCongr`, R2d-1, Q8 (a), 2026-11-06: so the restarted member reuses the cluster's `kvInvOff`,
`kvInv_restartNames`; until then the state's variable, the model and `c0` only), and the claims'
map and prefix of the request ids. -/
def restartNames [GooseExts] (ρ ρ' : ReqNames) : Prop :=
  ρ'.rd.raft = ρ.rd.raft ∧ kvCongr ρ.rd.kv ρ'.rd.kv ∧
    ρ'.ids.issued = ρ.ids.issued ∧ ρ'.ids.pfx = ρ.ids.pfx

/-- The restarted names' state variable is the stopped one's. -/
theorem restartNames_st [GooseExts] {ρ ρ' : ReqNames} (h : restartNames ρ ρ') :
    ρ'.rd.kv.st = ρ.rd.kv.st := h.2.1.1.symm

/-- The restarted names' KV model is the stopped one's. -/
theorem restartNames_kvModel [GooseExts] {ρ ρ' : ReqNames} (h : restartNames ρ ρ') :
    kvModel ρ'.rd.kv = kvModel ρ.rd.kv := by
  obtain ⟨-, h2, h3, h4, -⟩ := h.2.1
  funext L; unfold kvModel kvFold; rw [h2, h3, h4]

section restartKV
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **A restarted member reuses the cluster's KV invariant** (R2d-1, Q8 (a), the Scope's easy
probe): `kvInvOff` reads only the fields `restartNames` keeps (`kvCongr`, `kvInv_congr`). -/
theorem kvInv_restartNames (γs : ServerRaftNames) {ρ ρ' : ReqNames} (h : restartNames ρ ρ') :
    kvInvOff (GF := GF) γs ρ'.rd.kv = kvInvOff γs ρ.rd.kv :=
  (kvInv_congr γs _ _ h.2.1).symm

end restartKV

section stopG
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **`s.HardStop()` at any escrow** (etcd_safe P5, 2026-11-26, `notes/etcd-dist-p5s.md` §2.1;
`EtcdServer.HardStop.wp_proofG`): `EtcdServer.HardStop.spec` with the stop right's escrow a parameter `Img`,
which the stop takes out of `done`'s invariant. `HardStop.spec` is its instance at the stopped member's image
(`srvStopRight_eq_G`). At a lent start the escrow is the stop's leftovers `srvStopLeft` (`Start.spec`'s
`IL`), which `memberUpAt` leaves unnamed: there the
process exits after the stop and the next generation's image comes back through the crash (design §4.3, row
P3′); what the shutdown keeps for that crash is the crash-aware `run`'s (`notes/etcd-dist-p5s.md` §2.2), not
`HardStop`'s, which only signals and waits. (G2 keep mode, 2026-12-02) Also at any stop request `SR`, the stop
bag's predicate (`srvStopRightG`'s; `srvStopReqK true … γn.wal.stop` in keep mode at a start that is not lent):
`HardStop` only sends it. -/
abbrev EtcdServer.HardStop.specG : Prop :=
  ∀ (s : Loc) (γg : GoNames) (E : apply.AEnv GF) (ρ : ReqNames) (dd : GoString) (Img SR : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvStopRightG s γg E ρ dd Img SR ∗ SR }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"HardStop")) (Val #()))
  {{ RET #(); Img }}

end stopG

end EtcdGrove
end Perennial
