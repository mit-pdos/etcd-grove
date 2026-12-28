/-
**A member's data directory after a machine crash: the server's vocabulary** (etcd-dist D6, spec
phase, 2026-11-24; `notes/etcd-dist-d6.md`). Lean-first (no Rocq counterpart). Statements only: the
definitions here are what `NewServer.specC` (`Spec/.../etcdserver/NewServerCrash.lean`) and the
member's generation (`dist/crash/MemberGen.lean`) are written in; nothing here is proved yet.

The graceful restart's image (`srvDiskImageAt`, `InvRestart.lean`) is what a stop in the same process
leaves. A crash leaves a different one, in four ways (each a row of `notes/etcd-dist-d6.md` §2):

* **The consistent index may be above the WAL's commit** (`restart-vs-crash.md`, Q1(c)): the apply
  thread commits the backend (synced) in parallel with the raft loop's `Save`, and a commit-only
  `Save` is not synced. So `i ≤ σ.commit` (`wal.stopImage`'s) is dropped, and `i` is bounded by the
  cluster's committed log instead (the image's `srvRLogLb ρ.rd.raft A` with `uint.Z i = ai0 + |A|`, as
  in the graceful image). (T10 restatement, 2026-11-25, approved by coordinator-E on #50, comment
  2026-11-25T15:22:46Z, item 2; ledger 2026-11-25 "T10" and "`srvCrashImageAt` misses three crash images")
  `σ.b ≤ i` is dropped too (the received-snapshot window, `snapRowB2`), and so is `bootLen ≤ i` (a
  backend commit inside the bootstrap batch, or none yet); (AR-11, 2026-12-03) the contract's first case
  asked it again; (F12 (A1), 2026-12-10) no longer: the first case covers such an image (CS-26 closed for it).
* **The stored `confState` may be one conf change ahead** of the stored index (`confRowW`: a timer
  commit between a conf change's `SetConfState` and its `LockInsideApply`).
* **The WAL's read facts are carried, not trusted**: `walReadFacts σ` (I1-I4, trusted inside
  `bootstrapRestartContract` until the WAL's C6) is a fact of the crash image (`wal.crashImageR`), which
  the crash lemma derives from the WAL's crash image (`walImg`), so the contract below takes it as a
  premise instead of promising it.
* **The id's vacancy is unarmed** (`nodeVacant`, what raft's `nodeCrash`/`readyCrashEnter` give back),
  where the graceful stop leaves it armed (`nodeVacantA`); `nodeVacant_arm` re-arms it at the boot.
* **The storage registry is the new generation's** (any `M`, in practice `∅` at a fresh registry
  name: the old generation's `MemoryStorage` locations died with its heap).

The rest is `srvDiskImageAt`'s: the backend's image of a committed prefix, the membership at `i`,
the files (`srvFilesC`, `SrvCrash.lean`: since P8, 2026-11-25, the WAL's files as a crash leaves them,
`walFilesC`, `srvFiles` without the WAL's synced mark, which a crash does not raise; the graceful
`srvFiles` gives it, `srvFiles_srvFilesC`; the bbolt file; made by the crash lemma from the
file extension's crash rest), and the snapshot directory's invariant at the new generation, with its
crash token (`snapDirKeep`, D-T7-2), which `NewServer.specC` returns for the generation's next crash.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirKeepR
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRestart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvCrash
public import Spec.os.OpenFileTruncS
public import Proof.go_etcd_io.etcd.server.v3.storage.WalHistLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

/-! ## Durable paths (moved from `SrvKeep.lean`, B4-R 2026-12-05: the keep-form image names them) -/

section durPaths
open Fs backend
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- **The components `cs` lead durably from the directory `j` to `J`** (persistent): each component's claim
at a discarded fraction, naming the next directory, with the crash promise that every crash leaves the
name naming it. -/
def osSpineDur : Ino → List GoString → Ino → IProp GF
  | j, [], j' => iprop(⌜j = j'⌝)
  | j, c :: cs, j' => iprop(∃ (h : NamesH) (J : Ino), osNames j (.only [c]) DFrac.discard h ∗
      ⌜h.cur !! c = some (.dir J)⌝ ∗ nameCrash h j c (· = some (.dir J)) ∗ osSpineDur J cs j')

/-- **The path `p` names the directory `J` durably** (persistent; `osPathS` with a durable spine). -/
def osPathDur (R : Roots) (p : GoString) (J : Ino) : IProp GF :=
  iprop(∃ (r : GoString) (j0 : Ino) (cs : List GoString),
    ⌜RootsOk R ∧ (r, j0) ∈ R ∧ (∀ c ∈ cs, NameOk c) ∧ p = joinPath r cs⌝ ∗ osSpineDur j0 cs J)

theorem osSpineDur_nil (j j' : Ino) : osSpineDur (GF := GF) j [] j' = iprop(⌜j = j'⌝) := by
  simp only [osSpineDur]

theorem osSpineDur_cons (j : Ino) (c : GoString) (cs : List GoString) (j' : Ino) :
    osSpineDur (GF := GF) j (c :: cs) j' = iprop(∃ (h : NamesH) (J : Ino),
      osNames j (.only [c]) DFrac.discard h ∗ ⌜h.cur !! c = some (.dir J)⌝ ∗
      nameCrash h j c (· = some (.dir J)) ∗ osSpineDur J cs j') := by
  simp only [osSpineDur]

instance osNames_discard_persistent (j : Ino) (N : NameSet) (h : NamesH) :
    Persistent (osNames (GF := GF) j N DFrac.discard h) := by
  unfold osNames; split
  · infer_instance
  · unfold gElem; letI := (gooseOsGS (GF := GF)).osAllG; infer_instance

instance osSpineDur_persistent (j : Ino) (cs : List GoString) (j' : Ino) :
    Persistent (osSpineDur (GF := GF) j cs j') := by
  induction cs generalizing j with
  | nil => rw [osSpineDur_nil]; infer_instance
  | cons c cs ih =>
    rw [osSpineDur_cons]
    haveI : ∀ J, Persistent (osSpineDur (GF := GF) J cs j') := ih
    infer_instance

instance osPathDur_persistent (R : Roots) (p : GoString) (J : Ino) :
    Persistent (osPathDur (GF := GF) R p J) := by
  unfold osPathDur; infer_instance

end durPaths

/-! ## The restart's drop record keeps the files' facts (B4-R check c2; moved from dist/crash's `CrashImageK.lean`,
B4R-W11, 2026-12-06) -/

section c2
variable [GooseExts]

/-- **c2**: the files' facts at `Hs` give them at `walRestartHist Hs`, for the durable state `RecordSnapshotDrop`
leaves (its history read back as `walRestartHist Hs`, metadata and flag unchanged, entries sized). -/
theorem walFilesFactsC_restartHist {id cid : w64} {σ : StorContents} {Hs : WalHist} {d d' : WalDur}
    (h : walFilesFactsC id cid σ Hs d) (hH : walSrvHist d'.H = walRestartHist Hs)
    (hm : d'.metadata = d.metadata) (hs : d'.sized = true) (he : walEntsSized d'.H) :
    walFilesFactsC id cid σ (walRestartHist Hs) d' := by
  obtain ⟨-, h2, h3, h4, h5, h6, -, -, h9⟩ := h
  exact ⟨hH, by rw [walRead_restartHist]; exact h2, (walCommitLe_restartHist Hs).2 h3,
    walCommitMono_restartHist h4, walIdxLe_restartHist.2 h5, hm.trans h6, hs, he, SnapPos_restartHist h9⟩

/-- (B4R-W12) The converse of `walCommitMono_restartHist`: the drop record only appends, and `walCommitMono` is closed
under prefixes. -/
theorem walCommitMono_of_restartHist {I : WalHist} (h : walCommitMono (walRestartHist I)) : walCommitMono I := by
  unfold walRestartHist at h
  split at h
  · intro j hj
    have := h j (by simp only [List.length_append, List.length_singleton]; omega)
    rw [List.getElem_append_left hj, List.take_append_of_le_length (Nat.le_of_lt hj)] at this
    exact this
  · exact h

end c2

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

-- (AR-10 graceful rows, step 4, 2026-12-03) `srvFilesRTA`, `srvFilesRA_RTA` and `srvFilesRTA_CHA` moved to
-- `InvRestart.lean`, below `srvFilesRA`: the graceful image and contract take the files in that form too.

-- (AR-10 graceful rows, 2026-12-03) `bootFs.restartDir` and `srvRestartDirs` moved to `InvBoot.lean`, below
-- `bootOk` and `bootOkR`, which carry the latter.

/-- **The WAL's slot of a crash image** (D6; `wal.stopImage` without `σ.b ≤ i ≤ σ.commit`, with the
WAL's read facts): the records `σ` hold the durable state `S` (`StorageHoldsHF`), they meet the WAL
interface's I1-I4 (`walReadFacts`), the records' snapshot certificate, and a committed log reaching
the records' base that the durable state's log agrees with. (T10, 2026-11-25: `wal.crashImage` until
then, with `σ.b ≤ i`; the snapshot's position relative to the backend's index is `snapRowB2`'s.) -/
def wal.crashImageR (cl : Cluster) (S : RaftState) (σ : StorContents) : IProp GF :=
  iprop(⌜StorageHoldsHF S σ ∧ walReadFacts σ⌝ ∗ walSnapCert cl σ ∗
    (∃ l', isCommittedLogLb cl l' ∗ ⌜σ.b ≤ l'.length ∧ DurAgrees S l'⌝))

/-- **The membership row of a crash image** (T10, 2026-11-25; ledger "the backend's stored `confState`
can be one conf change ahead of its stored index"): the backend's stored `confState` is the
configuration at the stored index `i`, or at `i + 1` (a conf change's `SetConfState` runs before the
change's `LockInsideApply` moves the consistent index; a commit in between, from the backend's timer,
stores the new `confState` with the old index; `nonissues/etcd-confstate-ahead-of-consistent-index.md`).
(F12, 2026-12-10, #84 7579148389, approved by coordinator-E; ledger "`confRowW` misses the bootstrap batch") or,
inside the bootstrap batch (`i < bootLen`), the boot-pending prefix `bootPfx cl i` (as raft's bp8): Go applies the
bootstrap log one `AddMember` per conf entry (`applyConfChange`, `server.go`), each in its own `LockInsideApply`
cycle, so a commit between two of them (the backend's timer) stores a `members` bucket holding only the first `i`
boot voters (`restBootBk`'s bucket is empty at `i = 0`); raft's configuration at every index is the whole boot
configuration, so neither case above holds there. -/
def confRowW (cl : Cluster) (i : w64) (D : backend.Data) (m : Membership) : IProp GF :=
  iprop(⌜∀ cs, v3ConfStateIs D cs → confStateIs cs m⌝ ∨
    (∃ m' : Membership, confAt cl (uint.nat i + 1) m' ∗ ⌜∀ cs, v3ConfStateIs D cs → confStateIs cs m'⌝) ∨
    ⌜uint.nat i < cl.bootLen ∧ ∀ cs, v3ConfStateIs D cs → confStateIs cs (bootPfx cl (uint.nat i))⌝)

/-- **Member `id`'s data directory after a crash, at the request names `ρ` of the incarnation that
wrote it** (D6; see the file header): `srvDiskImageAt` with the id's vacancy unarmed, the WAL's slot
`wal.crashImageR` (no `σ.b ≤ i ≤ σ.commit`; the read facts carried), any storage registry `M`, and
(T10, 2026-11-25) no `bootLen ≤ i`, the membership row `confRowW` and the snapshot row `snapRowB2`; and
(D-T7-2, 2026-11-25, approved by coordinator-E on #50, 15:22:46Z items 3-5; ledger "`srvCrashImageAt` misses
three crash images and drops a crash token") the snapshot directory's invariant with its crash token
(`snapDirKeep`, not only the handle `snapDirInvH`), which the next generation's crash law needs; (F1 option 2,
2026-12-04, #50 7422122844, approved by etcd-grove-03 7422252074) and the restart prefix's handle (`snapDirPre`, the
crash law's: the claim's history pinned), a separate conjunct at the same names, which goes with the image to
`NewServer` (not to the keep slot: it need not survive a crash). -/
def srvCrashImageAt (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) (S : RaftState)
    (σ : StorContents) (i : w64) (A : List EntryModel) (D : backend.Data) (m : Membership)
    (M : GMap Loc MemStorNamesRec) : IProp GF :=
  iprop(nodeVacant γ.cl id ∗ raftState γ.cl id S ∗
    ⌜ρ.rd.raft.raft = γ ∧ ρ.rd.kv.c0 = W64 0⌝ ∗ srvRLogLb ρ.rd.raft A ∗
    ⌜uint.Z i = uint.Z ρ.rd.raft.ai0 + A.length ∧
      -- (D3, 2026-12-07, #84 7469099951) at index 0 the db may lack the alarm bucket (a crash between restoreAlarms'
      -- commit and the next keeps NewAuthStore's data; Go's restart recreates it)
      (imageRestAt ρ.rd.kv γ.boot i (ρ.rd.raft.pre ++ A) D ∨
        (i = W64 0 ∧ D.lookup go!"alarm" = none ∧
          imageRestAt ρ.rd.kv γ.boot i (ρ.rd.raft.pre ++ A) (D.insert go!"alarm" ∅))) ∧
      imageStOk (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) ∧
      -- (claim tie A3 G2(a), 2026-12-08) the stored claim is its log's (beside `imageRestAt`)
      (claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρ.rd.kv (ρ.rd.raft.pre ++ A) ∧ mvcc.svKeyOk D)⌝ ∗
    (∃ u : Bool, mvcc.api.mvccImage D (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) u) ∗
    -- (keepfix (c) step 1, 2026-11-28) the stored pair is a committed entry, or the index 0 (`srvDiskImageAt`'s
    -- row; from the backend image's `bkTermRow` and the committed prefix, `srvRLogLb_ciPair`)
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) ∗
    confAt γ.cl (uint.nat i) m ∗ confRowW γ.cl i D m ∗
    wal.crashImageR γ.cl S σ ∗
    (letI : MemStorReg GF := ⟨γ.reg⟩; memStorRegAuth M) ∗
    -- (item 3, 2026-11-28, approved by coordinator-E on #50 22:57:17Z) as `srvDiskImageAt`'s
    (∃ Hs : WalHist, srvFilesCH dd id σ Hs D ∗ walDanglingValid γ.cl (γ.snapLoc id) Hs) ∗
    (∃ (γd γm : GName) (c : Nat),
      ⌜γ.snapLoc id = some γd⌝ ∗ snapRowB2 γ dd σ i γd c ∗
      snapDirKeepR (config.snapDirOf dd) γd (srvImageM γ)
        (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗
      -- (F1 option 2, 2026-12-04) the prefix's handle: the claim's history pinned until `bootstrapSnapshot` has cleaned
      -- (row 6b-2, 2026-12-19) with its publication of the defragmentation names, at some capability
      (∃ C : IProp GF, snapDirPre (config.snapDirOf dd) γd (srvImageM γ)
        (fun j => monoNatLbOwn γm (uint.nat j + 1)) C) ∗
      monoNatAuthOwn γm 1 c))

/-- **The snapshot directory's invariant with its crash token, as a restart returns it** (D-T7-2,
2026-11-25): `srvCrashImageAt`'s `snapDirKeep`, at the member's directory names `γd` and some removal
counter `γm`; `NewServer.specC`'s post gives it back (the server keeps only the handle), for the
generation's crash frame (`srvSnapKeepK`). -/
def srvSnapKeep (γ : SrvRaft) (id : w64) (dd : GoString) : IProp GF :=
  iprop(∃ γd γm : GName, ⌜γ.snapLoc id = some γd⌝ ∗
    snapDirKeepR (config.snapDirOf dd) γd (srvImageM γ)
      (fun j => monoNatLbOwn γm (uint.nat j + 1)))

/-- (row 6b-2, 2026-12-19) **`srvSnapKeep` without the crash reader** (`snapDirKeep`): a plain first start's keep row
(`srvKeepRowP`), whose snapshot part no crash reads; the plain first start keeps the defragmentation names whole
(`srvStop.imagePart`), so it has no crash home to read. -/
def srvSnapKeepB (γ : SrvRaft) (id : w64) (dd : GoString) : IProp GF :=
  iprop(∃ γd γm : GName, ⌜γ.snapLoc id = some γd⌝ ∗
    snapDirKeep (config.snapDirOf dd) γd (srvImageM γ)
      (fun j => monoNatLbOwn γm (uint.nat j + 1)))

/-- **Member `id`'s data directory after a crash** (`srvCrashImageAt` at some witnesses). -/
def srvCrashImage (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) : IProp GF :=
  iprop(∃ (S : RaftState) (σ : StorContents) (i : w64) (A : List EntryModel)
      (D : backend.Data) (m : Membership) (M : GMap Loc MemStorNamesRec),
    srvCrashImageAt γ ρ id dd S σ i A D m M)

end defs

/-! ## The image in keep form (B4-R design (d), `notes/etcd-crash-b4r.md` §3.1, §R1; moved from the draft
`dist/crash/CrashImageK.lean` 2026-12-05, per the one-spec plan: `srvMemberDir`'s `gen … crashed` case names them)

`srvCrashImageAt`'s files row (`srvFilesCH`: plain `walFilesC` and `fileHolds`, which no crash lemma consumes)
replaced by the rows that survive a crash: the WAL area's files with its crash rows, the settled durable backend file
and its name `db` with the name's crash promise. -/

namespace bkImage
open backend

/-- **The backend's stored term is the term of the committed entry at its stored index** (T10s3b-12,
`notes/keepguard-optD/t10-t4-impact.md` §3 item 6): of the last entry of the committed prefix `A` the image
is of (`A`'s indices run `ai0 + 1 … i`, so its last entry is the one at `i`). Vacuous for `A = []` (`i = ai0`:
the data this incarnation booted from, whose term row is the crash image's, §3 item 3). Supplied at each
commit by the cindex pair's predicate (§3 item 5: the stored `(k, t)` with `t` the term of committed entry
`k`) and Log Matching between the two committed prefixes. Entry terms are at least 1, so `encMeta` is the
written key. -/
def bkTermRow (A : List EntryModel) (D : Data) : Prop :=
  ∀ e, A.getLast? = some e → dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
    go_etcd_io.etcd.server.v3.storage.schema.termKeyBytes = encMeta e.term

end bkImage

section keepRows
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open Fs backend

/-- **The WAL files' code-held part** (R4 v2 (1)'s `walFilesH`; moved here from `RestartWalProbeLent.lean`, R4 point 1):
the lock token and the WAL directory's half call permission, which the probes hold across their non-atomic calls, so
not in the lent rows. -/
def walFilesH (a : WalA GF) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half)

/-- **The WAL files kept across a crash** (R4 point 1, 2026-12-05; `walFilesRT` split as `walFilesK ∗ walFilesH`):
the durable state at the fixed incarnation `iw` (an outer binder: the probes build their updates at it, #50
7430584424 (1)), named, synced to the end of the files' history `Hs` (`walSyncedLb … |Hs|`: a second crash gives the
same history back, B4-R gap 3(b)), its facts at `Hs` or, once `RecordSnapshotDrop` committed (`dropped`), at
`walRestartHist Hs` (read-equivalent, check c2), nothing purged (`d.cut = 0`, `d.pur = 0`: the server never purges,
gap 3(a)). The lock token and the call permission are code-held (`walFilesH`). Timeless. -/
def walFilesK (a : WalA GF) (id cid : w64) (iw : Nat) (σ : StorContents) (Hs : WalHist) (dropped : Bool) :
    IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ d : WalDur, WalFs.walDiskAtI a.dir iw d ∗ WalFs.walNamed a.dir iw ∗ WalFs.walSyncedLb a.dir iw Hs.length ∗
    ⌜walFilesFactsC id cid σ (if dropped then walRestartHist Hs else Hs) d ∧ d.cut = 0 ∧ d.pur = 0⌝)

instance walFilesK_timeless (a : WalA GF) (id cid : w64) (iw : Nat) (σ : StorContents) (Hs : WalHist)
    (dropped : Bool) : Timeless (walFilesK a id cid iw σ Hs dropped) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walFilesK; infer_instance

/-- **The kept files and the code-held part are the files** (`walFilesRT`, at the history the phase reads). -/
theorem walFilesK_RT (a : WalA GF) (id cid : w64) (iw : Nat) (σ : StorContents) (Hs : WalHist) (dropped : Bool) :
    walFilesK a id cid iw σ Hs dropped ∗ walFilesH a ⊢
      walFilesRT a id cid σ (if dropped then walRestartHist Hs else Hs) := by
  unfold walFilesK walFilesH walFilesRT
  iintro ⟨⟨%d, Hd, Hn, -, %hf⟩, Hu, Hc⟩
  iexists iw, d
  iframe Hd Hn Hu Hc
  ipureintro; exact hf

/-- **The kept files after a crash** (`walFilesRT_crash` at `walFilesK`): with nothing purged (`d.pur = 0`), the files
a crash leaves are at the new generation's first incarnation `0`, at a prefix `j` of the history between the synced
mark `n` and its end, synced to `j` (`walSyncedLb … 0 j`, gap 3(b)). -/
theorem walFilesK_crash (a : WalA GF) (W' : WalFs.WalGS GF) (i : Nat) (d : WalDur) (n : Nat) (id cid : w64)
    (hmd : d.metadata = walMetaEnc id cid) (hsz : d.sized = true) (hes : walEntsSized d.H) (hpur : d.pur = 0) :
    letI := a.ext; letI := a.semOk; letI := a.has
    WalFs.walCrashWal a.W W' ∗ WalFs.walDiskAtI (W := a.W) a.dir i d ∗
      WalFs.walSyncedLb (W := a.W) a.dir i n ∗ WalFs.walNamed (W := a.W) a.dir i ⊢
      WalFs.walDiskAtI (W := a.W) a.dir i d ∗ ∃ j : Nat, ⌜n ≤ j ∧ j ≤ d.H.length⌝ ∗
        ∀ σ : StorContents, ⌜walRead ((walSrvHist d.H).take j) = some σ ∧
            walCommitLe ((walSrvHist d.H).take j) ∧ walCommitMono ((walSrvHist d.H).take j) ∧
            walIdxLe (2 ^ 61 - 1) ((walSrvHist d.H).take j) ∧ SnapPos ((walSrvHist d.H).take j)⌝ -∗
          walFilesK { a with W := W' } id cid 0 σ ((walSrvHist d.H).take j) false := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨Hcs, Hd, #Hs, #Hn⟩
  icases WalFs.walDiskAt_crash_keepS a.W W' a.dir i d n $$ Hcs Hd Hs Hn with
    ⟨Hd, %I, %k, ⟨%hI, %hk⟩, Hd', #Hs', #Hn'⟩
  obtain ⟨j, hj1, hj2, rfl⟩ := hI
  have hk0 : k = 0 := by rw [hpur] at hk; omega
  subst hk0
  iframe Hd
  iexists j
  isplitr
  · ipureintro; exact ⟨hj1, hj2⟩
  iintro %σ ⟨%hr, %hcl, %hmono, %hidx, %hsp⟩
  unfold walFilesK
  let d' : WalDur := { d with
    H := d.H.take j
    cut := 0
    unl := min d.unl (d.H.take j).length
    pur := min d.pur (d.H.take j).length }
  iexists d'
  iframe Hd' Hn'
  have e : ((walSrvHist d.H).take j).length = (d.H.take j).length := by
    simp [walSrvHist, List.length_take]
  isplitr
  · rw [e]; iexact Hs'
  ipureintro
  refine ⟨⟨walSrvHist_take_eq d.H j, hr, hcl, hmono, hidx, hmd, hsz, walEntsSized_take hes j, hsp⟩, rfl, ?_⟩
  show min d.pur (d.H.take j).length = 0
  rw [hpur]; exact Nat.zero_min _

/-- **Torn files at rest cross a crash unchanged, still torn** (T3 non-return, WAL lead 62; I-W): kept files whose
incarnation `i` met a torn type (`walTornI`) are, after a crash, the same files (the same history `Hs` and contents `σ`:
a torn WAL is synced to its end, so the crash keeps all of it, `walTornI_crash_restS`) at the new generation's
incarnation `0`, torn there. The output is the input at the new generation, so the witness crosses any number of crashes
before a successful `ReadAll`. The crash view is consumed; the old files are given back. -/
theorem walFilesK_torn_crash (a : WalA GF) (W' : WalFs.WalGS GF) (i : Nat) (id cid : w64) (σ : StorContents)
    (Hs : WalHist) :
    letI := a.ext; letI := a.semOk; letI := a.has
    WalFs.walCrashWal a.W W' ∗ walFilesK a id cid i σ Hs false ∗ WalFs.walTornI (W := a.W) a.dir i ⊢
      walFilesK a id cid i σ Hs false ∗ walFilesK { a with W := W' } id cid 0 σ Hs false ∗
        WalFs.walTornI (W := W') a.dir 0 := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨Hcs, Hf, #Ht⟩
  unfold walFilesK
  icases Hf with ⟨%d, Hd, #Hn, #Hsy, %hf⟩
  have hl : d.H.length = Hs.length := by
    have e : walSrvHist d.H = Hs := hf.1.1
    rw [← e]; simp [walSrvHist]
  icases WalFs.walTornI_crash_restS a.W W' a.dir i d Hs.length (Nat.le_of_eq hl) $$ Hcs Hd Hsy Hn Ht with
    ⟨Hd, %k, %hk, Hd', #Hs', #Hn', #Ht'⟩
  have hk0 : k = 0 := by have := hf.2.2; omega
  subst hk0
  iframe Ht'
  isplitl [Hd]
  · iexists d; iframe Hd Hn Hsy; ipureintro; exact hf
  iexists { d with cut := 0, unl := min d.unl d.H.length, pur := min d.pur d.H.length }
  iframe Hd' Hn'
  isplitr
  · rw [← hl]; iexact Hs'
  ipureintro
  refine ⟨hf.1, rfl, ?_⟩
  show min d.pur d.H.length = 0
  rw [hf.2.2]; exact Nat.zero_min _

/-- **The durable spine of the snapshot directory** (`srvCrashRowsK`'s persistent part, R4 point 1): the spine
`member/snap` from the data directory's root `jd` to `J`, with the WAL area's root geometry. -/
def srvSpineRow (dd : GoString) (a : WalA GF) (J : Fs.Ino) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has
  iprop(∃ jd : Fs.Ino, ⌜(dd, jd) ∈ a.R ∧ (a.r, a.jr) ∈ a.R ∧ a.r ≠ dd ∧ IsUnder a.r a.dir⌝ ∗
    osSpineDur jd [go!"member", go!"snap"] J)

instance srvSpineRow_persistent (dd : GoString) (a : WalA GF) (J : Fs.Ino) :
    Persistent (srvSpineRow dd a J) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  unfold srvSpineRow; infer_instance

/-- t7's `srvCrashRows` (`etcd-crash-t7k` `InvRestart.lean:163`) with the snapshot directory's inode `J` named
(the backend row's directory): the area's crash token and the durable spine `member/snap` from the data directory
(`srvSpineRow`). -/
def srvCrashRowsK (dd : GoString) (a : WalA GF) (J : Fs.Ino) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has
  iprop(WalFs.walCrashTok (W := a.W) ∗ srvSpineRow dd a J)

/-- **The WAL row of an image in keep form** (R4 point 1, 2026-12-05): the kept files (`walFilesK`, at the outer
binders `cid` and `iw`; `dropped` after `RecordSnapshotDrop`), the area's invariant (`walAreaOk`, persistent: what a
crash's `walInv_crash` needs of the old generation, #50 7430584424 §3), and the area's crash rows. The code-held
part (`walFilesH`), the area's share (`walAreaHeld`) and the WAL directory's place (`a.dir`) are outside the row. -/
def walImgRow (dd : GoString) (id cid : w64) (iw : Nat) (σ : StorContents) (Hs : WalHist) (dropped : Bool)
    (a : WalA GF) (J : Fs.Ino) : IProp GF :=
  iprop(walFilesK a id cid iw σ Hs dropped ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r) ∗
    srvCrashRowsK dd a J)

open Classical in
/-- What a name holds after a crash, of a history with one more entry writing it: the entry's value if the crash
kept it, else the history's. -/
theorem NamesH.valAfter_log (h : NamesH) (j : Ino) (K : Nat → Prop) (b : GoString) (x : Nat) (e : Fs.LogEntry)
    (c : Ents) (hw : e.op.Writes j b) :
    (h.log x e c).valAfter j K b = if K x then c !! b else h.valAfter j K b := by
  unfold NamesH.valAfter NamesH.log
  by_cases hK : K x
  · simp [List.filter_append, hK, hw]
  · simp [List.filter_append, hK]

/-- **`db` naming the old file `i0` or the snapshot's `is`** (R4 point 3, option C, etcd-grove-03 #50 7438107634): what
every crash leaves of `db` after the `.recover` case's rename, until the directory sync makes it `durNamed is`. -/
def durOldNew (i0 is : Ino) (v : Option Fs.Node) : Prop := v = some (.file i0) ∨ v = some (.file is)

/-- **The rename's promise on `db`, minted at its commit** (R4 point 3, option C; pure): `db` (claim `hd`) durably
naming the old file `i0`, and the rename's one entry `e` (writing `db`, logged at `x`; after it `db` names `is`):
every crash leaves the old file or the new one under `db`. (Until option C, `crashLeaves2_rename`, over both names.) -/
theorem crashLeaves_rename {hd : NamesH} {J : Ino} {bd : GoString} {i0 is : Ino} {nd x : Nat}
    {e : Fs.LogEntry} {cd : Ents}
    (hD : backend.CrashLeaves hd J bd (backend.durNamed i0) nd)
    (hwd : e.op.Writes J bd) (hcd : cd !! bd = some (.file is)) :
    backend.CrashLeaves (hd.log x e cd) J bd (durOldNew i0 is) nd := by
  intro K hK
  rw [NamesH.valAfter_log _ _ _ _ _ _ _ hwd]
  by_cases hx : K x
  · rw [if_pos hx, hcd]
    exact Or.inr rfl
  · rw [if_neg hx]
    exact Or.inl (hD K (fun xe hxe hlt => hK xe (by simp [NamesH.log, hxe]) hlt))

/-- **`nameCrash_rename`**: the mint in the logic, from `db`'s durable promise before the rename. -/
theorem nameCrash_rename [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] {hd : NamesH} {J : Ino}
    {bd : GoString} {i0 is : Ino} {x : Nat} {e : Fs.LogEntry} {cd : Ents}
    (hwd : e.op.Writes J bd) (hcd : cd !! bd = some (.file is)) :
    backend.nameCrash (GF := GF) hd J bd (backend.durNamed i0) ⊢
      backend.nameCrash (hd.log x e cd) J bd (durOldNew i0 is) := by
  unfold backend.nameCrash
  iintro ⟨%nd, #Hd, %hD⟩
  iexists nd
  iframe Hd
  ipureintro; exact crashLeaves_rename hD hwd hcd

/-- The name `db` of the snapshot directory `J` naming the backend file `i0` across a crash (`srvDbName`'s rows,
witness-free). -/
def bkNameF [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (R : Roots) (J i0 : Fs.Ino) : IProp GF :=
  iprop(osSharedInv R ∗
    ∃ h : NamesH, osNames J (.only [go!"db"]) (DFrac.own 1) h ∗ nameCrash h J go!"db" (durNamed i0))

/-- `bkNameF` with the claim on `db` at the fraction `r` ((F), etcd-grove-03 #50 7437431476: the restart's rows keep a
fraction of the claim from `.open0` on, code the rest; `bkNameFQ_one`: the whole claim is `bkNameF`). -/
def bkNameFQ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (R : Roots) (J i0 : Fs.Ino) (r : Qp) : IProp GF :=
  iprop(osSharedInv R ∗
    ∃ h : NamesH, osNames J (.only [go!"db"]) (DFrac.own r) h ∗ nameCrash h J go!"db" (durNamed i0))

theorem bkNameFQ_one [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (R : Roots) (J i0 : Fs.Ino) :
    bkNameFQ (GF := GF) R J i0 1 = bkNameF R J i0 := rfl

/-- **The name `db` after the `.recover` case's rename** (`os.Rename(<j>.snap.db, db)`, `storage/backend.go:71`, before
the directory sync; check c4, `notes/etcd-crash-b4r.md` §R1.4): the claim on `db` of `J` at some fraction `r` (the row's
share, code holding the rest: (F)), whose crash promise is the old file `i0` or the snapshot's `is` (`durOldNew`, minted
by `nameCrash_rename`). The directory sync, or the journal commit past it, makes it `bkNameF R J is`. (R4 point 3, option C,
etcd-grove-03 #50 7438107634) `db`'s claim only: `<j>.snap.db`'s crash side is the snapshot directory's row; until then the
two claims with a joint promise, `nameCrash2`.) -/
def bkRenNameF [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (R : Roots) (J i0 is : Fs.Ino) : IProp GF :=
  iprop(osSharedInv R ∗
    ∃ (r : Qp) (h : NamesH), osNames J (.only [go!"db"]) (DFrac.own r) h ∗ nameCrash h J go!"db" (durOldNew i0 is))

/-- **The backend row of an image in keep form** (T10's closed keep without the payload): the settled durable file
(`fileHoldsMDurC`, what a crash leaves of a settled file, `bbolt.fileHoldsMDurC_crash`, and what the crash-mode open takes) and its name. -/
def bkImgRow (R : Roots) (J i0 : Fs.Ino) (D : Data) : IProp GF :=
  iprop(⌜∃ c, theFs GF = some c⌝ ∗ onFs (bbolt.fileHoldsMDurC i0 D) ∗ onFs (bkNameF R J i0))

/-- ((T3a), 2026-12-05) `bkImgRow` with the claim on `db` at the fraction `r` (`bkNameFQ`): the restart's settled row
(`srvBkRow_settled`), code holding the rest. -/
def bkImgRowQ (R : Roots) (J i0 : Fs.Ino) (D : Data) (r : Qp) : IProp GF :=
  iprop(⌜∃ c, theFs GF = some c⌝ ∗ onFs (bbolt.fileHoldsMDurC i0 D) ∗ onFs (bkNameFQ R J i0 r))

theorem bkImgRowQ_one (R : Roots) (J i0 : Fs.Ino) (D : Data) :
    bkImgRowQ (GF := GF) R J i0 D 1 = bkImgRow R J i0 D := rfl

/-- **`srvCrashImageAt` in keep form**: its rows, the files row (`srvFilesCH`) replaced by `walImgRow` and
`bkImgRow`. The snapshot row: when `snapdir-pin` (Upamanyu's worker, queued) adds `snapDirPre` beside
`snapDirKeep` in `srvCrashImageAt`, it is added here the same way, with the same binders
(`(config.snapDirOf dd) γd (srvImageM γ) (fun j => monoNatLbOwn γm (uint.nat j + 1))`): it goes with the
image to `NewServer`, not into the keep slot (`/shared/tmp/coord-03/snaprow-ok.md`). (R4 point 1, 2026-12-05) The
WAL row at the outer binders `cid`, `iw`, undropped, with what it no longer holds beside it: the WAL directory's place,
the code-held part `walFilesH` and the area's share (what goes to `bootstrap`, the row to the keep slot). -/
def srvCrashImageAtK (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) (S : RaftState)
    (σ : StorContents) (i : w64) (A : List EntryModel) (D : backend.Data) (m : Membership)
    (M : GMap Loc MemStorNamesRec) : IProp GF :=
  iprop(nodeVacant γ.cl id ∗ raftState γ.cl id S ∗
    ⌜ρ.rd.raft.raft = γ ∧ ρ.rd.kv.c0 = W64 0⌝ ∗ srvRLogLb ρ.rd.raft A ∗
    ⌜uint.Z i = uint.Z ρ.rd.raft.ai0 + A.length ∧
      -- (D3, 2026-12-07, #84 7469099951) at index 0 the db may lack the alarm bucket (a crash between restoreAlarms'
      -- commit and the next keeps NewAuthStore's data; Go's restart recreates it)
      (imageRestAt ρ.rd.kv γ.boot i (ρ.rd.raft.pre ++ A) D ∨
        (i = W64 0 ∧ D.lookup go!"alarm" = none ∧
          imageRestAt ρ.rd.kv γ.boot i (ρ.rd.raft.pre ++ A) (D.insert go!"alarm" ∅))) ∧
      imageStOk (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) ∧
      -- (claim tie A3 G2(a), 2026-12-08) the stored claim is its log's (beside `imageRestAt`)
      (claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρ.rd.kv (ρ.rd.raft.pre ++ A) ∧ mvcc.svKeyOk D) ∧
      -- (B4R-W8, 2026-12-06) the stored term is `A`'s last entry's (the slot's payload `bkPayload` reads it)
      bkImage.bkTermRow A D⌝ ∗
    (∃ u : Bool, mvcc.api.mvccImage D (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) u) ∗
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) ∗
    confAt γ.cl (uint.nat i) m ∗ confRowW γ.cl i D m ∗
    wal.crashImageR γ.cl S σ ∗
    (letI : MemStorReg GF := ⟨γ.reg⟩; memStorRegAuth M) ∗
    (∃ (Hs : WalHist) (a : WalA GF) (J i0 : Fs.Ino) (cid : w64) (iw : Nat),
      ⌜a.dir = srvWalDirOf dd⌝ ∗ walImgRow dd id cid iw σ Hs false a J ∗ walFilesH a ∗ (∃ qp, walAreaHeld a qp) ∗
      walDanglingValid γ.cl (γ.snapLoc id) Hs ∗ bkImgRow a.R J i0 D ∗
      -- (B4R-W9, 2026-12-06, route (3)) the directory side of the backend's path (half the snapshot directory's path
      -- and call shares; the restart's settled backend row, `srvBkRow_init`, takes it)
      onFs (nameDirF (config.backendPathOf dd) J go!"db")) ∗
    -- (B4R-W8, 2026-12-06) the counter at most one past the backend's index (the slot's `srvKBC` reads it)
    (∃ (γd γm : GName) (c : Nat),
      ⌜γ.snapLoc id = some γd ∧ c ≤ uint.nat i + 1⌝ ∗ snapRowB2 γ dd σ i γd c ∗
      snapDirKeepR (config.snapDirOf dd) γd (srvImageM γ)
        (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗
      -- (B4-R (a′), 2026-12-06) the restart prefix's handle, as `srvCrashImageAt`'s
      (∃ C : IProp GF, snapDirPre (config.snapDirOf dd) γd (srvImageM γ)
        (fun j => monoNatLbOwn γm (uint.nat j + 1)) C) ∗
      monoNatAuthOwn γm 1 c))

def srvCrashImageK (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) : IProp GF :=
  iprop(∃ (S : RaftState) (σ : StorContents) (i : w64) (A : List EntryModel)
      (D : backend.Data) (m : Membership) (M : GMap Loc MemStorNamesRec),
    srvCrashImageAtK γ ρ id dd S σ i A D m M)

/-- **The files lent to the restart crash contract** (§3.3; R4 item A, 2026-12-05, `notes/etcd-crash-b4r-r4.md`):
at every mask `E` containing the slot's name `Nk`, code holding the phase witness `Wt o` and the generation's
`notCrashed` (an opening inside an `…Nc` update, `wal.existAccNc`, or at a program step) takes the rows of phase
`o`: their timeless part `RowsT o` now, and their persistent part `RowsP o` under a later (the invariants a crash
reads: `bkRecAt`, `osSharedInv`, `walAreaOk`, which no opening can strip); and puts them back in the same atomic
step at a phase no earlier (`o ≤ o'`), `RowsT o'` now and `RowsP o'` under a later (the copy taken, or a fresh
fact of code's), getting the witness `Wt o'` back. `notCrashed` comes back at once (the take-back needs none).
Generic in the phase type `Ph` (any preorder, `Std.IsPreorder`: the concrete `RowPh`, with `.recover`'s phases, is
an instance, `SrvFilesLent.lean`) and in the witness `Wt` (the timeless code-held part: R4 v2's `ghost_var γp ½ o`
for the graceful instance; with the keep slot's own phase half beside it for the slot, `srvFilesLent_keep`).
Instances: `srvFilesLent_keep` (the slot, `srvKeepInv`) and `srvFilesLent_own` (exclusive ownership under a
fresh invariant), `SrvFilesLent.lean`. -/
def srvFilesLent {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF) : IProp GF :=
  iprop(□ ∀ (E : CoPset) (o : Ph), ⌜(↑Nk : CoPset) ⊆ E⌝ -∗ Wt o -∗
    notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
    |={E, E \ ↑Nk}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ RowsT o ∗ ▷ □ RowsP o ∗
      ∀ o' : Ph, ⌜o ≤ o'⌝ -∗ RowsT o' -∗ ▷ □ RowsP o' ={E \ ↑Nk, E}=∗ Wt o')

instance srvFilesLent_persistent {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF) :
    Persistent (srvFilesLent Nk Wt RowsT RowsP) := by
  unfold srvFilesLent; infer_instance

end keepRows

/-! ### The backend row's open and renamed phases (B4-R R5, 2026-12-05; `notes/etcd-crash-b4r.md` §R5) -/

section openRows
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open Fs backend

/-- **The backend row after the crash-mode open's commit point** (the `.bkOpen` phase; B4-R R5, route R): in the
file's place the open's record (`bkRecAt`, persistent: the handoff invariant from bbolt's commit point, which a crash
finds, `bkRecAt_crash`) at the image's data `D` with the payload `KB` (the slot's `srvKBW`), the token of its crashed
side, two later credits for the crash handler (`bkRecAt_crash` opens two invariants whose contents are not timeless:
they cannot come from the commit's step, so the closed phase of the slot carries them in), and the name `db` with its
crash promise, as in the closed phase (`newFileM`'s update gives the claim back unchanged with `bkRecAt`). ((F),
2026-12-05, etcd-grove-03 #50 7437431476) The claim at some fraction `r` (`bkNameFQ`: the row's share, code holding the
rest); until then whole (`bkNameF`). -/
def bkOpenRow (R : Roots) (J i0 : Fs.Ino) (D : Data) (KB : Data → Data → IProp GF) : IProp GF :=
  iprop(⌜∃ c, theFs GF = some c⌝ ∗
    (∃ (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt gq : GName) (P : BParams)
        (W Pk : BNames → IProp GF), bkRecAt i0 D KB IC Out gic gout γt gq P W Pk ∗ token γt ∗ token gq) ∗
    £ 1 ∗ £ 1 ∗ onFs iprop(∃ r : Qp, bkNameFQ R J i0 r))

open Classical in
/-- **The backend row after the `.recover` case's rename** (the `.renamed j` phase; B4-R R5): the old backend file
`i0` settled at some `Dn` and the snapshot's file `is` settled at `Ds` (both closed: the rename comes after the old
backend's `Close` and before the snapshot backend's open), the name `db` (`bkRenNameF`: the old file or the new after a
crash; option C), and the payload in the `if` form `KB (if Ds = Dn then Dl else Dn) Ds` (R4 point 3, (3a), etcd-grove-03
#50 7439004809): what the old backend's payload `KB Dl Dn`, taken out of its commit invariant after `Close`
(`cmtKc_take`, at data the `Close` commit left: check (a), so `Dl Dn` are bound here), gives by its step law
`kbStepI` with `Ds`'s certificate. It covers both images (`Dn` as its first or second data, `Ds` as its second):
a crash leaves `Dn` or `Ds` under `db`, and the payload is read at the one it leaves, as `srvKB_at`. (Until (3a): one
payload `KB D Ds` at the row's `D`.) -/
def bkRenRow (R : Roots) (J i0 is : Fs.Ino) (j : w64) (Ds : Data) (KB : Data → Data → IProp GF) : IProp GF :=
  iprop(⌜∃ c, theFs GF = some c⌝ ∗ ∃ Dl Dn : Data, onFs (bbolt.fileHoldsMDurC i0 Dn) ∗
    onFs (bbolt.fileHoldsMDurC is Ds) ∗ onFs (bkRenNameF R J i0 is) ∗ KB (if Ds = Dn then Dl else Dn) Ds)

end openRows

/-! ## The phases of the restart's rows (R4 v2 §3 with the review's changes; OK'd, etcd-grove-03 #50 7435240546;
moved here from `SrvFilesLent.lean` with R4 point 1, so that the rows below can be indexed by it)

The WAL row's phase carries the drop record (`files dropped`: `RecordSnapshotDrop` committed, review (1)); the backend
row's phases are `.kept`'s `settled → open0` and `.recover`'s whole chain `open0 → stopped → renamed j → open1 j`
(no phase after the directory sync: the renamed phase's old-or-new promise stays true after `syncDir`, and the snapshot
backend's open steps `renamed j → open1 j` given `syncDir`'s `osCommitLb (x+1)`; etcd-grove-03 #50 7435969234 Q1), ordered by rank, the snapshot index agreeing between indexed phases. `srvFilesLent` needs only a preorder
(`Std.IsPreorder`) and, for the ghost-variable witness, `Pos.Countable`: both proved here, so a later constructor list
changes only these instances. -/

/-- The WAL row's phase: the files (`dropped`: after `RecordSnapshotDrop`'s commit), or the open WAL's handle. -/
inductive WalPh | files (dropped : Bool) | handle

/-- The backend row's phase (`.kept`: `settled`, `open0`; `.recover`: all). -/
inductive BkPh | settled | open0 | stopped | renamed (j : w64) | open1 (j : w64)

/-- Both rows' phases. -/
structure RowPh where
  w : WalPh
  b : BkPh

def WalPh.rank : WalPh → Nat
  | .files false => 0 | .files true => 1 | .handle => 2

def BkPh.rank : BkPh → Nat
  | .settled => 0 | .open0 => 1 | .stopped => 2 | .renamed _ => 3 | .open1 _ => 4

def BkPh.idx : BkPh → Option w64
  | .renamed j | .open1 j => some j | _ => none

/-- Whether the backend has been opened in this restart (the slot's `.restart false _` bit): every phase but the
first. -/
def BkPh.opened : BkPh → Bool
  | .settled => false | _ => true

instance : LE WalPh := ⟨fun p q => p.rank ≤ q.rank⟩
instance : LE BkPh := ⟨fun p q => p.rank ≤ q.rank ∧ ∀ j j', p.idx = some j → q.idx = some j' → j = j'⟩
instance : LE RowPh := ⟨fun o o' => o.w ≤ o'.w ∧ o.b ≤ o'.b⟩

theorem BkPh.idx_of_rank (p : BkPh) (h : 3 ≤ p.rank) : ∃ j, p.idx = some j := by
  cases p <;> simp_all [BkPh.rank, BkPh.idx]

theorem BkPh.rank_of_idx (p : BkPh) (j : w64) (h : p.idx = some j) : 3 ≤ p.rank := by
  cases p <;> simp_all [BkPh.rank, BkPh.idx]

instance : Std.IsPreorder WalPh where
  le_refl p := Nat.le_refl p.rank
  le_trans _ _ _ h1 h2 := Nat.le_trans h1 h2

instance : Std.IsPreorder BkPh where
  le_refl p := ⟨Nat.le_refl _, fun j j' h h' => by rw [h] at h'; exact Option.some.inj h'⟩
  le_trans p q r := by
    rintro ⟨h1, h1'⟩ ⟨h2, h2'⟩
    refine ⟨Nat.le_trans h1 h2, fun j j' hp hr => ?_⟩
    obtain ⟨k, hk⟩ := q.idx_of_rank (Nat.le_trans (p.rank_of_idx j hp) h1)
    exact (h1' j k hp hk).trans (h2' k j' hk hr)

instance : Std.IsPreorder RowPh where
  le_refl o := ⟨Std.IsPreorder.le_refl o.w, Std.IsPreorder.le_refl o.b⟩
  le_trans _ _ _ h1 h2 := ⟨Std.IsPreorder.le_trans _ _ _ h1.1 h2.1, Std.IsPreorder.le_trans _ _ _ h1.2 h2.2⟩

/-- The rows' encoding, for the ghost-variable witness. -/
def RowPh.enc (o : RowPh) : Nat × Nat × w64 :=
  (o.w.rank, o.b.rank, (o.b.idx).getD (W64 0))

theorem RowPh.enc_inj : Function.Injective RowPh.enc := by
  rintro ⟨w, b⟩ ⟨w', b'⟩ h
  rcases w with ⟨_ | _⟩ | _ <;> rcases w' with ⟨_ | _⟩ | _ <;>
    cases b <;> cases b' <;> simp_all [RowPh.enc, WalPh.rank, BkPh.rank, BkPh.idx]

instance RowPh.countable : Pos.Countable RowPh :=
  .ofInjective (fun o => Pos.Countable.encode o.enc) (fun _ _ h => RowPh.enc_inj (Pos.encode_inj h))

/-- Both cases start with the WAL's files undropped and the backend file settled. -/
def RowPh.init : RowPh := ⟨.files false, .settled⟩

/-! ## The rows lent to the restart, by phase (R4 point 1, 2026-12-05; `notes/etcd-crash-b4r-r4.md`)

`srvFilesLent Nk Wt RowsT RowsP` lends fixed row families: so every binder of the rows is outer (`SrvRowsB`, fixed for
the restart: the slot holds them as parameters, code gets them as values; the WAL incarnation `iw` among them, review
(1)), and the rows split into their timeless part (`srvRowsT`, what a step consumes) and their persistent part
(`srvRowsP`, the invariants a crash reads). The payload is a parameter (`KT`/`KP` the closed backend's, timeless
counters and persistent images; `KB` the open backend's, inside its record): its definition (`srvKBW`, `srvKBWF`) is
the crash package's. -/

section rowsLent
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open Fs backend

/-- `onFs` of a timeless proposition is timeless. -/
theorem onFs_timeless (f : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], IProp GF)
    (hf : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], Timeless f) : Timeless (onFs f) := by
  rcases hc : theFs GF with _ | c
  · rw [onFs_none hc]; infer_instance
  · rw [onFs_some hc]; exact @hf c.S c.ok c.has

/-- `bkNameF`'s exclusive part: the claim on `db` of `J` and its crash promise (naming `i0`). Timeless. -/
def bkNameH [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (J i0 : Fs.Ino) : IProp GF :=
  iprop(∃ h : NamesH, osNames J (.only [go!"db"]) (DFrac.own 1) h ∗ nameCrash h J go!"db" (durNamed i0))

/-- `bkNameH` at the fraction `r` ((F)): the rows' share of the claim on `db` from `.open0` on. -/
def bkNameHQ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (J i0 : Fs.Ino) (r : Qp) : IProp GF :=
  iprop(∃ h : NamesH, osNames J (.only [go!"db"]) (DFrac.own r) h ∗ nameCrash h J go!"db" (durNamed i0))

/-- `bkRenNameF`'s exclusive part at the fraction `r` (the `.renamed j` row's share): the claim on `db` of `J`, whose
crash promise is the old file `i0` or the snapshot's `is` (`durOldNew`, minted by `nameCrash_rename`). Timeless. -/
def bkRenNameHQ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (J i0 is : Fs.Ino) (r : Qp) : IProp GF :=
  iprop(∃ h : NamesH, osNames J (.only [go!"db"]) (DFrac.own r) h ∗ nameCrash h J go!"db" (durOldNew i0 is))

-- `srvRowShare` (the rows' share of a name's claim, `½`): in `InvRestart.lean` since (G1) = (B1) (2026-12-06), which
-- names it in `bootOkRK`'s `Hpath`.

/-- (R2, decision (4), etcd-grove-03 #50 7440349588) **A backend generation is live** (exclusive, timeless): the whole
`Bool` ghost variable `γr` at `false`. The rows hold it while `db` names that generation's file (`srvBkRowT`); the
rename that unnames it (the lent `renStep`'s commit) flips it to the persistent `srvRetired γr` (`srvLive_retire`). -/
def srvLive (γr : GName) : IProp GF := dghostVar γr (DFrac.own 1) false

/-- (R2) **A backend generation is retired** (persistent): its file was renamed away from `db` at a commit that holds the
generation's `srvLive`. The payload's certificate admits retired data (`srvICF`'s left arm), and `srvLive` refutes it
(`srvLive_retired`). -/
def srvRetired (γr : GName) : IProp GF := dghostVar γr DFrac.discard true

instance srvLive_timeless (γr : GName) : Timeless (srvLive (GF := GF) γr) := by
  unfold srvLive; infer_instance

instance srvRetired_timeless (γr : GName) : Timeless (srvRetired (GF := GF) γr) := by
  unfold srvRetired; infer_instance

instance srvRetired_persistent (γr : GName) : Persistent (srvRetired (GF := GF) γr) := by
  unfold srvRetired; infer_instance

/-- (R2) A live generation is not retired. -/
theorem srvLive_retired (γr : GName) : srvLive (GF := GF) γr ∗ srvRetired γr ⊢ False := by
  unfold srvLive srvRetired
  iintro ⟨H1, H2⟩
  ihave %Hv := dghostVar_valid_2 γr false (DFrac.own 1) true DFrac.discard $$ H1 H2
  exfalso; exact absurd Hv.2 (by decide)

/-- (R2) **The retiring step** (at the rename's commit): the live token becomes the retired witness. -/
theorem srvLive_retire (γr : GName) : srvLive (GF := GF) γr ⊢ |==> srvRetired γr := by
  unfold srvLive srvRetired
  iintro H
  imod dghostVar_update true γr false $$ H with H
  iapply dghostVar_persist γr 1 true $$ H

/-- (R2) A fresh live generation (the rows' names `γr`, `γr1` are allocated with them). -/
theorem srvLive_alloc : ⊢ |==> ∃ γr, srvLive (GF := GF) γr := by
  unfold srvLive
  iapply dghostVar_alloc false

/-- ((A), etcd-grove-03 #50 7441459898) **The restart's snapshot file, not yet chosen** (exclusive, timeless): the whole
one-shot ghost variable `γs` at `none`. The rows before the rename hold it (`srvBkRowT`'s `.settled`/`.open0`/`.stopped`;
no law reads it), and the lent rename's update shoots it at the commit (`srvSnap_shoot`). -/
def srvSnapPending (γs : GName) : IProp GF := dghostVar γs (DFrac.own 1) (none : Option (Fs.Ino × backend.Data))

/-- ((A)) **The restart's snapshot file, chosen** (persistent): the snapshot backend is the file `is` with data `Ds`,
set once, at the rename's commit; `.renamed j`/`.open1 j` read it. -/
def srvSnapShot (γs : GName) (is : Fs.Ino) (Ds : backend.Data) : IProp GF :=
  dghostVar γs DFrac.discard (some (is, Ds))

instance srvSnapPending_timeless (γs : GName) : Timeless (srvSnapPending (GF := GF) γs) := by
  unfold srvSnapPending; infer_instance

instance srvSnapShot_timeless (γs : GName) (is : Fs.Ino) (Ds : backend.Data) :
    Timeless (srvSnapShot (GF := GF) γs is Ds) := by
  unfold srvSnapShot; infer_instance

instance srvSnapShot_persistent (γs : GName) (is : Fs.Ino) (Ds : backend.Data) :
    Persistent (srvSnapShot (GF := GF) γs is Ds) := by
  unfold srvSnapShot; infer_instance

/-- ((A)) A fresh pending snapshot name (allocated with the rows). -/
theorem srvSnapPending_alloc : ⊢ |==> ∃ γs, srvSnapPending (GF := GF) γs := by
  unfold srvSnapPending
  iapply dghostVar_alloc (none : Option (Fs.Ino × backend.Data))

/-- ((A)) **Shooting** (at the rename's commit): the pending half becomes the persistent choice. -/
theorem srvSnap_shoot (γs : GName) (is : Fs.Ino) (Ds : backend.Data) :
    srvSnapPending (GF := GF) γs ⊢ |==> srvSnapShot γs is Ds := by
  unfold srvSnapPending srvSnapShot
  iintro H
  imod dghostVar_update (some (is, Ds)) γs none $$ H with H
  iapply dghostVar_persist γs 1 (some (is, Ds)) $$ H

/-- ((A)) The choice is unique. -/
theorem srvSnapShot_agree (γs : GName) (is is' : Fs.Ino) (Ds Ds' : backend.Data) :
    srvSnapShot (GF := GF) γs is Ds ∗ srvSnapShot γs is' Ds' ⊢ ⌜is = is' ∧ Ds = Ds'⌝ := by
  unfold srvSnapShot
  iintro ⟨H1, H2⟩
  ihave %h := dghostVar_agree γs (some (is, Ds)) DFrac.discard (some (is', Ds')) DFrac.discard $$ H1 H2
  ipureintro
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact h

/-- ((A)) It is shot once: a pending name has no choice. -/
theorem srvSnapPending_shot (γs : GName) (is : Fs.Ino) (Ds : backend.Data) :
    srvSnapPending (GF := GF) γs ∗ srvSnapShot γs is Ds ⊢ False := by
  unfold srvSnapPending srvSnapShot
  iintro ⟨H1, H2⟩
  ihave %h := dghostVar_agree γs (none : Option (Fs.Ino × backend.Data)) (DFrac.own 1) (some (is, Ds)) DFrac.discard
    $$ H1 H2
  exact absurd h (by simp)

/-- (B4R-W11, decided with 94365971, 2026-12-06) **An open WAL's pure key**: what of a `WalH` is not its area `toWalA`
(the handle's location, its shared handle's names, incarnation and mutex names, its metadata, its history's name); the proof field
`inj` is a `Prop`. `WalH` itself holds the area's instances, so it is no countable value a ghost variable can hold; two
handles over one area with one key are equal (`walH_eq_of_key`). -/
def walHKey (h : WalH GF) :
    Loc × (GName × GName × Nat × (GName × GName × GName × GName)) × List w8 × GName :=
  (h.w, (h.γ.γ, h.γ.γl, h.γ.inc, (h.γ.mu.lk, h.γ.mu.wk, h.γ.mu.tr, h.γ.mu.sema)), h.md, h.γh)

theorem walH_eq_of_key {h h' : WalH GF} (ha : h.toWalA = h'.toWalA) (hk : walHKey h = walHKey h') : h = h' := by
  rcases h with ⟨a, inj, w, ⟨γ, γl, inc, ⟨l1, l2, l3, l4⟩⟩, md, γh⟩
  rcases h' with ⟨a', inj', w', ⟨γ', γl', inc', ⟨l1', l2', l3', l4'⟩⟩, md', γh'⟩
  simp only [walHKey, Prod.mk.injEq] at hk
  simp only at ha
  obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ := hk
  subst ha
  rfl

/-- (B4R-W11) **The restart's open WAL, not yet chosen** (exclusive, timeless): the whole one-shot ghost variable `γ`
at `none`. The WAL row's `.files` phases hold it (`srvWalRowT`; no law reads it), and the row's `.files true → .handle`
update (the lent `wal.Open`'s commit) shoots it at the opened handle (`srvHdl_shoot`). -/
def srvHdlPending (γ : GName) : IProp GF :=
  dghostVar γ (DFrac.own 1) (none : Option (Loc × (GName × GName × Nat × (GName × GName × GName × GName)) × List w8 × GName))

/-- (B4R-W11) **The restart's open WAL, chosen** (persistent): the handle `h`'s key, set once, at the open's commit;
the `.handle` row and code's post name the handle by it (`srvHdlShot_agree`, `walH_eq_of_key`). -/
def srvHdlShot (γ : GName) (h : WalH GF) : IProp GF :=
  dghostVar γ DFrac.discard (some (walHKey h))

instance srvHdlPending_timeless (γ : GName) : Timeless (srvHdlPending (GF := GF) γ) := by
  unfold srvHdlPending; infer_instance

instance srvHdlShot_timeless (γ : GName) (h : WalH GF) : Timeless (srvHdlShot (GF := GF) γ h) := by
  unfold srvHdlShot; infer_instance

instance srvHdlShot_persistent (γ : GName) (h : WalH GF) : Persistent (srvHdlShot (GF := GF) γ h) := by
  unfold srvHdlShot; infer_instance

/-- (B4R-W11) A fresh pending handle name (allocated with the rows). -/
theorem srvHdl_alloc : ⊢ |==> ∃ γ, srvHdlPending (GF := GF) γ := by
  unfold srvHdlPending
  iapply dghostVar_alloc (none : Option (Loc × (GName × GName × Nat × (GName × GName × GName × GName)) × List w8 × GName))

/-- (B4R-W11) **Shooting** (at the open's commit): the pending name becomes the persistent choice of `h`. -/
theorem srvHdl_shoot (γ : GName) (h : WalH GF) : srvHdlPending (GF := GF) γ ⊢ |==> srvHdlShot γ h := by
  unfold srvHdlPending srvHdlShot
  iintro H
  imod dghostVar_update (some (walHKey h)) γ none $$ H with H
  iapply dghostVar_persist γ 1 (some (walHKey h)) $$ H

/-- (B4R-W11) The choice is unique: two shots agree on the key, so over one area on the handle (`walH_eq_of_key`). -/
theorem srvHdlShot_agree (γ : GName) (h h' : WalH GF) :
    srvHdlShot (GF := GF) γ h ∗ srvHdlShot γ h' ⊢ ⌜walHKey h = walHKey h'⌝ := by
  unfold srvHdlShot
  iintro ⟨H1, H2⟩
  ihave %hk := dghostVar_agree γ (some (walHKey h)) DFrac.discard (some (walHKey h')) DFrac.discard $$ H1 H2
  ipureintro
  simp only [Option.some.injEq] at hk
  exact hk

/-- (B4R-W11) It is shot once: a pending name has no choice. -/
theorem srvHdlPending_shot (γ : GName) (h : WalH GF) : srvHdlPending (GF := GF) γ ∗ srvHdlShot γ h ⊢ False := by
  unfold srvHdlPending srvHdlShot
  iintro ⟨H1, H2⟩
  ihave %hk := dghostVar_agree γ (none : Option (Loc × (GName × GName × Nat × (GName × GName × GName × GName)) × List w8 × GName)) (DFrac.own 1)
    (some (walHKey h)) DFrac.discard $$ H1 H2
  exact absurd hk (by simp)

/-- **The restart's rows' outer binders** (fixed for the restart): the payload's writer `ρo`, removal counter `γm` and
floor `γf`; the backend's data `Dn`; the WAL's contents `σ` and history `Hs`; the WAL area `a`; the snapshot
directory `J` and the backend file `i0`; the WAL's cluster id `cid` and incarnation `iw`; the crash-mode open's
crashed-side token name `γt` (its token sits in the rows, so the open record's link to it survives the split); and
(R4 point 3, `.recover`'s last rows, 2026-12-05) the snapshot backend's open's crashed-side token name `γt1`, and ((A),
etcd-grove-03 #50 7441459898, in place of the fields `is`/`Ds`) the one-shot name `γs` of the snapshot backend's file and
data, which the restart learns only at the rename (`srvSnapPending` until then, `srvSnapShot γs is Ds` after; arbitrary in
`.kept`, where no phase reads them); and (R2, decision (4), 2026-12-05) the
retirement names of the two backend generations, `γr` (the old backend's, at `i0`) and `γr1` (the snapshot backend's,
at `is`): the open payload is `KB γr` resp. `KB γr1`, and the rows hold `srvLive` of each until its file is renamed
away (`γr` at the `.recover` rename; `γr1` not in the restart); and (B4R-W11, 2026-12-06) the one-shot name `γhw` of
the open WAL handle (`srvHdlPending` in the `.files` phases, `srvHdlShot γhw h` in `.handle`, so that code's post names
the row's handle); and (d6 (C), 2026-12-08) the payload's floors `γq` (the stored index's lower bounds) and `γpf` (the
persisted-index floor's authority), as `srvKB`'s. -/
structure SrvRowsB (GF : BundledGFunctors) where
  ρo : ReqNames
  γm : GName
  γf : GName
  Dn : backend.Data
  σ : StorContents
  Hs : WalHist
  a : WalA GF
  J : Fs.Ino
  i0 : Fs.Ino
  cid : w64
  iw : Nat
  γt : GName
  γs : GName
  γt1 : GName
  γr : GName
  γr1 : GName
  γhw : GName
  γq : GName
  γpf : GName
  -- (#92 landing 2b-2 stage 1) the opener's exchange token names (`inoPark`) of the kept open and of the snapshot open,
  -- held by the rows beside `γt`/`γt1`
  γgq : GName
  γgq1 : GName

/-- The WAL row's timeless part at phase `w`: the kept files (or, after `openWALFromSnapshot`, the open WAL's
history, at the files' incarnation `B.iw`, which `wal.Open` keeps, with the files' synced mark and their read to
`B.σ`: what a crash in this phase reads back, ledger 2026-12-05), and the area's crash token. (B4R-W11) The handle is
the one-shot choice `srvHdlShot B.γhw h` (the `.files` phases hold its pending half, which the open's commit shoots).
(B4R-W12) **What `.files true` holds beyond `.files false`** (`RecordSnapshotDrop`'s target): nothing but the files'
facts at the dropped history, `walFilesFactsC id B.cid B.σ (walRestartHist B.Hs) d` in place of `… B.Hs d` (of the
durable state `d` then on disk, still with `d.cut = 0 ∧ d.pur = 0`); the synced mark stays at `B.Hs.length` (not
`(walRestartHist B.Hs).length`, which `.handle` holds), and the name, the crash token and `srvHdlPending B.γhw` are the
same. The handle step's lens: `srvWalRow_filesHandle`. -/
def srvWalRowT (id : w64) (B : SrvRowsB GF) : WalPh → IProp GF
  | .files dr => iprop(walFilesK B.a id B.cid B.iw B.σ B.Hs dr ∗
      (letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; WalFs.walCrashTok (W := B.a.W)) ∗ srvHdlPending B.γhw)
  | .handle => iprop((∃ h : WalH GF, srvHdlShot B.γhw h ∗ walHistH h (walRestartHist B.Hs) true ∗
        ⌜h.toWalA = B.a ∧ h.γ.inc = B.iw ∧ h.md = walMetaEnc id B.cid⌝) ∗
      (letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; letI := B.a.W
       WalFs.walSyncedLb B.a.dir B.iw (walRestartHist B.Hs).length) ∗
      ⌜walRead B.Hs = some B.σ ∧ walCommitLe B.Hs ∧ walCommitMono B.Hs ∧ walIdxLe (2 ^ 61 - 1) B.Hs ∧
        SnapPos B.Hs⌝ ∗
      (letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; WalFs.walCrashTok (W := B.a.W)))

/-- The WAL row's persistent part (every phase): the area's invariant and the durable spine. -/
def srvWalRowP (dd : GoString) (B : SrvRowsB GF) : IProp GF :=
  iprop((letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; letI := B.a.W
      WalFs.walAreaOk walCodec walSrvMr B.a.R B.a.jr B.a.r) ∗ srvSpineRow dd B.a B.J)

open Classical in
/-- The backend row's timeless part at phase `b`: settled, the durable file, its name's claim, the closed payload's
timeless part `KT`, the two credits the open hands its record's crash, and the crashed side's token; opened (`open0`),
the name's claim at the rows' share `½` (`srvRowShare`, code holding the other half: (F)), the credits and the token.
`.recover`'s `stopped` (after the old backend's crash-mode `Close`): as `open0` (the file and payload stay in the record's
commit invariant, `srvBkRow_stopped`). (R4 point 3, 2026-12-05) `renamed j` (after the rename): the old file settled
at some `Dn` and the snapshot's file at its data, `db`'s claim at the rows' share with the old-or-new promise
(`bkRenNameHQ`), the old backend's payload `KB` (taken out of its commit invariant, `cmtKc_take`) in the `if` form,
and two credits (`srvBkRow_renamed`: `bkRenRow`); `open1 j` (the snapshot backend opened): `open0`'s row at the
snapshot's file, its data and token `B.γt1` (`srvBkRow_open1`: `bkOpenRow`). (Until then both `False`.) ((A),
etcd-grove-03 #50 7441459898) The snapshot's file `is` and data `Ds` are the one-shot choice `srvSnapShot B.γs is Ds`,
which `renamed j`/`open1 j` read; the phases before hold its pending half `srvSnapPending B.γs` (read by no law), which
the rename's commit shoots (`srvBkRow_renameStep`).
(R2, decision (4), etcd-grove-03 #50 7440349588) The generations' live tokens: `srvLive B.γr` (the old backend's, payload
`KB B.γr`) and `srvLive B.γr1` (the snapshot backend's, payload `KB B.γr1`) up to `stopped`; the rename's commit retires
`B.γr` (`srvLive_retire`), so `renamed j` and `open1 j` hold `srvLive B.γr1` only. A crash reading an open payload
refutes its retired arm with the token (`srvKBWF_notRetired`). ((T3a), 2026-12-05, ledger; provisional OK coordinator-E
#50 7446561541) `settled` holds the rows' share `½` of `db`'s claim (`bkNameHQ … srvRowShare`), code the other half
from the restart's start, so that the `settled → open0` update ties code's history to the row's (`osNames_agree`);
until then the whole claim (`bkNameH`). -/
def srvBkRowT (B : SrvRowsB GF) (KT : IProp GF) (KB : GName → Data → Data → IProp GF) : BkPh → IProp GF
  | .settled => iprop(⌜∃ c, theFs GF = some c⌝ ∗ onFs (bbolt.fileHoldsMDurC B.i0 B.Dn) ∗
      onFs (bkNameHQ B.J B.i0 srvRowShare) ∗
      KT ∗ £ 1 ∗ £ 1 ∗ token B.γt ∗ token B.γgq ∗ srvLive B.γr ∗ srvLive B.γr1 ∗ srvSnapPending B.γs)
  | .open0 => iprop(⌜∃ c, theFs GF = some c⌝ ∗ onFs (bkNameHQ B.J B.i0 srvRowShare) ∗ £ 1 ∗ £ 1 ∗ token B.γt ∗
      token B.γgq ∗
      srvLive B.γr ∗ srvLive B.γr1 ∗ srvSnapPending B.γs)
  | .stopped => iprop(⌜∃ c, theFs GF = some c⌝ ∗ onFs (bkNameHQ B.J B.i0 srvRowShare) ∗ £ 1 ∗ £ 1 ∗ token B.γt ∗
      token B.γgq ∗
      srvLive B.γr ∗ srvLive B.γr1 ∗ srvSnapPending B.γs)
  | .renamed _ => iprop(⌜∃ c, theFs GF = some c⌝ ∗ (∃ (is : Fs.Ino) (Ds Dl Dn : Data), srvSnapShot B.γs is Ds ∗
      onFs (bbolt.fileHoldsMDurC B.i0 Dn) ∗ onFs (bbolt.fileHoldsMDurC is Ds) ∗
      onFs (bkRenNameHQ B.J B.i0 is srvRowShare) ∗ KB B.γr1 (if Ds = Dn then Dl else Dn) Ds) ∗ £ 2 ∗ srvLive B.γr1)
  | .open1 _ => iprop(⌜∃ c, theFs GF = some c⌝ ∗
      (∃ (is : Fs.Ino) (Ds : Data), srvSnapShot B.γs is Ds ∗ onFs (bkNameHQ B.J is srvRowShare)) ∗ £ 1 ∗ £ 1 ∗
      token B.γt1 ∗ token B.γgq1 ∗ srvLive B.γr1)

/-- The backend row's persistent part at phase `b`: the shared mode, and settled the closed payload's persistent part
`KP`, opened the open's record (`bkRecAt`, payload `KB`, at the token's name `γt`; `open1`: the snapshot backend's, at
the shot `is`, `Ds` (`srvSnapShot B.γs`) and `B.γt1`), renamed only the shared mode. -/
def srvBkRowP (B : SrvRowsB GF) (KP : IProp GF) (KB : GName → Data → Data → IProp GF) : BkPh → IProp GF
  | .settled => iprop(onFs (osSharedInv B.a.R) ∗ KP)
  | .open0 => iprop(onFs (osSharedInv B.a.R) ∗ ∃ (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName) (P : BParams)
      (W Pk : BNames → IProp GF), bkRecAt B.i0 B.Dn (KB B.γr) IC Out gic gout B.γt B.γgq P W Pk)
  | .stopped => iprop(onFs (osSharedInv B.a.R) ∗ ∃ (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName) (P : BParams)
      (W Pk : BNames → IProp GF), bkRecAt B.i0 B.Dn (KB B.γr) IC Out gic gout B.γt B.γgq P W Pk)
  | .renamed _ => iprop(onFs (osSharedInv B.a.R))
  | .open1 _ => iprop(onFs (osSharedInv B.a.R) ∗ ∃ (is : Fs.Ino) (Ds : Data) (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName)
      (P : BParams) (W Pk : BNames → IProp GF), srvSnapShot B.γs is Ds ∗ bkRecAt is Ds (KB B.γr1) IC Out gic gout B.γt1 B.γgq1 P W Pk)

/-- **The rows' timeless part at phase `o`.** -/
def srvRowsT (id : w64) (B : SrvRowsB GF) (KT : IProp GF) (KB : GName → Data → Data → IProp GF) (o : RowPh) :
    IProp GF :=
  iprop(srvWalRowT id B o.w ∗ srvBkRowT B KT KB o.b)

/-- **The rows' persistent part at phase `o`.** -/
def srvRowsP (dd : GoString) (B : SrvRowsB GF) (KP : IProp GF) (KB : GName → Data → Data → IProp GF) (o : RowPh) :
    IProp GF :=
  iprop(srvWalRowP dd B ∗ srvBkRowP B KP KB o.b)

instance srvRowsT_timeless (id : w64) (B : SrvRowsB GF) (KT : IProp GF) [Timeless KT]
    (KB : GName → Data → Data → IProp GF) [hKB : ∀ g Dl Dn, Timeless (KB g Dl Dn)] (o : RowPh) :
    Timeless (srvRowsT id B KT KB o) := by
  have hfile : ∀ i D, Timeless (onFs (GF := GF) (bbolt.fileHoldsMDurC i D)) := fun i D =>
    onFs_timeless _ (fun {_ _ _} => inferInstance)
  have hnameQ : ∀ i, Timeless (onFs (GF := GF) (bkNameHQ B.J i srvRowShare)) := fun i =>
    onFs_timeless _ (fun {_ _ _} => by unfold bkNameHQ nameCrash; infer_instance)
  have hrenQ : ∀ i, Timeless (onFs (GF := GF) (bkRenNameHQ B.J B.i0 i srvRowShare)) := fun i =>
    onFs_timeless _ (fun {_ _ _} => by unfold bkRenNameHQ nameCrash; infer_instance)
  have hw : Timeless (srvWalRowT id B o.w) := by
    letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; letI := B.a.W
    rcases o with ⟨w, b⟩
    cases w <;> (simp only [srvWalRowT]; infer_instance)
  have hb : Timeless (srvBkRowT B KT KB o.b) := by
    rcases o with ⟨w, b⟩
    cases b <;> (simp only [srvBkRowT]; infer_instance)
  unfold srvRowsT; infer_instance

/-- **The WAL row's files phase is the image's WAL row** (`walImgRow`). -/
theorem srvWalRow_files (dd : GoString) (id : w64) (B : SrvRowsB GF) (dr : Bool) :
    srvWalRowT id B (.files dr) ∗ srvWalRowP dd B ⊢ walImgRow dd id B.cid B.iw B.σ B.Hs dr B.a B.J := by
  unfold srvWalRowT srvWalRowP walImgRow srvCrashRowsK
  iintro ⟨⟨Hf, Ht, -⟩, Hok, Hsp⟩
  iframe Hf Hok Ht Hsp

/-- (B4R-W12) **Lens for the handle step** (`.files true → .handle`, the lent `wal.Open`'s commit), in R9's `walRowAt`
style: the `.files true` row opens to the kept files (`walFilesK … true`) and the pending handle name
`srvHdlPending B.γhw` (which the commit shoots, `srvHdl_shoot`); the crash token stays in the row. The wand closes the
`.handle` row given the shot handle, its history at `walRestartHist B.Hs`, the synced mark at that history's length and
the handle's three facts; the read facts `.handle` holds at `B.Hs` come from the files' facts at the dropped history
(`walRead_restartHist`, `walCommitLe_restartHist`, `walCommitMono_of_restartHist`, `walIdxLe_restartHist`, and
`SnapPos` of its prefix `B.Hs`). -/
theorem srvWalRow_filesHandle (id : w64) (B : SrvRowsB GF) :
    srvWalRowT id B (.files true) ⊢
      walFilesK B.a id B.cid B.iw B.σ B.Hs true ∗ srvHdlPending B.γhw ∗
      (∀ h : WalH GF, srvHdlShot B.γhw h -∗ walHistH h (walRestartHist B.Hs) true -∗
        (letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; letI := B.a.W
         WalFs.walSyncedLb B.a.dir B.iw (walRestartHist B.Hs).length) -∗
        ⌜h.toWalA = B.a ∧ h.γ.inc = B.iw ∧ h.md = walMetaEnc id B.cid⌝ -∗ srvWalRowT id B .handle) := by
  letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; letI := B.a.W
  simp only [srvWalRowT]
  iintro ⟨Hf, Ht, Hp⟩
  iunfold walFilesK at Hf
  icases Hf with ⟨%d, Hd, Hn, Hs, %hf⟩
  have ⟨⟨_, h2, h3, h4, h5, _, _, _, h9⟩, _⟩ := hf
  simp only [if_true] at h2 h3 h4 h5 h9
  have h9' : SnapPos B.Hs := SnapPos_of_restartHist h9
  iframe Hp
  isplitl [Hd Hn Hs]
  · iunfold walFilesK
    iexists d
    iframe Hd Hn Hs
    ipureintro; exact hf
  iintro %h Hsh Hh Hsy %hh
  iframe Ht Hsy
  isplitl [Hsh Hh]
  · iexists h
    iframe Hsh Hh
    ipureintro; exact hh
  ipureintro
  exact ⟨by rw [← walRead_restartHist]; exact h2, (walCommitLe_restartHist _).1 h3,
    walCommitMono_of_restartHist h4, walIdxLe_restartHist.1 h5, h9'⟩

/-- **The settled backend row is the image's backend row** (`bkImgRowQ` at the rows' share, (T3a); until then
`bkImgRow`), with the closed payload's two parts, the
credits and the token. -/
theorem srvBkRow_settled (B : SrvRowsB GF) (KT KP : IProp GF) (KB : GName → Data → Data → IProp GF) :
    srvBkRowT B KT KB .settled ∗ srvBkRowP B KP KB .settled ⊢
      bkImgRowQ B.a.R B.J B.i0 B.Dn srvRowShare ∗ KT ∗ KP ∗ £ 1 ∗ £ 1 ∗ token B.γt ∗ token B.γgq ∗ srvLive B.γr ∗
        srvLive B.γr1 := by
  simp only [srvBkRowT, srvBkRowP]
  iintro ⟨⟨%hfs, Hf, Hn, HT, Hl1, Hl2, Ht, Htq, Hv, Hv1, -⟩, Hsh, HP⟩
  obtain ⟨c, hc⟩ := hfs
  unfold bkImgRowQ
  isimp only [onFs_some hc] at Hf Hn Hsh
  rw [onFs_some hc, onFs_some hc]
  iframe Hf HT HP Hl1 Hl2 Ht Htq Hv Hv1
  isplitr
  · ipureintro; exact ⟨c, hc⟩
  unfold bkNameFQ
  iunfold bkNameHQ at Hn
  iframe Hsh Hn

/-- **The opened backend row is the image's open row** (`bkOpenRow`, payload `KB`). -/
theorem srvBkRow_open0 (B : SrvRowsB GF) (KT KP : IProp GF) (KB : GName → Data → Data → IProp GF) :
    srvBkRowT B KT KB .open0 ∗ srvBkRowP B KP KB .open0 ⊢
      bkOpenRow B.a.R B.J B.i0 B.Dn (KB B.γr) ∗ srvLive B.γr ∗ srvLive B.γr1 := by
  simp only [srvBkRowT, srvBkRowP]
  iintro ⟨⟨%hfs, Hn, Hl1, Hl2, Ht, Htq, Hv, Hv1, -⟩, Hsh, %IC, %Out, %gic, %gout, %P, %W, %Pk, #Hrec⟩
  iframe Hv Hv1
  obtain ⟨c, hc⟩ := hfs
  unfold bkOpenRow
  isimp only [onFs_some hc] at Hn Hsh
  rw [onFs_some hc]
  iframe Hl1 Hl2
  isplitr
  · ipureintro; exact ⟨c, hc⟩
  isplitl [Ht Htq]
  · iexists IC, Out, gic, gout, B.γt, B.γgq, P, W, Pk
    iframe Hrec Ht Htq
  iexists srvRowShare
  unfold bkNameFQ
  iunfold bkNameHQ at Hn
  iframe Hsh Hn

/-- **The stopped backend row is the image's open row** (`bkOpenRow`): after the old backend's crash-mode `Close`, its
file and payload stay in its record's commit invariant (`cmtBodyK`'s stopped side), where a crash finds them
(`bkRecAt_crash`). -/
theorem srvBkRow_stopped (B : SrvRowsB GF) (KT KP : IProp GF) (KB : GName → Data → Data → IProp GF) :
    srvBkRowT B KT KB .stopped ∗ srvBkRowP B KP KB .stopped ⊢
      bkOpenRow B.a.R B.J B.i0 B.Dn (KB B.γr) ∗ srvLive B.γr ∗ srvLive B.γr1 := by
  simp only [srvBkRowT, srvBkRowP]
  iintro ⟨⟨%hfs, Hn, Hl1, Hl2, Ht, Htq, Hv, Hv1, -⟩, Hsh, %IC, %Out, %gic, %gout, %P, %W, %Pk, #Hrec⟩
  iframe Hv Hv1
  obtain ⟨c, hc⟩ := hfs
  unfold bkOpenRow
  isimp only [onFs_some hc] at Hn Hsh
  rw [onFs_some hc]
  iframe Hl1 Hl2
  isplitr
  · ipureintro; exact ⟨c, hc⟩
  isplitl [Ht Htq]
  · iexists IC, Out, gic, gout, B.γt, B.γgq, P, W, Pk
    iframe Hrec Ht Htq
  iexists srvRowShare
  unfold bkNameFQ
  iunfold bkNameHQ at Hn
  iframe Hsh Hn

/-- **The renamed backend row is the image's renamed row** (`bkRenRow`, payload `KB` in the `if` form), with its two
credits, at the snapshot file the rename chose (`srvSnapShot B.γs is Ds`, (A)). -/
theorem srvBkRow_renamed (B : SrvRowsB GF) (KT KP : IProp GF) (KB : GName → Data → Data → IProp GF) (j : w64) :
    srvBkRowT B KT KB (.renamed j) ∗ srvBkRowP B KP KB (.renamed j) ⊢
      ∃ (is : Fs.Ino) (Ds : Data), srvSnapShot B.γs is Ds ∗
        bkRenRow B.a.R B.J B.i0 is j Ds (KB B.γr1) ∗ £ 2 ∗ srvLive B.γr1 := by
  simp only [srvBkRowT, srvBkRowP]
  iintro ⟨⟨%hfs, ⟨%is, %Ds, %Dl, %Dn, #Hs, Hf0, Hfs, Hn, HK⟩, Hlc, Hv1⟩, Hsh⟩
  iexists is, Ds
  iframe Hs Hv1
  obtain ⟨c, hc⟩ := hfs
  unfold bkRenRow
  isimp only [onFs_some hc] at Hf0 Hfs Hn Hsh
  iframe Hlc
  isplitr
  · ipureintro; exact ⟨c, hc⟩
  iexists Dl, Dn
  rw [onFs_some hc, onFs_some hc, onFs_some hc]
  iframe Hf0 Hfs HK
  unfold bkRenNameF
  iunfold bkRenNameHQ at Hn
  icases Hn with ⟨%h, Hn, #Hnc⟩
  iframe Hsh
  iexists srvRowShare, h
  iframe Hn Hnc

/-- **The second opened backend row is the image's open row** at the snapshot's file (`bkOpenRow` at the shot `is`, `Ds`:
`srvSnapShot B.γs is Ds`, (A); the timeless and persistent parts' choices agree by `srvSnapShot_agree`). -/
theorem srvBkRow_open1 (B : SrvRowsB GF) (KT KP : IProp GF) (KB : GName → Data → Data → IProp GF) (j : w64) :
    srvBkRowT B KT KB (.open1 j) ∗ srvBkRowP B KP KB (.open1 j) ⊢
      ∃ (is : Fs.Ino) (Ds : Data), srvSnapShot B.γs is Ds ∗ bkOpenRow B.a.R B.J is Ds (KB B.γr1) ∗ srvLive B.γr1 := by
  simp only [srvBkRowT, srvBkRowP]
  iintro ⟨⟨%hfs, ⟨%is, %Ds, #Hs, Hn⟩, Hl1, Hl2, Ht, Htq, Hv1⟩, Hsh, %is', %Ds', %IC, %Out, %gic, %gout, %P, %W, %Pk, #Hs', #Hrec⟩
  ihave %hag := srvSnapShot_agree B.γs is is' Ds Ds' $$ [Hs Hs']
  · iframe Hs Hs'
  obtain ⟨rfl, rfl⟩ := hag
  iexists is, Ds
  iframe Hs Hv1
  obtain ⟨c, hc⟩ := hfs
  unfold bkOpenRow
  isimp only [onFs_some hc] at Hn Hsh
  rw [onFs_some hc]
  iframe Hl1 Hl2
  isplitr
  · ipureintro; exact ⟨c, hc⟩
  isplitl [Ht Htq]
  · iexists IC, Out, gic, gout, B.γt1, B.γgq1, P, W, Pk
    iframe Hrec Ht Htq
  iexists srvRowShare
  unfold bkNameFQ
  iunfold bkNameHQ at Hn
  iframe Hsh Hn

end rowsLent

section boot
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- **The crash contract's first case, the backend kept** (`σ.b ≤ i`; `bootstrapCrashContract`, whose docstring
says why each conjunct is there). (Bootstrap restart S5, 2026-12-03, eleventh session) A definition of its own so that
the restart's core gives it alone (`bootstrapCrashContract.kept_of_core`) while the second case waits (G14). -/
def bootstrapCrashContract.kept (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) : IProp GF :=
  iprop(□ ∀ (σ : StorContents) (Hs : WalHist) (i : w64) (L : List EntryModel) (D : backend.Data)
      (M : GMap Loc MemStorNamesRec) (a : WalA GF) (γd γm : GName) (c : Nat) (g : Bool) (C : IProp GF),
    -- (row 3's F2, 2026-11-28) the backend's index at or below the WAL's commit: above it, the fork's
    -- `catchUpWithBackend` writes a `Save` (or a `SaveSnapshot` and a `Save`) during `bootstrap`, so the
    -- history would not pass through to `bootOkR`'s `wal.restartOk`
    ⌜σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ walReadFacts σ ∧
      -- (#84 7592074441 item 3 (b), 7592429692, 2026-12-10) the bootstrap-log bounds for a boot member (`id ∈ γ.vs`):
      -- a member added later may save `Commit: 0` before it catches up (ledger 2026-12-10 "crash restart bounds")
      (id ∈ γ.vs → γ.cl.bootLen ≤ σ.commit) ∧
      -- (B4, bootstrap restart S5, 2026-12-03) a base at index 0 has term 0 (`bootstrapRaft`'s; see the docstring)
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      -- (F12 (A1), 2026-12-10, #84 7579347796) no `bootLen ≤ i` (AR-11 superseded): inside the bootstrap batch the
      -- restart recovers the first `min i bootLen` boot members (the rows below) and the apply completes the batch
      -- (G13, bootstrap restart S5, 2026-12-03, the coordinator's decision) the bootstrap log not empty (see the
      -- docstring): `wal.Exist`/`wal.Unsaved` answer as a restart needs only on files whose commit is above `0`
      0 < γ.cl.bootLen ∧
      -- (G12c, S6, 2026-12-03, provisional, asked on #50) the cluster's bootstrap log the server's (see the docstring)
      γ.cl.bootLen = γ.boot.length ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧
      -- (S6, P5(d), 2026-12-03, `notes/bootstrap-restart-s6.md`) the snapshot directory's reads, the rename and the old
      -- database's close succeed: a torn restart may recover from a `.snap.db` (the revival), in case 1 too
      storage.snapOpensOk ∧
      N + 7 + bootWB ≤ backend.wbInit ∧
      -- (F12 (A1), 2026-12-10, #84 7579347796) the peer URLs, voters and image over the APPLIED prefix: the in-memory
      -- members `Recover` loads are the first `min i bootLen` boot members' (`restModelAt`; the rest model's at
      -- `bootLen ≤ i`, `restModelAt_min_full`), the image's buckets the rest model's
      (∀ f, ((restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem.lookup f).map
          apply.MemberM.peerURLs =
        ((memBoot (γ.boot.take (min (uint.nat i) γ.boot.length))).lookup f).map apply.MemberM.peerURLs) ∧
      -- (#84 (ii), 2026-12-05) and voters (`committed_voters`: the lock invariant's `allVoters` at `Finalize`)
      membership.allVoters (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem ∧
      (clusterVerLogOk L ∧
        -- (F12, 2026-12-10, #84 7579604207) the rest model's buckets at the log an image of its members
        membership.clusterImageOk (restModel (W64 0) γ.boot L).bk
          (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem) ∧
      -- (A-1, 2026-11-28) as `bootstrapRestartContract`'s: `bootOkR` asserts it
      (uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
      -- (AR-10, S5, 2026-12-03) a fresh storage registry: after a crash the heap is new, so an old
      -- registry's keys could be the new storage's address (`notes/bootstrap-restart-s5.md`, AR-10)
      M = ∅ ∧
      -- (B2, bootstrap restart S5, 2026-12-03) the thread bound within the backend's reader pool, which
      -- `bootstrap` builds (`bootNewPool`; `NewServer.specC`'s premise)
      threadBound GF ≤ backend.rdPoolN⌝ -∗
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot i L D ∧ imageStOk (kvModel γk A) (crevOf γk A) ∧ mvcc.svKeyOk D⌝ ∗
      mvcc.api.mvccImage D (kvModel γk A) (crevOf γk A) u) -∗
    -- (keepfix-d) the stored term is the committed term of the stored index (T10's `bkTermRow`)
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth M ∗
        -- (G1/G2/G4, bootstrap restart S5, 2026-12-03) the files at the named area `a`, nothing purged, maybe
        -- torn (`srvFilesRTA`), the area's share, and the cluster's positive committed terms
        srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) ∗ srvTermPos γ.cl ∗
        -- (bootstrap restart S5, 2026-12-03, the coordinator's decision) the data and member directories, their
        -- `.touch` in any state, and the snapshot directory's invariant (its handle)
        srvRestartDirs cfg.DataDir' ∗
        -- (S6, P5(b) with F1, 2026-12-03, `notes/bootstrap-restart-s6.md`) the handle at the member's directory
        -- names, its images (`srvImageM`) and its removal counter `γm`, with the counter's authority at most the
        -- backend's index plus one (`snapRowB2`'s first case): what a torn restart's revival takes a `.snap.db` with
        -- (`snapDir_take`, `snapRmM_take`). (AR-10 graceful, 2026-12-04, etcd-grove-03's t7, #50 7397346495) The names
        -- and the counter's value are binders and the counter is given back on success, as `bootstrapRestartContract`'s:
        -- only the torn revival spends it, and `bootstrap` does not return after it
        -- (F1 option 2, 2026-12-04, #50 7422122844) the prefix's handle (`snapDirPre`, the crash image's), whose
        -- open handle `snapDirInvH` `bootstrapSnapshot`'s restart arm gives back once it has cleaned
        (⌜γ.snapLoc id = some γd ∧ c ≤ uint.nat i + 1⌝ ∗
          -- (row 6b-2, 2026-12-19; `bootstrapRestartContract`'s) a crash image's pinned handle with the caller's
          -- publication `C` (`g = false`), or a graceful stop's open handle with the defragmentation names (`g = true`)
          (⌜g = false⌝ ∗ snapDirPre (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
              (fun j => monoNatLbOwn γm (uint.nat j + 1)) C ∨
            ⌜g = true⌝ ∗ snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
              (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗ snapDirAll γd ∗
              snap.defragTmpOwn (config.snapDirOf cfg.DataDir')) ∗
          monoNatAuthOwn γm 1 c) ∗
        -- (B2, bootstrap restart S5, 2026-12-03) the boot thread's token, lent and given back
        threadTok }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ bootOkR cfg γ id N dir σ Hs i L D M b ∗
          monoNatAuthOwn γm 1 c ∗
          snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
            (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗ snapDirAll γd ∗
          -- (row 6b-2) the crash image's: what the caller's publication gave at the prefix's end; the graceful
          -- stop's: the defragmentation names it lent
          (⌜g = false⌝ ∗ C ∨ ⌜g = true⌝ ∗ snap.defragTmpOwn (config.snapDirOf cfg.DataDir'))) }})

/-- **The crash contract's second case, the `.snap.db` recovery** (`i < σ.b`; `bootstrapCrashContract`). (Bootstrap
restart S5, 2026-12-03, eleventh session) A definition of its own, as the first case's. -/
def bootstrapCrashContract.recover (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) : IProp GF :=
  iprop(□ ∀ (σ : StorContents) (Hs : WalHist) (i : w64) (D : backend.Data) (j : w64) (Ls : List EntryModel)
      (Ds : backend.Data) (M : GMap Loc MemStorNamesRec) (R' : IProp GF) (a : WalA GF) (γd γm : GName) (c : Nat)
      (g : Bool) (C : IProp GF),
    ⌜uint.nat i < σ.b ∧ uint.nat j = σ.b ∧
      -- (G14, bootstrap restart S5, 2026-12-03, the coordinator's decision) the old backend's meta keys at its stored
      -- term (see the docstring): `bootstrapBackend` opens it, and reads its pair, before the recovery replaces it
      (metaIs D (i, metaTermOf D) ∧ mvcc.svKeyOk D) ∧
      walReadFacts σ ∧
      -- (#84 7592074441 item 3 (b), 7592429692, 2026-12-10) the bootstrap-log bounds for a boot member (`id ∈ γ.vs`):
      -- a member added later may save `Commit: 0` before it catches up (ledger 2026-12-10 "crash restart bounds")
      (id ∈ γ.vs → γ.cl.bootLen ≤ σ.commit) ∧
      -- (G12c, S6, 2026-12-03, provisional, asked on #50) as case 1's
      γ.cl.bootLen = γ.boot.length ∧
      -- (G12b, S6, 2026-12-03, approved, coordinator-E #50 17:25) the bootstrap log inside the snapshot (see the
      -- docstring): the image tie (`bootClusterImageR`, retired F12 2026-12-10) holds only at an image past the bootstrap log
      (id ∈ γ.vs → γ.cl.bootLen ≤ σ.b) ∧
      -- (B4, bootstrap restart S5, 2026-12-03) as case 1's
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧
      -- (G5, bootstrap restart S5, 2026-12-03) the recovery's open and rename succeed (`recoverSnapshot`'s)
      storage.snapOpensOk ∧
      N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot Ls).mem.lookup f).map apply.MemberM.peerURLs =
        ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      -- (#84 (ii), 2026-12-05) and voters (`committed_voters`: the lock invariant's `allVoters` at `Finalize`)
      membership.allVoters (restModel (W64 0) γ.boot Ls).mem ∧
      (clusterVerLogOk Ls ∧
        -- (F12, 2026-12-10, #84 7579604207) the rest model's buckets at the log an image of its members
        membership.clusterImageOk (restModel (W64 0) γ.boot Ls).bk (restModel (W64 0) γ.boot Ls).mem) ∧
      -- (A-1, 2026-11-28) as case 1's, at the snapshot file's index `j` (`bootOkR`'s)
      (uint.nat j = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
      -- (G7, bootstrap restart S5, 2026-12-03, the coordinator's decision (b)) the backend file exists (`D ≠ ∅`):
      -- with none (`beExist` false) `Finalize` would `RemoveAll` the recovered snapshot database
      -- (`databaseFileMissing`); an invariant of reachable images (see the docstring)
      D ≠ ∅ ∧
      -- (AR-10, S5, 2026-12-03) a fresh storage registry: after a crash the heap is new, so an old
      -- registry's keys could be the new storage's address (`notes/bootstrap-restart-s5.md`, AR-10)
      M = ∅ ∧
      -- (B2, bootstrap restart S5, 2026-12-03) as case 1's
      threadBound GF ≤ backend.rdPoolN⌝ -∗
    -- (G14) the old backend's stored term is the committed term of its stored index (as case 1's at `D`)
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot j Ls Ds ∧ imageStOk (kvModel γk A) (crevOf γk A) ∧ mvcc.svKeyOk Ds⌝ ∗
      mvcc.api.mvccImage Ds (kvModel γk A) (crevOf γk A) u) -∗
    -- (keepfix-d) the snapshot file's stored term is the committed term of its index (its image
    -- certificate's row, `srvImage`)
    (⌜j = W64 0⌝ ∨ srvCIPair γ.cl j (metaTermOf Ds)) -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth M ∗
        srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) ∗ srvTermPos γ.cl ∗
        storage.snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) Ds R' ∗
        srvRestartDirs cfg.DataDir' ∗
        -- (S6, F2, 2026-12-03, `notes/bootstrap-restart-s6.md`) the handle at the member's directory names, its images
        -- (`srvImageM`) and its removal counter `γm`: what a torn restart's revival takes a `.snap.db` with
        -- (`snapDir_take`, `snapRmM_take`). (AR-10 graceful, 2026-12-04, etcd-grove-03's t7, #50 7397346495) As
        -- `bootstrapRestartContract`'s second case: the counter at most the WAL's base plus one (all the revival's
        -- take needs; until then `snapRowB2`'s second case whole, `snapSaved γd j` and `c ≤ σ.b` or `c = σ.b + 1` with
        -- `<j>.snap.db` outside the directory, which a caller that has taken the file out itself, raising the counter
        -- to `σ.b + 1`, cannot meet), the names and the counter's value binders, the counter given back on success
        -- (F1 option 2, 2026-12-04) as the first case's: the prefix's handle, the open one back on success
        (⌜γ.snapLoc id = some γd ∧ c ≤ σ.b + 1⌝ ∗
          -- (row 6b-2, 2026-12-19; `bootstrapRestartContract`'s) a crash image's pinned handle with the caller's
          -- publication `C` (`g = false`), or a graceful stop's open handle with the defragmentation names (`g = true`)
          (⌜g = false⌝ ∗ snapDirPre (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
              (fun j => monoNatLbOwn γm (uint.nat j + 1)) C ∨
            ⌜g = true⌝ ∗ snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
              (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗ snapDirAll γd ∗
              snap.defragTmpOwn (config.snapDirOf cfg.DataDir')) ∗
          monoNatAuthOwn γm 1 c) ∗
        -- (B2, bootstrap restart S5, 2026-12-03) the boot thread's token, lent and given back
        threadTok }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ bootOkR cfg γ id N dir σ Hs j Ls Ds M b ∗ R' ∗
          monoNatAuthOwn γm 1 c ∗
          snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
            (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗ snapDirAll γd ∗
          -- (row 6b-2) the crash image's: what the caller's publication gave at the prefix's end; the graceful
          -- stop's: the defragmentation names it lent
          (⌜g = false⌝ ∗ C ∨ ⌜g = true⌝ ∗ snap.defragTmpOwn (config.snapDirOf cfg.DataDir'))) }})

/-- **`bootstrap`'s contract on a data directory a crash left** (D6; a premise until #34's stage 5
proves it, `notes/etcd-dist-d6.md` §2): `bootstrapRestartContract` with the crash image's changes, in two
cases (conjuncts):

* **The backend kept** (`σ.b ≤ i`): (until row 3's F2, 2026-11-28: the backend's index `i` need not be
  at or below the WAL's commit; now `i ≤ σ.commit`, see below) the WAL's read facts `walReadFacts σ` are the caller's premise (carried by the crash image)
  instead of a promise of the contract. (C-I2 review, 2026-11-24) And the WAL's commit at least the
  bootstrap log's length (`γ.cl.bootLen ≤ σ.commit`): every completed `Save` of the fork's fixed WAL has
  it, and it excludes the unsaved WALs `wal.Discard` removes (Go then takes the first-start branch,
  which `bootOkR` does not describe). (T10, 2026-11-25) No `bootLen ≤ i`: a backend commit can fall
  inside the bootstrap batch, or none have happened (`i = 0`; `imageRestAt` accepts the meta keys absent
  there, `encMeta 0 = none`). (AR-11, 2026-12-03: T10's drop made this case false of Go) `bootLen ≤ i`
  restored: at `i < bootLen` Go's restart recovers the members from the backend's `members` bucket
  (`Finalize` → `cl.Recover` → `MustReadMembersFromBackend`), which holds only the first `i` conf changes'
  members, while `bootOkR` claimed all of `γ.boot`'s (`Hmem`, `Hmembers`); witness `i = 0` after the first
  `Save` and before the backend's first commit (`notes/axiom-review/ar-11-crash-bootlen.md`).
  (F12 (A), 2026-12-10, #84 7579347796) No `bootLen ≤ i`: AR-11 superseded. Below it Go's restart recovers the
  first `min i bootLen` boot members (`restModelAt`, the rows' applied prefix), and the apply completes the boot
  batch (`applyConfChange`'s boot branch); CS-26's gap is closed for this case (the `.snap.db` case keeps G12b).
  The Go evidence: `nonissues/etcd-restart-from-interior-boot-data.md` (the restart inside the batch, the local
  member last among the boot entries, and peer requests in the window: no window-specific panic).
  (#84 7592074441 item 3 (b), 7592429692, 2026-12-10) In both cases the bootstrap-log bounds (`bootLen ≤ σ.commit`,
  and `bootLen ≤ σ.b` in the second) are asked of a boot member only (`id ∈ γ.vs → …`): a member added later
  (`bootstrapExistingClusterNoWAL` → `RestartNode` on an empty storage) starts at commit 0 and may save
  `HardState{Term: t, Commit: 0}` before it catches up. Every producer (`bootstrap.specCrashContract`) takes `id ∈ ps`;
  an added member's restart has no contract (future work: ledger 2026-12-10).
* **The `.snap.db` recovery** (T10, 2026-11-25, B2: `i < σ.b`, the received-snapshot window):
  `recoverSnapshot` finds the backend's stored index `i` below the WAL's snapshot `j = σ.b` and opens
  `<j>.snap.db` in its place (`OpenSnapshotBackend`), so the caller gives that file too (holding `Ds`,
  an image at `j` of the log `Ls`), and the post is at `(j, Ls, Ds)`. (AR-7, 2026-12-02) The file is
  given sealed (`storage.snapHeld`, with the taker's `R'`, returned on success): only
  `OpenSnapshotBackend`'s proof opens the token, since a public opener with `ReleaseSnapDBs.wp_proof`
  refuted the seal.

Everything else (the configurations covered, the write budget, the static membership, the cluster
version's log, the image's store part, the files, the post `bootOkR`) is the graceful contract's. The
graceful contract is the first case's instance (with the read facts its own trusted
promise), so a proof of this one (stage 5's `bootstrapRestartContract_holds`, generalized) gives
both.

(Row 3, 2026-11-28, approved by coordinator-E on #50 with F1, F2) Both cases take the files at their history
`Hs` (`srvFilesCH`; F1, the reader's fold's commit-le `walCommitLe`, in `walFilesC`) and pass it through to `bootOkR`'s
`wal.restartOk` (the reader's records, `walRead Hs = some σ`). (F2) `bootstrap` must then write no record:
the fork's `catchUpWithBackend` (`bootstrap.go:761-818`) writes one when the backend's index is above the
WAL's commit, so the first case now asks `i ≤ σ.commit` (a crash image with the backend ahead is returned with
its reason, `NewServer.specC`). (b) is a coverage gap, not a discharged premise: the restart covers only the
not-ahead image (`NewServerRAt.lean:16`); the ahead image is L1 (finding 1, `bootFixOf` and law 3). The second
case needs no premise: its backend is the snapshot's file at `j = σ.b ≤ σ.commit` (`walReadFacts`), so
`catchUpWithBackend` returns at once.

(G7, bootstrap restart S5, 2026-12-03, the coordinator's decision (b)) The second case takes the backend's file
existing (`D ≠ ∅`; `fileHolds` admits no file only at `D = ∅`): with no file `beExist` is false, and once the
recovery has renamed the snapshot's database onto the backend's path `Finalize` finds a cluster version ≥ 3.0
(`databaseFileMissing`), `RemoveAll`s it and fails. An invariant of reachable images: the first start opens the
backend (creating `db`) before it creates the WAL, and the only Go path removing `db` is that `RemoveAll`, which
runs only when `db` is already absent. (A `db` deleted from outside with a WAL snapshot left wedges the member: its
next restart panics. Outside etcd's usage.) The crash image's producer must give it.

(AR-10, bootstrap restart S5, 2026-12-03, the coordinator's decision) Both cases take the storage registry
empty (`M = ∅`): `bootOkR` registers the new storage at a key absent from `M`, and after a crash the heap is
new, so a key of an older registry could be the new storage's address (the claim false, not only
unprovable). The crash image's producer (etcd-grove-03's `crashImage_of`) allocates a fresh registry.

(G1/G2/G4/G5/AR-11, bootstrap restart S5, 2026-12-03; `notes/bootstrap-restart-s5.md`, Packet) Both cases take the
files at a named WAL area `a`, the last binder (etcd-grove-03's ties 7/7b shape), as `srvFilesRTA` (the WAL's files
nothing purged, `d.cut = 0`: nothing purges while `MaxWALFiles = 0`; maybe torn: a crash mid-`Save`), the area's share
(`walAreaHeld a qp`: what `wal.Exist`, `Unsaved`, `IsDirWriteable` and `openWALFromSnapshot` take), and `srvTermPos
γ.cl` (`bootstrapBackend`'s; the caller has it from the cluster, `srvTermPos_of_cluster.law`); the second case also
`storage.snapOpensOk` (its recovery's open). The first case took the bootstrap log applied (`bootLen ≤ i`, AR-11:
below it the backend's `members` bucket holds only a prefix of the members, which `bootOkR`'s `Hmembers` contradicted);
(F12 (A1), 2026-12-10) no longer: `bootOkRK`'s members are the applied prefix's (`restModelAt`). The crash image's producer must give the files in this form and the share (etcd-grove-03's rows).

(B4, bootstrap restart S5, 2026-12-03, the coordinator's decision) Both cases take a base at index 0 to have term 0
(`σ.b = 0 → σ.base.term' = 0`): `bootstrapRaft`'s WAL arm needs it (raft's `MemoryStorage` and `RestartNode` at a
zero base), and neither `walReadFacts` nor `walFilesFactsC` constrains a snapshot record's term (`walSaveSnap` at
index 0 sets the base to the record's term). An invariant of reachable images: the only snapshot record at index 0
is `Create`'s `walpb.Snapshot{}` (term 0), every `SaveSnapshot` record is a raft snapshot's, at an index above 0.
The crash image's producer must give it.

(G13, bootstrap restart S5, 2026-12-03, the coordinator's decision) The first case takes the cluster's bootstrap log
non-empty (`0 < γ.cl.bootLen`): with `bootLen ≤ σ.commit` it makes the files' commit positive, which `wal.Exist` and
`wal.Unsaved` need to answer `true` and not-unsaved (files at commit `0` may be blank, and then `Exist` answers
`false`: `walFilesFactsC_not_blank`). True of every reachable state: each cluster boots with at least one member, and
`srvRaftLogInv_bootLen_pos` derives it from the server's raft invariant, which the crash image's producer holds. (The
second case needs no such conjunct: `i < σ.b ≤ σ.commit` makes the commit positive.)

(G12c, S6, 2026-12-03, provisional: coordinator-E, asked on #50; `notes/bootstrap-restart-s6.md`, Packet) Both cases
take the cluster's bootstrap log to be the server's (`γ.cl.bootLen = γ.boot.length`): the contract states its
bootstrap-log bounds over the cluster (`γ.cl.bootLen`, sealed) and the image tie (`clusterImageOk` of the rest
model's buckets and members, since F12's bcir: `bootClusterImageR` retired) over the server's log (`γ.boot`), and nothing else in the contract relates them. True of every reachable state: the crash image's
producer has it from `srvClusterOk`'s J8b conjunct (`SrvRaftLog.lean`, `⌜γ.raft.cl.bootLen = γ.raft.boot.length⌝`),
as G13's `0 < bootLen` from `srvRaftLogInv_bootLen_pos`.

(G12b, S6, 2026-12-03, approved by coordinator-E on #50, 17:25; `notes/axiom-review/g12b-clusterimage-bootlen.md`)
The second case takes the bootstrap log at or below the WAL's snapshot (`γ.cl.bootLen ≤ σ.b`): its restart builds the
cluster from the snapshot database's image at `j = σ.b`, and the image tie (`clusterImageOk` over `restModel`, since
F12's bcir; until then `bootClusterImageR`, false at a prefix image) is stated past the bootstrap log (the first case
states it over the applied prefix, `restModelAt`, since F12 (A1)). A snapshot inside the bootstrap
batch (`σ.b < bootLen`) is not covered (on S6's list of later cases).

(G14, bootstrap restart S5, 2026-12-03, the coordinator's decision; until then the second case was false of Go) The
second case takes the old backend's meta keys at its stored term (`metaIs D (i, metaTermOf D)`, in place of the
consistent index alone, `dget D meta consistent_index = encMeta i`, which it implies) and its stored pair committed or
its index `0` (`⌜i = 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)`, as the first case's at `D`). `bootstrapBackend` opens the old
backend before `recoverSnapshot` replaces it: `OpenBackend` with the consistent index's hooks (whose batch-lock
resource keeps the pair, `metaTMR`), and "restore consistentIndex" reads the stored pair through
`schema.UnsafeReadConsistentIndex` (`schema/cindex.go:39-51`), whose `binary.BigEndian.Uint64` panics on a `term`
value shorter than 8 bytes. With only the consistent index, a `D` at `i ≠ 0` with such a term value met the case and
panicked. Reachable images carry both: the crash image's producer (`srvCrashImageAt`) has `imageRestAt … i … D`
(hence `metaIs`, `imageRestAt_metaIs`) and its pair row `⌜i = 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)`. -/
def bootstrapCrashContract (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) : IProp GF :=
  iprop(bootstrapCrashContract.kept cfg U γ id N dir ∗ bootstrapCrashContract.recover cfg U γ id N dir)

end boot

end EtcdGrove
end Perennial
