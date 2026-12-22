/-
**Opening the backend's database file** (`server/storage/backend.go`: `OpenBackend`,
`OpenSnapshotBackend`; D22 S-f, 2026-10-19; `notes/decisions.md`, "D22 S-f carried out"): what
their specs share. Lean-first (no Rocq counterpart).

* `dbOpensOk` (`True` since KC-17, 2026-12-02; until then an opaque `Prop`, a named premise about the program's environment, D19a's first
  kind, as `apply.backendUnderQuota`): bbolt's `Open` succeeds on every database file the server
  opens: `bootstrap`'s (2026-11-03, the final whole-`bootOk` review's M1: `newBackend`'s `lg.Panic`,
  `backend/backend.go:235`, on `OpenBackend`'s goroutine; until then only the files opened after
  the server's start) and the snapshot path's (the file system, the disk and the file lock
  cooperate: no other process holds the file's lock, no I/O error; with `MemoryMlock`, the process
  may lock the map in memory, `RLIMIT_MEMLOCK`). `OpenBackend` runs `newBackend` on a goroutine, whose
  panic on a failed `Open` (`lg.Panic`) kills the process; a goroutine's panic is a verification
  failure (`wp_fork`'s `forkPost`), so `OpenBackend`'s axiom holds only where it does not happen.
  It includes the process's address space holding the database's map (no `RLIMIT_AS` below the
  initial mmap size: even the default 10 GiB fails under a small `ulimit -v`; 2026-10-30,
  `notes/axiom-review/openbackend-post.md`). True of the runs covered (one process per data
  directory, a local disk, no address-space limit); nothing in the model proves or refutes it.
* `openLimit cfg`: the batch limit `newBackend` configures (`cfg.BackendBatchLimit`, or the
  backend's default `10000` if it is 0).
* `openPre cfg h P D W Pk`: what opening a file holding bbolt's data `D` needs besides the file:
  `dbOpensOk`, the configuration's mmap size (`openMmapOk`: its quota's, which the process must be able to
  map; 2026-10-29, bound tightened 2026-10-30; and `MemoryMlock` off, KC-15), the data directory's length
  bound (`cfg.BackendPath()`'s spec's, KC-15, 2026-12-02), the configuration's logger (its `Info` at the end), its feature gate (nil, or one
  that answers `NonBlockingDefrag`), the parameters `P` (`P.Wf`, the batch limit `openLimit`),
  and, as `backend.New`'s spec, the hooks' contract of `h` and the creator's batch-lock resources
  `W γ ∗ Pk γ` from the hook's own keys of `D` and (D22 receiver epochs, S8a, 2026-10-24) the fresh
  backend's payment rights (`bFresh`), traded for `K γ` (`newPostK`; `openPre_keep`: kept).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvSnapshot
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvNew
public import Proof.go_etcd_io.etcd.server.v3.features.Defs
public import Proof.go_etcd_io.etcd.server.v3.config.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Defs
public import GeneratedProof.go_etcd_io.etcd.server.v3.storage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import Proof.go_etcd_io.etcd.client.pkg.v3.verify.Env
public import Spec.go_uber_org.zap.Defs
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DbOpts

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace storage

open Iris Iris.BI backend

/-- **bbolt opens the server's database files** (see the file header). (KC-17, 2026-12-02) `True`: since
`storage.OpenBackend` is proved over `backend.New` (whose panic arm needs `¬ dbOpenOk`, `True` since
2026-11-08), no spec or axiom gives its negation; until then an opaque `Prop` that `OpenBackend`'s axiom
took. -/
def dbOpensOk : Prop := True

/-- **The file system cooperates for an applied snapshot's files** (a named premise about the
program's environment, as `dbOpensOk`; D22 receiver epochs, S8d, 2026-10-24): the snapshot
directories' reads (`snap.dirReadOk`, which since wal-link L3 also covers the storage's releases: until then
their own opaque `releaseOk`), the renames of a held file onto an owned entry (`backend.renameOk`) and
(W7, 2026-10-25) bbolt's close of the old backend (`backend.dbCloseOk`) do not fail. `applySnapshot` panics otherwise (`server.go:1063`,
`:1105`, `:1138`); `applySnapshot.spec` takes it. The user's decision (W5, 2026-10-25): its own
environment premise, not folded into `dbOpensOk`; not yet a premise of any closed theorem (it may
become one at S-l). -/
def snapOpensOk : Prop :=
  (∀ ss : Loc, snap.dirReadOk ss) ∧ (∀ src dst : GoString, renameOk src dst) ∧ dbCloseOk

/-- (2026-10-31, the user's decision: `notes/decisions.md`, "The WAL's readiness and one disk
premise") **The disk cooperates** (a named premise about the program's environment, the one the
exported results take): bbolt opens the database files (`dbOpensOk`), and the snapshot's files and the
storage's releases (`snapOpensOk`) do not fail. Until 2026-10-31 the exported results took `dbOpensOk`
alone; from then to wal-link L3 (2026-11-19) also the WAL's records, close and creation (`walSaveOk`,
`walCloseOk`, `walCreateOk`), which the real WAL's no-I/O-error premise (`NoIoErr` over every inode, the
closed theorems' file semantics) replaces. -/
def diskOk : Prop :=
  dbOpensOk ∧ snapOpensOk

/-- **The configuration's mmap size is one the process can map** (2026-10-29, the `axiom` skill's
`notes/axiom-review/openbackend.md`; 2026-10-30, `notes/axiom-review/openbackend-post.md`;
`nonissues/etcd-quota-backend-bytes-mmap-panic.md`): `newBackend` (`server/storage/backend.go:53-56`) sets
the backend's `MmapSize` to `q + q/10` for a quota `q = cfg.QuotaBackendBytes` that is positive and not
`DefaultQuotaBytes` (`quota.go:30`, 2 GiB), and `backend.New` passes it to bbolt as `InitialMmapSize`
(`backend/backend.go:225`). bbolt's `Open` fails with "mmap too large" above `maxMapSize`
(`0xFFFFFFFFFFFF` on amd64, bbolt `db.go:590`), and below it maps the whole size with one `mmap(2)`
(`bolt_unix.go:57`), which fails for want of address space well before that (amd64 Linux: 128 TiB of
user address space; the largest single map measured in a Go process about 105 TiB); `newBackend` then
panics (`backend/backend.go:235`). A premise about the configuration, not the environment
(`dbOpensOk`'s): the quota is not positive, the default, or `q + q/10` (as an integer, so without
`int64` overflow) at most `2^46` (64 TiB, measured to open; the user's choice, 2026-10-30). The
address-space limits of the process itself (`ulimit -v`) are `dbOpensOk`'s.
(KC-15, 2026-12-02, decided by etcd-grove-03 on #50; ledger 2026-12-02) And the map not locked in memory
(`cfg.MemoryMlock` false, etcd's default): `newBackend` copies it into the backend's `Mlock`
(`server/storage/backend.go`), which `backend.New`'s spec (over bbolt's proved `Open`, which does not model
`mlock(2)`) needs false; until then `dbOpensOk` was said to cover it, which no proof could use. -/
def openMmapOk [GooseExts] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  (sint.Z cfg.QuotaBackendBytes' ≤ 0 ∨ sint.Z cfg.QuotaBackendBytes' = 2147483648 ∨
    sint.Z cfg.QuotaBackendBytes' + sint.Z cfg.QuotaBackendBytes' / 10 ≤ 2 ^ 46) ∧
  cfg.MemoryMlock' = false

/-- The default configuration's quota (`0`) is mappable, with `MemoryMlock` off (its default). -/
theorem openMmapOk_of_quota_zero [GooseExts] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (h : cfg.QuotaBackendBytes' = W64 0) (hm : cfg.MemoryMlock' = false) : openMmapOk cfg := by
  refine ⟨?_, hm⟩
  left; rw [h]; decide

/-- The batch limit `newBackend(cfg, hooks)` configures (`DefaultBackendConfig`'s
`defaultBatchLimit`, unless the configuration sets one). -/
def openLimit [GooseExts] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : w64 :=
  if cfg.BackendBatchLimit' = W64 0 then W64 10000 else cfg.BackendBatchLimit'

section preds
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **What opening a database file holding `D` needs besides the file** (see the file header). -/
def openPre (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (h : GoInterface) (P : BParams)
    (D : Data) (W Pk K : BNames → IProp GF) (md : BModeF HasLC.hasLC GF) : IProp GF :=
  iprop(⌜dbOpensOk ∧ openMmapOk cfg ∧ P.WfAt D ∧ P.limit = openLimit cfg ∧ cfg.DataDir'.length < 2 ^ 60⌝ ∗ zapLoggerOk cfg.Logger' ∗
    (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
    -- (hNS H7, N4) at the inode the open reports
    -- (I-B/I-L; D67 step 2c, ledger 02e20d94b30) and the client's half of the committed hook keys (`hkcOwn`), traded
    -- for the client's law (`hkcLaw`: the server's moves the protocol's half, `srvHkcLaw`; a creator that reads none of
    -- it keeps its half in an invariant of its own, `fresh_hkc`)
    hooksOk P W Pk h ∗ (∀ (i0 : Fs.Ino) (γ : BNames), hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗
      W γ ∗ Pk γ ∗ K γ ∗ kbIcM P W Pk (md.at i0) γ ∗ hkcLaw γ P (W γ) (Pk γ)) ∗
    -- (sweep repairs 1, B4) `ETCD_VERIFY` off (the new backend's `isBackend` carries it)
    ⌜EtcdVerifyOff (GF := GF)⌝)

/-- (backend-il item (i), ledger 2026-12-12 "the backend opener at a caller's `Pr` and `Hk`"; I-B, I-L) **`openPre` at
the batch lock's view-indexed resource `Pr` and the hooks' certificate `Hk`** (functions of the backend's names): the
hooks' contract at them (`hooksOk … Pr Hk`), and the fresh-names update gives the commit invariant's private row and
law at them (`kbIcMR`, at the opened data `D`) and the lock's initial `Pr γ (rbData P D)`. `openPre` is its form at the
trivial ones (`openPreR_of_openPre`). -/
def openPreR (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (h : GoInterface) (P : BParams)
    (D : Data) (W Pk K : BNames → IProp GF) (md : BModeF HasLC.hasLC GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF) : IProp GF :=
  iprop(⌜dbOpensOk ∧ openMmapOk cfg ∧ P.WfAt D ∧ P.limit = openLimit cfg ∧ cfg.DataDir'.length < 2 ^ 60⌝ ∗ zapLoggerOk cfg.Logger' ∗
    (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
    -- (D67 step 2c) with the client's half of the committed hook keys and its law, as `openPre`
    hooksOk P W Pk h Pr Hk ∗ (∀ (i0 : Fs.Ino) (γ : BNames), hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗
      W γ ∗ Pk γ ∗ K γ ∗ kbIcMR P W Pk (md.at i0) γ D (Pr γ) (Hk γ) ∗ Pr γ (rbData P D) ∗ hkcLaw γ P (W γ) (Pk γ)) ∗
    ⌜EtcdVerifyOff (GF := GF)⌝)

/-- (backend-il item (i)) **`openPre` is `openPreR` at the trivial `Pr` and `Hk`** (`kbIcM_R`). -/
theorem openPreR_of_openPre (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (h : GoInterface) (P : BParams)
    (D : Data) (W Pk K : BNames → IProp GF) (md : BModeF HasLC.hasLC GF) :
    openPre (GF := GF) cfg h P D W Pk K md ⊢
      openPreR cfg h P D W Pk K md (fun _ _ => iprop(True)) (fun _ _ => iprop(True)) := by
  iunfold openPre
  iunfold openPreR
  iintro ⟨%Hc, #Hzl, Hg, #Hh, Hmk, %Hvoff⟩
  iframe Hzl Hg Hh
  isplitr
  · ipureintro; exact Hc
  isplitl [Hmk]
  · iintro %i0 %γ Hin
    imod Hmk $$ %i0 %γ Hin with ⟨HW, HPk, HK, HM, Hl⟩
    imodintro
    iframe HW HPk HK Hl
    iapply kbIcM_R P W Pk (md.at i0) γ D (fun _ => iprop(True)) (fun _ => iprop(True)) $$ HM
  ipureintro; exact Hvoff

/-- (K-16) A plain-mode creator's fresh-names update: `kbIcM` is `emp` in plain mode. (D67 step 2c) With the client's
half of the committed hook keys and its law. -/
theorem freshK_plain (P : BParams) (D : Data) (W Pk K : BNames → IProp GF) :
    (∀ γ : BNames, hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗
        W γ ∗ Pk γ ∗ K γ ∗ hkcLaw γ P (W γ) (Pk γ)) ⊢
      (∀ (i0 : Fs.Ino) (γ : BNames), hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗
        W γ ∗ Pk γ ∗ K γ ∗ kbIcM P W Pk ((BModeF.plain : BModeF HasLC.hasLC GF).at i0) γ ∗
        hkcLaw γ P (W γ) (Pk γ)) := by
  iintro Hmk %i0 %γ Hin
  imod Hmk $$ %γ Hin with ⟨HW, HPk, HK, Hl⟩
  imodintro
  iframe HW HPk HK Hl
  simp only [BModeF.at, kbIcM]
  itrivial

/-- A creator that keeps the fresh backend's payment rights (`K := bFresh`, `newPost_of_K`). -/
theorem openPre_keep (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (h : GoInterface)
    (P : BParams) (D : Data) (W Pk : BNames → IProp GF) :
    iprop(⌜dbOpensOk ∧ openMmapOk cfg ∧ P.WfAt D ∧ P.limit = openLimit cfg ∧ cfg.DataDir'.length < 2 ^ 60⌝ ∗ zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      hooksOk P W Pk h ∗ (∀ γ : BNames, hkOwn γ (hkData P D) ={⊤}=∗ W γ ∗ Pk γ) ∗
      ⌜EtcdVerifyOff (GF := GF)⌝) ⊢
      openPre (GF := GF) cfg h P D W Pk bFresh .plain := by
  iintro ⟨%Hc, #Hzl, Hg, #Hh, Hmk, #Hvoff⟩
  iunfold openPre
  iframe Hg Hh Hvoff Hzl
  isplitr
  · ipureintro; exact Hc
  iintro %i0 %γ ⟨Hk, Hc, Hf⟩
  -- (D67 step 2c) the creator reads nothing of the committed hook keys
  imod hkcLaw_inv γ P (W γ) (Pk γ) (hkData P D) $$ Hc with #Hl
  imod Hmk $$ %γ Hk with ⟨HW, HPk⟩
  imodintro
  iframe HW HPk Hf Hl
  simp only [BModeF.at, kbIcM]
  itrivial

/-- (G1 (β), 2026-11-29) **What `OpenBackend` gives beyond `newPostKM`, in the backend's mode `md`**: plain, the
claim on the file's name `path` (`bPath`) and the crash laws' token when the database syncs (`dbOpts`, as
before); in crash mode, the commit invariant holding bbolt's crash record and the payload (`cmtInvKc`), the
caller's `Qc` and the directory's side of the name (`nameDirF`) (`backend.New.spec`'s `newOutM`), and the path side's
half of the generation's inode (`inoCur γ.db ½ i0`, landing 1, 2026-12-18), and the opener's parked quarter
(`inoPark γ.db i0 gq`, #92 landing 2b-2 stage 1). -/
def openOutM (path : GoString) (γ : BNames) (P : BParams) (W Pk : BNames → IProp GF) (noFsync : Bool)
    (Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (i0 : Fs.Ino) (md : BModeF HasLC.hasLC GF)
    -- (backend-il item (i), ledger 2026-12-12; I-B, I-L) the commit invariant at the opener's `Pr` and `Hk`
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : BNames → Data → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  match md with
  | .plain => iprop(backend.bPath γ.db path ∗ (⌜noFsync = false⌝ -∗ backend.dbOptsV γ.db))
  | .crash KB IC Out gic gout γt gq _ _ => iprop(cmtInvKc γ P (W γ) (Pk γ) KB IC Out gic gout γt (Hk γ) (Pr γ) ∗ (∃ oc, Qo (oc, i0)) ∗
      onFs iprop(∃ (j : Fs.Ino) (b : GoString), backend.nameDirF path j b) ∗ backend.inoCur γ.db (1 : Qp).half.half i0 ∗
      backend.inoPark γ.db i0 gq)

/-- The crash-mode commit invariant gets the post-hook lock resource `Pkh`.
The caller takes the same file and directory resources as for `openOutM`. -/
def openOutMH (path : GoString) (γ : BNames) (P : BParams) (W Pk Pkh : BNames → IProp GF) (noFsync : Bool)
    (Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (i0 : Fs.Ino) (md : BModeF HasLC.hasLC GF)
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : BNames → Data → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  match md with
  | .plain => iprop(backend.bPath γ.db path ∗ (⌜noFsync = false⌝ -∗ backend.dbOptsV γ.db))
  | .crash KB IC Out gic gout γt gq _ _ => iprop(cmtInvKcH γ P (W γ) (Pk γ) (Pkh γ) (Pr γ) KB IC Out gic gout γt (Hk γ) ∗ (∃ oc, Qo (oc, i0)) ∗
      onFs iprop(∃ (j : Fs.Ino) (b : GoString), backend.nameDirF path j b) ∗ backend.inoCur γ.db (1 : Qp).half.half i0 ∗
      backend.inoPark γ.db i0 gq)

end preds

end storage
end EtcdGrove
end Perennial
