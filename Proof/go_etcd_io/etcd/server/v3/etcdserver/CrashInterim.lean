/- Lean-first (no Rocq counterpart).

# C-I2, C-I3: `bootstrap` after a crash (interim axioms' statements, etcd-dist D6)

`notes/etcd-dist-d6.md`, "Crash interim axioms". **Statements, not yet axioms** (`abbrev <name>.law :
Prop`, used by nothing): laws on `bootstrap` (names-only in
the translation: its behavior is what its contracts say), retired by #34's proof of `bootstrap`
(`Proof/.../etcdserver/bootstrap.lean`, `BootParts.lean`) extended to the restart branch (T9) and to a
first start's leftovers (T3). No proof uses them yet: the member's first start (T7) takes
`bootstrapLeftContract`. (Bootstrap restart S5, 2026-12-03, twelfth session) C-I2's law
`bootstrapCrashContract.law` is gone: `bootstrapCrashContract` is proved from `bootstrap`'s code
(`bootstrapCrashContract_of_core`, `Spec/.../etcdserver/bootstrapRestartBranch.lean`; the server Link's
`wp_bootstrapCrashContract`), and `NewServer.specC` no longer takes it (`notes/bootstrap-restart-s5.md`, Packet).

**Both are about the fork with the torn-`Save` fix** (`upamanyus/etcd` branch
`goose-lean-fmt1c-crashfixes`, the etcd_safe pin `e94f33b50`, which carries it (first as `768ecf158` on `bc2b5f4d0`); `notes/etcd-dist-d6.md` §10, branch
`etcd-safe-walfix/2026-11-24`): `WAL.Save` with entries always ends with a state record, `ReadAll` drops
the trailing run of entry records (an unfinished `Save`), and `bootstrap` first checks `wal.Unsaved` and,
on `true`, removes the backend and calls `wal.Discard` (`DiscardUnsaved` before the pin `251a430ce`), which
renames a WAL that holds no state record, no snapshot record above index 0 and no entry record followed by
another record (it reads as `walFresh`) to the temporary directory `Create` removes, so that `bootstrap` takes the first-start branch. At the current pin (`bc2b5f4d0`,
`etc/goose.py`'s project `etcd`) neither axiom is true: there `ReadAll` keeps a torn `Save`'s entries
(`issues/raft-commit-lost-with-entries-kept.md`) and an unsaved WAL is restarted with `RestartNode` on
an empty log. **They are false of the pinned code, so they are not axioms** (review 2026-11-24): each
becomes `axiom <name>_holds : <name>.law` when the pin moves to the fix (the fix's phase P0), after the
restrictions its review asks for.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBoot
public import Proof.go_etcd_io.etcd.server.v3.storage.WalAreaFresh
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootValues

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- (C-I3) **The WAL area whose WAL directory is `dir`, holding an unsaved WAL**: `walAreaFresh`'s area
facts and resources with half of the root's call permission, and in place of no WAL (`walAbsent`) the
files of a closed WAL whose records read as `walFresh` (`walFiles`, any member and cluster in its
metadata; its files hold the other half of the call permission and the generation's lock token). Under
the fork's fix such a WAL is what `wal.Create` left, possibly with an unfinished first `Save` (entry
records and no state record), which `ReadAll` drops. **Wider than `wal.Unsaved`** (review 2026-11-24):
`walRead` drops snapshot records above the saved commit, so a history of one `SaveSnapshot` above index 0
also reads as `walFresh`, and `Unsaved` is false of it (Go then restarts). No producer of `walFiles` makes
such a history today (`walRecs_closeAU` needs the unfiltered fold), but a crash-side producer could: the
predicate is to be restated over the history (every operation a no-op `Save`, later the trailing entry
run of a torn first `Save`) before the law becomes an axiom. -/
def walAreaUnsaved (dir : GoString) : IProp GF :=
  iprop(∃ a : WalA GF, ⌜a.dir = dir ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable a.r ∗
      Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaRes a.jr ∗
      Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half)) ∗
    ∃ (id cid : w64), walFiles a id cid walFresh)

/-- (C-I3) **What a first start's `bootstrap` may find after a crash of an earlier first start**: the
configuration's dedicated WAL directory the member's, the WAL area fresh or holding an unsaved WAL
(`walAreaUnsaved`), and the data directory fresh (`dataDirFresh` and `dataAreaFresh`, as `wal.bootRes`).
The data area's leftovers (the backend file, `member/snap`) are not in it yet: their definition (T3) must
allow committed bucket creation (`CreateMetaBucket`, the stores' buckets) and exclude torn meta pages
(`issues/bbolt-init-not-crash-safe.md`) and a backend holding applied entries (review 2026-11-24,
`notes/axiom-review/c-i3-bootstrap-left.md`). `wal.bootRes cfg` is its first case. -/
def wal.bootResLeft (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : IProp GF :=
  iprop(⌜cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗
    (walAreaFresh (srvWalDirOf cfg.DataDir') ∨ walAreaUnsaved (srvWalDirOf cfg.DataDir')) ∗
    dataDirFresh cfg.DataDir' ∗ dataAreaFresh cfg.DataDir')

end defs

section boot
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- (C-I3) **`bootstrap`'s contract on a first start's leftovers**: `bootstrapContract` with the WAL's
slot `wal.bootRes cfg` widened to `wal.bootResLeft cfg`; the post unchanged (`bootOk`: a new member over
an empty backend). The frame `R` and the start condition `Fr` are `bootstrapContractF`'s. -/
def bootstrapLeftContract (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (ctxs : List (List w8)) (N : Nat) (dir : w64 → List GoString) (R : IProp GF := iprop(emp))
    (Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → Prop := bootCfgFresh) :
    IProp GF :=
  iprop(□ ({{ R ∗ ⌜bootCfgOk cfg ∧ Fr cfg U ∧ N + 7 + bootWB ≤ backend.wbInit ∧
          storage.dbOpensOk⌝ ∗
        zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
        wal.bootResLeft cfg ∗
        -- (keepfix (c), 2026-11-28) as `bootstrapContract`'s
        srvTermPos γ.cl }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err);
        R ∗ (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ bootOk cfg γ id ctxs N dir b) }}))

/-- (C-I3, the interim axiom's statement) **`bootstrap`'s first-start branch on a first start's leftovers**
(`bootstrapLeftContract`). Why it holds of the fixed fork (see the file header): an unsaved WAL is
renamed away by `wal.Discard` before anything else (one atomic rename to `Create`'s temporary
directory, then the parent's sync), after which `haveWAL` is false, as on a fresh WAL area; a leftover
`wal.tmp` is removed by `Create`. The data area's leftovers are not covered yet (see `wal.bootResLeft`);
a backend holding applied entries beside an unsaved WAL is likely reachable with the fork's fix (raft
hands out the bootstrap batch committed before its `Save`, etcd applies before `Save`, the backend
commits on its timer: code reading, review 2026-11-24, no test yet) and would make the fix's fresh
branch wrong there (T3, and an `issues/` file once a Go test shows it). Retired by #34's `bootstrap` proof over the fixed fork with these leftovers (T3). (AR-10 graceful rows, step 2, 2026-12-03; review C4,
`notes/axiom-review/restartdirs-bootstrap-posts.md`) Its `bootOk` post now also claims the restart directories'
row (`srvRestartDirs`): still true, its data directory being a fresh one; argue it again when this law is
restated over the data area's leftovers. -/
abbrev bootstrapLeftContract.law : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (ctxs : List (List w8)) (N : Nat) (dir : w64 → List GoString),
    ⊢ bootstrapLeftContract (GF := GF) cfg U γ id ctxs N dir

end boot

end EtcdGrove
end Perennial
