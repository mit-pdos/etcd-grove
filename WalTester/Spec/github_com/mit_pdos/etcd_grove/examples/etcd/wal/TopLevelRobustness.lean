/- Lean-first (no Rocq counterpart).

# The WAL tester (`examples/etcd/wal`): the top-level robustness result, stated

`etcd_wal_safe`: the tester's crash safety (`etcd_wal_crash_safety_bounded`,
`WalTester/Proof/.../examples/etcd/wal/Adequacy.lean`) as an instance of the generic robustness statement
(`Robustness/Statement.lean`, `Robust crashing stable g threads bound`: in every execution of the
machines that may crash and restart and of those that never crash, each a fresh Go process, of
fewer than `bound` steps along which every machine keeps fewer than `threads` threads, no thread is
stuck and none has an unrecovered panic). The tester runs alone on one machine that may crash at any
step and restart. The tester checks the WAL against its oracle and panics on a violation, so its
robustness is the WAL's crash correctness as `Main` checks it (`notes/wal-units/tester.md`).

Its semantics is the file extension's own (`fsExtsSemantics`), and its **environment assumptions**
(`Fs.EnvAssumption (StepAssumption.and tSQ (NoFileMax tIo)) tQ`, on every step of the execution; an execution
that takes a step they exclude is covered up to that step) are `tSQ` (no I/O error where a success exists,
no lock or mapping error, on any file or path: `NoIoErr`, `NoMapLockErr`), **no file reaching ext4's
largest file size** (`NoFileMax tIo`, 2026-12-05, #50 7436803699: no `pwrite` starts at or past
`maxBytes`, 16 TiB, and no `ftruncate` or `fallocate` targets past it, on any file, the WAL's among them;
covered executions exclude a file reaching that limit, up to the step that would fail there with
`EFBIG`), and `tQ` (a crash keeps no CRC collision in the WAL's images),
`WalTester/Proof/.../TopLevelDefs.lean`. (Until 2026-12-04 the file extension's semantics restricted by
`tSQ` and `tQ`, `tExtsSem`, #50.) The file state as
on disk (`FsInit`) is an assumption here, as in the osfs examples.

The assumptions, all start state: the file state as on disk (`Hinit`, `hRe`), the area and the oracle's
directory two distinct roots of the tree (`hr`, `ho`, `hne`), and the first boot's facts (`Hfirst`). The
directories' paths are checked by the program (`Main` returns unless `dirOk` accepts both).

The bounds (`TopLevelDefs.lean`): `tStepBound` (`2 ^ 62`), the proof's limit (the WAL's file counter is a
Go `int` and the WAL spends one receipt per step); `tThreads` (`tStepBound + 1`), no thread bound (an
execution within the step bound never has that many live threads).

Trusted: the translations of the tester, `durable`, the WAL and the packages they call; the packages'
`Assumptions`; the file extension's semantics and the environment assumptions `tSQ`, `NoFileMax tIo` and `tQ`; and the axioms `#print axioms
etcd_wal_safe` lists (`etc/tcb-collections/wal-safe.txt`; `proto.UnmarshalWalRecordE.wp_proof` no more
since 2026-12-03, a theorem over the protobuf model's code).

This file only states it (to audit); the proof is in
`WalTester/Proof/github_com/mit_pdos/etcd_grove/examples/etcd/wal/TopLevelRobustness.lean`.

**The `fips140` setting** (an assumption on the machines' initial state, the plain line before the
conclusion): every process is launched with `GODEBUG`'s `fips140` setting unset or `off`
(`crypto.fips140.godebugFips140`, Perennial's opaque text of the setting). The model has one
`godebugFips140` for all machines, which is the same condition on each of them. Go reads the setting
once, at `crypto/internal/fips140`'s `init` (which the program runs: raft imports `crypto/rand`), and it
cannot change afterwards. Any value other than `on`, `only`, `debug`, `off` or `""` panics there;
`on`, `only` and `debug` turn on FIPS 140-3 mode, which the models do not describe.
-/
module

public import WalTester.Proof.github_com.mit_pdos.etcd_grove.examples.etcd.wal.TopLevelDefs
public import Robustness.Statement
public import GooseLang.Ext.Fs.EnvAssumption

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_wal

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3 Fs WalEnc WalFs

attribute [local instance] fsExts fsExtsInterp fsExtsSemantics fsExts_hasFs fsExts_hasClock

section statement
-- the assumptions are named for the reader
set_option linter.unusedVariables false
variable [GoGlobalContext]

/-- **The WAL tester is robust** (see the file header): `bootWal area orDir` alone on one machine that
may crash at any step and restart, a fresh Go process (`Robust`'s assumption), its file state as on disk,
the area and the oracle directory two distinct roots (`e.jr`, `e.jo` of the roots `e.R`) and the first
boot's facts (`tFirst`: no WAL in the area, no oracle file): in every execution of fewer than
`tStepBound` steps every step of which satisfies the environment assumptions
(`Fs.EnvAssumption (StepAssumption.and tSQ (NoFileMax tIo)) tQ`),
no thread is stuck and none has an unrecovered panic. -/
def etcd_wal_safe.spec : Prop :=
  ∀ [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.go_uber_org.zap.Assumptions]
    [github_com.mit_pdos.etcd_grove.examples.etcd.wal.Assumptions] [os.Assumptions]
    [github_com.mit_pdos.etcd_grove.examples.lib.durable.Assumptions]
    [_root_.Perennial.internal.filepathlite.Assumptions]
    [_root_.Perennial.path.filepath.Assumptions] [syscall.Assumptions]
    [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]
    [go_etcd_io.etcd.server.v3.storage.wal.Assumptions] [go_etcd_io.raft.v3.Assumptions]
    [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.strings.Assumptions]
    [go_etcd_io.etcd.pkg.v3.ioutil.Assumptions] [_root_.Perennial.encoding.binary.Assumptions]
    [_root_.Perennial.bufio.Assumptions] [go_etcd_io.etcd.pkg.v3.crc.Assumptions]
    [hash.crc32.Assumptions] [go_etcd_io.etcd.pkg.v3.pbutil.Assumptions] [go_uber_org.zap.Assumptions]
    [_root_.Perennial.time.Assumptions] [_root_.Perennial.io.Assumptions]
    [_root_.Perennial.internal.stringslite.Assumptions]
    (σ : state) (g : GlobalState) (e : TEnv)
    (Hinit : FsInit (extLocal fsExt σ.world)) (hRe : (extLocal fsExt σ.world).fs.roots = e.R)
    (hr : (e.area, e.jr) ∈ e.R) (ho : (e.orDir, e.jo) ∈ e.R) (hne : e.jo ≠ e.jr)
    (Hfirst : tFirst e ((extLocal fsExt σ.world).fs.treeDur, [])),
    (crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off") →
    Robustness.RobustWithAssumption (Fs.EnvAssumption (StepAssumption.and tSQ (NoFileMax tIo)) tQ)
      [(bootWal e.area e.orDir, σ)] []
      g (threads := tThreads) (bound := tStepBound)

end statement

end etcd_wal
end EtcdGrove
end Perennial

end
