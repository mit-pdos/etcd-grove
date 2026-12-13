# The interim bootstrap axioms promise `FsNoErrAll` (#85, 2026-12-10)

**Axioms.** `bootstrap.wp_proofOne` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/bootstrapOne.lean`, statement
`bootstrap.specOne`), `bootstrap.wp_proofUnserved` (`bootstrapUnserved.lean`, `bootstrap.specUnserved`),
`bootstrap.wp_proof_dist` (`bootstrapDist.lean`, `bootstrap.specDist`), on `lean` at `6752ff6bbe`.

**Verdict.** False as stated (found by the #85 lead's analysis, #85 7598665942; a spec bug of this repository, not an
etcd bug: Go's `bootstrap` is not at fault). Fixed 2026-12-10 (branch `i85-fsctx/2026-12-10`; coordinator-E #85
7598656944, 7598717954): each statement gains the premise `bootFs.fsCtx.law`
(`Proof/go_etcd_io/etcd/server/v3/etcdserver/BootFsCtx.lean`), so each axiom claims less. Ledger:
`notes/specs-only/ledger.md`, the entry of 2026-12-10 "#85 fsCtx".

## Why each is false

The three share the success arm: `err = nil ∗ bootOk cfg γ … b`. `bootOk` reaches `backend.onFs`
(`Proof/go_etcd_io/etcd/server/v3/storage/backend/InvBbolt.lean`), which is `False` unless `backend.theFs GF = some c`;
`theFs` is `some` exactly when an `FsCtx GF` exists, and an `FsCtx` holds `FsNoErrAll`: the program's file system
fails on no inode and no path (`NoIoErr` and `NoMapLockErr` at an `IoSet` covering everything). So a successful
return yields `FsNoErrAll`.

The premises give no such fact. The precondition's file-system part is `wal.bootRes cfg` (`specOne`,
`specUnserved`) or `wal.bootResLeftD cfg` (`specDist`): the WAL area's instances with `NoIoErr` (and `NoMapLockErr`'s
`open` clause) at the area's `IoSet`, which covers the data directory's WAL area and the paths below it, nothing else.
The pure premises are about the configuration, the URLs and the boot log.

## The refuting run (sketched, not built)

1. A file semantics `S` for `fsExt`: the etcd examples' semantics (`etcdFsSemStall`) restricted only by `NoIoErr` and
   `NoMapLockErr` at the WAL area's `IoSet` (as `wal.bootRes` asks), so that a step on a path outside it, say
   `/unrelated`, may fail with an I/O error. `FsSemOk` holds of it as of any restriction by a step assumption; the
   WAL area's instances (`wal.bootRes`'s) exist over it; `FsNoErrAll` does not hold (the path `/unrelated` is not
   covered), so `backend.theFs GF = none` and `backend.onFs _ = False`.
2. A first start on a fresh data directory at a one-member configuration (`etcdstart.urls1`): every premise of
   `bootstrap.specOne` holds (they are those the closed theorem `etcd_putget_safe` meets). `bootstrap` never touches
   `/unrelated`, so its run under `S` is the fault-free one, in which Go's `bootstrap` returns `err = nil` (the
   examples' first starts do).
3. The axiom's success arm then gives `bootOk`, hence `False`, after that return. The program
   `b, err := bootstrap(cfg); if err == nil { panic("ok") }` panics when run, and its triple with no panic is
   provable from the axiom (the `err = nil` branch is under `False`). The same for `specUnserved` (no other member
   served) and `specDist` (`bootRTOk` and `bootNetOk` hold of a one-member cluster).

## The fix

`bootFs.fsCtx.law : Prop := ∃ c, backend.theFs GF = some c`, the first premise of the three statements. Every caller
discharges it: the intermediate lemmas and proofs take it as a hypothesis and pass it on, and the closed theorems
(`etcd/all/Adequacy.lean`, `etcd/dist/{server,putget,putgetk}/AdequacyMember.lean`) prove it from their `etcdFsNoErr`
(`backend.theFs_eq`), the top-level statements' "the file system does not fail". No new open hypothesis, no Link
hypothesis. The rows: `/shared/tmp/etcd-grove-d4/i85/bdFs/ROWS.md`.
