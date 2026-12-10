/- Lean-first (no Rocq counterpart).

**`bootstrap`'s `haveWAL` path at a first start's torn blank WAL ends in `Fatal`** (F12 (D1) step 3, 2026-12-10;
`memberAreasLeft`'s case (D), `BootLeft.lean`; `openWALFromSnapshot.spec`'s `hard`, coordinator-E #84 7589517042).

`bootFirstG.haveTorn_hard`: `bootFirstG.haveTorn.law` (`BootFirstG.lean`, unchanged) at the WAL's files carrying the
hard-stop witness (`walFilesSnapTH true`: `walDecStopI` at their incarnation, which `Unsaved`'s pin mints when its
answer is not `true` at a blank WAL, `wal.Unsaved.spec`'s F12 clause), over `openWALFromSnapshot.spec` at `hard`:
`bootstrapWALFromSnapshot(cfg, bkl)`'s first call `openWALFromSnapshot(cfg, be.snapshot)` does not return (its
`ReadAll` fails at the hard stop or the `Type`-0 record; `errors.Is(err, io.ErrUnexpectedEOF)` false -> `Fatal`, or
true -> `Repair` (no truncation of a hard tail) -> the next `ReadAll` fails -> `Fatal`). Go: bootstrap.go:840-866 at
the etcd fork; `TestTornFirstSaveMidSector` (`nonissues/etcd-wal-torn-tail-mid-sector.md`), WT-1
(`nonissues/etcd-wal-torn-type-byte-unbootable.md`). The path ends before `catchUpWithBackend`.

Not here: the `haveWAL` path's earlier steps at (D) (`bootFirstG.haveBackend.law`, `bootFirstG.haveDirW.law`), whose
generic resources must carry these files and the witness to `Fh2` (`bootstrapBackend(haveWAL = true)`'s
`recoverSnapshot` reads the WAL through `ValidSnapshotEntries`). Defs tier: the callee spec is a hypothesis.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.BootFirstG
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.openWALFromSnapshot

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section hard
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The `haveWAL` path's WAL step at a hard-stop tail**: `bootstrapWALFromSnapshot`'s input there (the backend
record, its snapshot argument, the WAL's files with the witness `walDecStopI`, the area's share). -/
def bootFirstG.hardFh2 (bdq sdq : DFrac) (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp)
    (bkl : Loc) : IProp GF :=
  iprop(∃ (bb : bootstrappedBackend) (so : Option SnapC), bkl ↦{bdq} bb ∗ snapOptCC bb.snapshot' sdq so ∗
    walFilesSnapTH true a id cid σ Hs (snapPairOf (so.map SnapC.model)) ∗ walAreaHeld a qp)

/-- See the file header. -/
theorem bootFirstG.haveTorn_hard [inj : go.BasicIntoValInj] (hOpen : openWALFromSnapshot.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bdq sdq : DFrac) (a : WalA GF) (id cid : w64)
    (σ : StorContents) (Hs : WalHist) (qp : Qp)
    (hU : cfg.UnsafeNoFsync' = false) (hD : a.dir = cfg.DedicatedWALDir') (hN : a.dir ≠ [])
    (hA : WalFs.InArea a.r a.dir go!"wal") (hC : cleanAbsPath a.r) (hP : Fs.PathFits a.dir) :
    bootFirstG.haveTorn.law (GF := GF) (hG := hG) cfg (bootFirstG.hardFh2 bdq sdq a id cid σ Hs qp) := by
  intro bp
  wp_start as ⟨#Hlg, Hh⟩
  iunfold bootFirstG.hardFh2 at Hh
  icases Hh with ⟨%bb, %so, Hbp, Hsnap, Hfiles, Hheld⟩
  wp_auto
  icases typedPointsto_not_null_dup _ _ _ $$ Hbp with ⟨Hbp, %Hbpnn⟩
  iStructNamedPrefix Hbp "B"
  (try wp_auto)
  wp_apply (hOpen true cfg bb.snapshot' sdq so a id cid σ Hs qp hU hD hN hA hC hP) $$ [Hsnap Hfiles Hheld]
    as %w %hp %esl %sp' %mp Hf
  · iframe Hlg Hsnap Hfiles Hheld
  iexfalso
  iexact Hf

end hard

end EtcdGrove
end Perennial
