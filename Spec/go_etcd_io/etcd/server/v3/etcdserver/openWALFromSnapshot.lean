/-
`openWALFromSnapshot(cfg, snapshot)` (`bootstrap.go:826-866` at the etcd fork `fc5c79be47b2`), with its body since the
bootstrap restart's S0: `bootstrapWALFromSnapshot`'s WAL read, leaf S2 of #34's restart plan (2026-11-30). Lean-first.
Its vocabulary: `Proof/.../etcdserver/OpenWalDefs.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.OpenWalDefs
public import Proof.go_etcd_io.raft.v3.PbContentOwn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver
public import Spec.go_uber_org.zap.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **`openWALFromSnapshot(cfg, snapshot)` on a restart's files**: in the WAL area `a` (its directory the
configuration's dedicated WAL directory, `a.dir`, named `wal` in the area's root `a.r`), with a zap logger,
`cfg.UnsafeNoFsync` false, the snapshot argument `sp` (`nil`, or a `*raftpb.Snapshot` holding `sn` at its wire content: `snapOptCC`; bootstrap
restart S5, 2026-12-03: until then `snapOpt`, whose conf state has no unknown fields, which `bootstrapBackend`'s
snapshot, a clone of a WAL record's, need not meet; only its index and term are read), the
files a restart reads (`walFilesSnapT`: `walFilesC a id cid σ Hs true`, whose newest valid snapshot record is the
argument's `(index, term)`, `snapPairOf (so.map SnapC.model)`, `(0, 0)` for `nil`, or whose incarnation is torn, `walTornI`: then `ReadAll`
fails and the call `Fatal`s; 2026-12-02, widened from `walFilesSnap`, `RestartSnaps.lean`) and the area's share beside them (`walAreaHeld`):
if it returns, the WAL `w` open (`walReopened`: the files' history with the drop record the read left pending
appended, synced and named; the read `σr` is the one `ReadAll` makes from `snapPairOf (so.map SnapC.model)`), its hard state and
entries the read's (`walSrvP`'s objects), the snapshot argument back, and a fresh `*snapshotMetadata` naming the
member `id` of the cluster `cid` (the files' metadata, `walMetaEnc id cid`). Any failure (`Open`'s, `ReadAll`'s
once repaired or not repairable, `Repair`'s, `RecordSnapshotDrop`'s) is `lg.Fatal`: no return.

Why it is true of Go: `walsnap` holds `snapshot.Metadata`'s index and term (`new(…GetIndex())`, `GetTerm()`), or
nothing for `nil`; `wal.Open(cfg.Logger, cfg.WALDir(), &walsnap)` (`Open.spec`: the files are there, `o ≠ none`)
then `ReadAll` (`ReadAll.spec`, its error `errIsTerm`: at the newest valid record, the only one whose read the files' facts
determine); on its failure `Close` (state `failed`), `errors.Is(err, io.ErrUnexpectedEOF)`, `Repair` once (the
files are unchanged: `Repair.spec`'s update commits `o`) and again; on success `RecordSnapshotDrop` (the pending
drop), then `unmarshalWALMetadata(wmetadata)` of `walMetaEnc id cid` (the etcd fork `d60ae0595`).

**Not yet `bootstrapRestartContract`'s WAL half** (`wal.restartOk`): see `OpenWalDefs.lean`'s header for the two
bridges it needs (the shared handle's fresh room; the read as `walRead Hs`).

(F12 (D1), 2026-12-10, coordinator-E #84 7589517042) **At `hard`** (a first start's torn blank WAL,
`memberAreasLeft`'s case (D)), the files carry `walDecStopI` at their incarnation (`walFilesSnapTH true`) and the call
does not return: `ReadAll` fails at the hard stop or the `Type`-0 record (`WAL.ReadAll.spec` at `hard`); then
`errors.Is(err, io.ErrUnexpectedEOF)` is false and the code `Fatal`s, or it is true, `Repair` runs and the next
`ReadAll` fails again, and the code `Fatal`s as already repaired (bootstrap.go:840-860;
`TestTornFirstSaveMidSector`, WT-1). (F12 (D1e), coordinator-E #84 7592991592) The witness at `hard` may instead be
`walTornI` (a crash-recorded `Type`-0 record): `ReadAll` fails there ("unexpected block type", S/wal.go:756;
`WAL.ReadAll.spec`'s R1, `Pt := False`), `errors.Is(err, io.ErrUnexpectedEOF)` is false and the code `Fatal`s; were it
true, `Repair` keeps the incarnation and the next `ReadAll` fails the same way. At `hard = false` this is the text before (`walFilesSnapTH false ⊣⊢
walFilesSnapT`). -/
abbrev openWALFromSnapshot.spec : Prop :=
  ∀ (hard : Bool) [inj : go.BasicIntoValInj] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (sp : Loc) (dq : DFrac)
    (so : Option SnapC) (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp),
  cfg.UnsafeNoFsync' = false → a.dir = cfg.DedicatedWALDir' → a.dir ≠ [] →
  WalFs.InArea a.r a.dir go!"wal" → cleanAbsPath a.r → Fs.PathFits a.dir →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      snapOptCC sp dq so ∗ walFilesSnapTH hard a id cid σ Hs (snapPairOf (so.map SnapC.model)) ∗
      walAreaHeld a qp }}
    (App (App (Val (@! openWALFromSnapshot)) (Val #cfg)) (Val #sp))
  {{ (w hp : Loc) (esl : GoSlice) (sp' mp : Loc),
      RET (PairV (PairV (PairV (PairV #w #hp) #esl) #sp') #mp);
      if hard then False else
      ⌜sp' = sp⌝ ∗ snapOptCC sp dq so ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ WalFs.walAreaRes a.jr)) ∗
      mp ↦ snapshotMetadata.mk id cid ∗
      ∃ (σr : StorContents) (esL : List Loc), walSrvP.hsIn hp σr.hs ∗ esl ↦*□ esL ∗
        WalFs.walEntsIn walSrvP esL σr.ents ∗ walReopened a inj id cid w σ Hs (snapPairOf (so.map SnapC.model)) σr }}

end spec

end EtcdGrove
end Perennial
