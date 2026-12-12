/- Lean-first (no Rocq counterpart).

**The restart walk's operations, as hypotheses** (theorem A M2, restart walk G3 piece 1, zeldovich-proving-3,
2026-12-11; branch `restartwalk/2026-12-11`). `bootstrap`'s restart branch (`bootstrap.go:52-158` at the etcd fork pin
`8b012706e4ed`: `wal.Exist`'s `true`, `wal.Unsaved`'s keep, `bootstrapBackend(cfg, true)` with `recoverSnapshot`,
`IsDirWriteable`, `bootstrapWALFromSnapshot` with its catch-up) runs over the code's handles the boot law gives at an
image (`ImgR.Specs`' `walOpen`'s `R.CodeW hG.goose_localGS γw`, `dataOpen`'s `R.CodeD`). Each Go call of the walk that the stores own
is an `abbrev … .spec : Prop` here (or, until its owner's text is agreed, a **named placeholder**: a field of
`RestartText`), and pieces 2-4 prove the walk from them (`RestartHyps`).

Owners (taken as hypotheses, never proved here):
* the WAL's calls (`walR.*`): raftcrash (I-W, I-R), as agreed through the coordinator on 2026-12-11: `Exist` answers
  `true`; `Unsaved` answers other than `(true, nil)`; `ValidSnapshotEntries` gives persistent per-record facts
  certified by `SD`; `IsDirWriteable` has no error arm (`Fs.FsNoErr`); the open is `openWALFromSnapshot.spec` at
  `hard = false`, from a snapshot argument that is one of the valid records or zero, its read-back a named predicate
  (`RestartWI.readR`); `Close` on the catch-up's error path; the open handle's hand-off;
* the data store's calls (`dataR_*`, kveq's draft `CodeD-ops-draft.md`, D9-D13): placeholders `RestartText.d*`, over
  `CodeD L γd γf` once raftcrash adds the floor `γf` to the code families (M9); the image facts are kveq's `dbCert` and
  `dsRt` (`dbCert`/`dsRt` below: the ledger's text, kveq-data `7fa0408134` and `55c05255dc`, its `walCommitLb` a
  placeholder field of `RestartDI` until raftcrash names it);
* C12, the catch-up (`bwal.catchUpWithBackend`, `bootstrap.go:782`): walcu (`catchUpRel`, `raftBootFix`), placeholder
  `RestartText.catchUp`; the walk threads only the open WAL `WO` through it and passes the data side's facts (`Clb`
  with the term at `ci`, `committedAtTerm`, `SD ci`, the membership at `ci`);
* `codeR_restart.law` (raftcrash): placeholder `RestartText.codeRRestart`.

Fatal and Panic are `AngelicExit`: a call that `Fatal`s on a failure has no exit arm in its post (the triple is about
the returns), as `openWALFromSnapshot.spec`. Errors that `bootstrap` returns are exit arms (`⌜err ≠ nil⌝`).

Defs tier: hypotheses (`abbrev … : Prop`, structures of them), no proof. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FacadeImage
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.openWALFromSnapshot
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PkgInit
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BootFixTie
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Maps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.SrvRowsFromImage

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section ifaces

/-- **The open WAL's families at a restart** (I-W, I-R, I-S, I-CU; raftcrash's to realize, over the WAL keep's
representation `WalU`):
* `sdAt γw γd γf`: the WAL keep `γw` is at the data store's certificates `SD L γd γf` (`walOpen`'s, which states the
  keep's crash law at them), persistent;
* `recR γw p i t`: the WAL at `γw` holds a **valid snapshot record** at `p` (a `*walpb.Snapshot`) of index `i` and term
  `t` (`wal.ValidSnapshotEntries`, `wal.go`'s `validSnapshotEntries`: at or below the commit of the hard state saved
  after it), persistent;
* `WO γw w`: the **open WAL** at the handle `w` (`openWALFromSnapshot`'s `wal.Open` then `ReadAll`, `bootstrap.go:848`),
  exclusive: the handle's room, and the keep's tie to raft's restart state (I-CU: the state the catch-up raises stays
  in the keep until `RestartNode`'s handover takes it, coordinator 2026-12-11 on C12);
* `readR γw w hp esl mp`: the **read-back** at `w` (`ReadAll`'s hard state at `hp`, entries in `esl`, the metadata
  record at `mp`): what `bootstrapWALFromSnapshot` stores in the `bootstrappedWAL` record (`bootstrap.go:696-705`);
* `WOh γw w`: the open WAL **handed off** to `serverstorage.NewStorage` (`bootstrap.go` `bootstrapStorage`, `:231`; the
  raft node's storage, `newRaftNode`), what `codeR_restart.law` takes. -/
structure RestartWI [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] (GF : BundledGFunctors) where
  sdAt : GName → GName → GName → IProp GF
  sdAt_persistent : ∀ γw γd γf, Persistent (sdAt γw γd γf)
  recR : GName → Loc → w64 → w64 → IProp GF
  recR_persistent : ∀ γw p i t, Persistent (recR γw p i t)
  WO : GName → Loc → IProp GF
  readR : GName → Loc → Loc → GoSlice → Loc → IProp GF
  WOh : GName → Loc → IProp GF

/-- **The WAL's durable commit lower bound** (I-S, I-W; kveq-data `55c05255dc`'s `walCommitLb γw c`: raftcrash's
persistent, monotone lower bound on the member's durable WAL hard-state commit, minted at `notifyc` and at boot from the
opened WAL). **A placeholder** for raftcrash's name, which replaces this field when it is given. -/
structure RestartDI [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] (GF : BundledGFunctors) where
  walCommitLb : GName → Nat → IProp GF
  walCommitLb_persistent : ∀ γw c, Persistent (walCommitLb γw c)

attribute [instance] RestartDI.walCommitLb_persistent

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-! Temporary copies (`RestartTmp`, delete on merge): kveq's `dsRt`/`dbCert` (ledger 7fa0408134, 55c05255dc), here
until kveq's definitions reach this branch; then every `RestartTmp.x` becomes kveq's `x` and this namespace goes. -/
namespace RestartTmp

/-- **The backend's raft-term row** (I-B, I-L, I-S, I-W; the ledger's text, kveq-data `7fa0408134` and its amendment
`55c05255dc`, route (a); kveq's, copied here until it lands on this branch's base): the backend `D` at index `0`, or its
raft-term key `(metaIdx D, rt)` certified (`srvRtCert`), or `D`'s index at most the WAL's durable commit
(`walCommitLb`, the backend never ahead of the WAL when it came from a snapshot, D13/D14). -/
def dsRt (Di : RestartDI GF) (cl : Cluster) (γw : GName) (D : backend.Data) : IProp GF :=
  iprop(⌜metaIdx D = W64 0⌝ ∨
    (∃ rt : w64, ⌜rt ≠ W64 0 ∧ metaRaftTermOf D = some (metaIdx D, rt)⌝ ∗ □ srvRtCert cl (metaIdx D) rt) ∨
    (∃ c : Nat, Di.walCommitLb γw c ∗ ⌜uint.nat (metaIdx D) ≤ c⌝))

instance dsRt_persistent (Di : RestartDI GF) (cl : Cluster) (γw : GName) (D : backend.Data) :
    Persistent (dsRt Di cl γw D) := by
  unfold dsRt; infer_instance

/-- (M2) **A durable backend's image certificate** (I-B, I-L, I-CU; persistent; the ledger's text, kveq-data
`7fa0408134` with `55c05255dc`'s `γw`; kveq's, copied here until it lands on this branch's base): what the restart
contract reads back from the backend `D` (`srvCrashImageAt`'s rows, `InvCrashImage.lean:182-207`;
`bootstrap.go:782-839`): the network's image certificate at its stored index (`srvImageOn`: `srvRLogLb` of a committed
prefix `A`, `mvccImage D (kvModel A)`, the rest buckets, the stored pair a committed entry `srvCIPair`), the membership
row (`confAt`/`confRowW`), and the raft-term row `dsRt`. -/
def dbCert (Di : RestartDI GF) (γ : SrvRaft) (γw : GName) (D : backend.Data) : IProp GF :=
  iprop(srvImageOn γ (metaIdx D) D ∗
    (∃ m : Membership, confAt γ.cl (uint.nat (metaIdx D)) m ∗ confRowW γ.cl (metaIdx D) D m) ∗
    RestartTmp.dsRt Di γ.cl γw D)

instance dbCert_persistent (Di : RestartDI GF) (γ : SrvRaft) (γw : GName) (D : backend.Data) :
    Persistent (dbCert Di γ γw D) := by
  unfold dbCert; infer_instance

end RestartTmp

end ifaces

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **`wal.Exist(cfg.WALDir())` at an image** (I-W; `bootstrap.go:75`, `wal/util.go` `Exist`): a read; `true`, the
WAL keep's code handle back. At an image the WAL has a `Save` (`walOpen`'s premise `mhist (αw w) ≠ []`), so its
directory is durably named. -/
abbrev walR.Exist.spec (R : ImgR GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    Prop :=
  ∀ γw : GName,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ R.CodeW hG.goose_localGS γw }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #cfg.DedicatedWALDir'))
  {{ (b : Bool), RET #b; ⌜b = true⌝ ∗ R.CodeW hG.goose_localGS γw }}

/-- **`wal.Unsaved(cfg.Logger, cfg.WALDir())` at an image** (I-W; `bootstrap.go:89`, `unsaved.go`): a read; never
`(true, nil)` (the WAL has a `Save`), so `bootstrap` keeps it (`haveWAL` stays `true`); the handle back. -/
abbrev walR.Unsaved.spec (R : ImgR GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    Prop :=
  ∀ γw : GName,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
      R.CodeW hG.goose_localGS γw }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Unsaved)) (Val #cfg.Logger'))
      (Val #cfg.DedicatedWALDir'))
  {{ (b : Bool) (err : GoInterface), RET (PairV #b #err);
      ⌜¬ (b = true ∧ err = GoInterface.nil)⌝ ∗ R.CodeW hG.goose_localGS γw }}

/-- **`wal.ValidSnapshotEntries(cfg.Logger, cfg.WALDir())` at an image** (I-W, I-S; `bootstrap.go:527` in
`recoverSnapshot`): a read; on success the slice of the WAL's valid snapshot records, each with its persistent fact
`recR` and the data store's certificate `SD` of its index (C9, ruling (B): the WAL keep holds every read's, at the
certificates `sdAt` names); an error is returned by `recoverSnapshot` and `bootstrap` (an exit arm). The handle back. -/
abbrev walR.ValidSnapshotEntries.spec (R : ImgR GF) (W : RestartWI GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ γw γd γf : GName,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
      W.sdAt γw γd γf ∗ R.CodeW hG.goose_localGS γw }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #cfg.Logger'))
      (Val #cfg.DedicatedWALDir'))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err); R.CodeW hG.goose_localGS γw ∗
      (⌜err ≠ GoInterface.nil⌝ ∨
        ⌜err = GoInterface.nil⌝ ∗ ∃ ps : List Loc, sl ↦*□ ps ∗
          [∗list] p ∈ ps, ∃ i t : w64, W.recR γw p i t ∗ R.SD hG.goose_localGS γd γf (uint.nat i)) }}

/-- **`fileutil.IsDirWriteable(cfg.WALDir())` at an image** (I-W; `bootstrap.go:107`): no error arm (the store's
no-error premise, `Fs.FsNoErr`/`FsNoErrOn`, coordinator 2026-12-11 for raftcrash's F3); the handle back. -/
abbrev walR.dirW.spec (R : ImgR GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    Prop :=
  ∀ γw : GName,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ R.CodeW hG.goose_localGS γw }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #cfg.DedicatedWALDir'))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ R.CodeW hG.goose_localGS γw }}

/-- **`openWALFromSnapshot(cfg, sp)` at an image** (I-W, I-R, I-CU; `bootstrap.go:848-889`; `openWALFromSnapshot.spec`
at `hard = false`, which raftcrash's realization applies to the keep's files): from the code handle and a snapshot
argument `sp` holding `so` whose `(index, term)` is zero (`nil`: no valid record) or one of the WAL's valid records
(`recoverSnapshot`'s newest, `bootstrap.go:536-545`), it returns the open WAL `WO` at `w`, the read-back `readR`, and
the snapshot argument back. `Open`'s, `ReadAll`'s (after `Repair`), `Repair`'s and `RecordSnapshotDrop`'s failures are
`Fatal` (`AngelicExit`): no arm. `cfg.UnsafeNoFsync` is false (R8, the deployment's configuration). -/
abbrev walR.open.spec (R : ImgR GF) (W : RestartWI GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ (γw : GName) (sp : Loc) (dq : DFrac) (so : Option SnapC),
  cfg.UnsafeNoFsync' = false →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      snapOptCC sp dq so ∗ R.CodeW hG.goose_localGS γw ∗
      (⌜snapPairOf (so.map SnapC.model) = (W64 0, W64 0)⌝ ∨
        ∃ p : Loc, W.recR γw p (snapPairOf (so.map SnapC.model)).1 (snapPairOf (so.map SnapC.model)).2) }}
    (App (App (Val (@! openWALFromSnapshot)) (Val #cfg)) (Val #sp))
  {{ (w hp : Loc) (esl : GoSlice) (sp' mp : Loc),
      RET (PairV (PairV (PairV (PairV #w #hp) #esl) #sp') #mp);
      ⌜sp' = sp⌝ ∗ snapOptCC sp dq so ∗ W.WO γw w ∗ W.readR γw w hp esl mp }}

/-- **`bwal.w.Close()` on the catch-up's error path** (I-W; `bootstrap.go:707`): the open WAL closed; `bootstrap`
returns the catch-up's error (an exit arm), so nothing comes back to the walk (the keep holds the crash's share). -/
abbrev walR.close.spec (W : RestartWI GF) : Prop :=
  ∀ (γw : GName) (w : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ W.WO γw w }}
    (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!! go!"Close")) (Val #()))
  {{ (err : GoInterface), RET #err; True }}

/-- **The open WAL's hand-off** (I-W, I-R; `bootstrapStorage`, `bootstrap.go:231-240`, then `newRaftNode`'s storage):
the walk's open WAL becomes the form `codeR_restart.law` takes. A ghost step (no Go call: the record's field moves);
raftcrash's text may refine it. -/
abbrev walR.handover.law (W : RestartWI GF) : Prop :=
  ∀ (γw : GName) (w : Loc), ⊢ W.WO γw w -∗ W.WOh γw w

/-- **C12, `bwal.catchUpWithBackend(cfg, be)` at a restart** (I-CU, I-W, I-R; walcu's provisional text, 2026-12-11,
via the coordinator; walcu `6943b2ee1c` proves its pieces; `bootstrap.go:782-839`): on the open WAL `WO γw v.w' w S`
(walcu's form: the WAL's abstract state `w` and raft's restart state `S`, which stays in it and moves at `RestartNode`
through `codeR_restart.law`), the open backend `BR γd be D` with its certificate `dbCert` and the data store's record
`SD` at its index, it returns `nil` (the write errors are excluded by etcd's fsync model, the pre-write ones by
`dbCert`'s `dsRt` and F2; a `Fatal` is an exit), the backend back, and the WAL either unchanged or grown by the
catch-up's write (`CR`, walcu's `catchUpRelR`) to the raised state's records, read-back certified. Parameters until
the owners' names reach this branch: `WOc` (raftcrash's keep arm, `[P]`), `BR` (kveq's open backend), `CR`
(`catchUpRelR`, `robust/WalCatchUpRel.lean` on walcu), and `MR`, the open backend's read view (walcu `aa95aa23f9`:
`schema.ReadConsistentIndexRaftTerm` is proved over `metaReadTxR`, `MetaReadR.lean`: `metaReadTx` with the raft-term
read under the same token; so `BR`'s contract hands out `MR γd be D` := `metaReadTxR` of `be`'s `ReadTx()`, persistent;
who discharges it, kveq's `dataOpen` or the walk, is settled at the D10 merge). `RestartText.catchUp` is this at the
member once they do. -/
abbrev walCatchUp.spec (R : ImgR GF) (Di : RestartDI GF)
    (WOc : GName → Loc → Robust.WalAbs → RaftState → IProp GF)
    (BR : GName → GoInterface → backend.Data → IProp GF)
    (CR : StorContents → StorContents → Robust.WalAbs → Robust.WalAbs → Prop)
    (MR : GName → GoInterface → backend.Data → IProp GF) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bw : Loc) (v : bootstrappedWAL) (γ : SrvRaft)
    (γw γd γf : GName) (w : Robust.WalAbs) (S : RaftState) (be : GoInterface) (D : backend.Data),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      bw ↦ v ∗ WOc γw v.w' w S ∗ BR γd be D ∗ MR γd be D ∗ RestartTmp.dbCert Di γ γw D ∗
      R.SD hG.goose_localGS γd γf (uint.nat (metaIdx D)) }}
    (App (App (Val (bw @!! go.GoType.PointerType bootstrappedWAL.ty @!! go!"catchUpWithBackend")) (Val #cfg))
      (Val #be))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ BR γd be D ∗
      ∃ (v' : bootstrappedWAL) (w' : Robust.WalAbs), bw ↦ v' ∗ WOc γw v'.w' w' S ∗
        (⌜w' = w⌝ ∨ ∃ σ0 σ' : StorContents, ⌜CR σ0 σ' w w'⌝ ∗ Robust.bootFixOf γ.cl S σ' ∗
          walReadOk γ.cl (fun i => R.SD hG.goose_localGS γd γf (uint.nat i)) σ0 ∗
          walReadOk γ.cl (fun i => R.SD hG.goose_localGS γd γf (uint.nat i)) σ') }}

end specs

section text
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors}

/-- **The named placeholders** for the walk's hypotheses whose text their owners have not settled (2026-12-11), each
the statement it will be replaced by, at the member's generation `L` and configuration `cfg`:
* the data store's calls, kveq's draft (`CodeD-ops-draft.md`, over `CodeD L γd γf`): `dExist` (`fileutil.Exist`,
  `:323`), `dOpen` (`OpenBackend`, `:326`; `Panic` an exit), `dSyncDir` (`syncBackendDir`, `:333`, only `!beExist`),
  `dMetaBucket` (`CreateMetaBucket`, `:342`), `dRecover` (D13, `recoverSnapshot`'s `RecoverSnapshotBackend`, `:557`:
  the rename at the record's `SD`, from the `walsnap` `walR.ValidSnapshotEntries.spec` gives; returns `□ dbCert`; the
  only op that moves the floor `γf`), `dSize` (`:360`), `dValidate` (`:368`), `dCi` (`ReadConsistentIndex`,
  `ReadConsistentIndexRaftTerm`: read as `dbCert` says), `dMembers` (`buildConfStateFromV3store`, `cl.Recover`),
  `dClose` (`be.Close()`, the error paths: `RestD` back);
* `catchUp`: C12, walcu's `bwal.catchUpWithBackend(cfg, be)` (`bootstrap.go:782`): `walCatchUp.spec` (above, walcu's
  provisional text) at the member's `WOc`, `BR`, `CR` once their owners' names reach this branch;
* `codeRRestart`: raftcrash's `codeR_restart.law` (at `RestartNode`, `bootstrap.go:675`: `CodeR`'s raft state after
  the catch-up, the armed vacancy and the handed-off WAL to raft's durable invariant at `walOpen`'s keep names). -/
structure RestartText (GF : BundledGFunctors) where
  dExist : GooseLocalGS GF → go_etcd_io.etcd.server.v3.config.ServerConfig → Prop
  dOpen : GooseLocalGS GF → go_etcd_io.etcd.server.v3.config.ServerConfig → Prop
  dSyncDir : GooseLocalGS GF → go_etcd_io.etcd.server.v3.config.ServerConfig → Prop
  dMetaBucket : GooseLocalGS GF → go_etcd_io.etcd.server.v3.config.ServerConfig → Prop
  dRecover : GooseLocalGS GF → go_etcd_io.etcd.server.v3.config.ServerConfig → Prop
  dSize : GooseLocalGS GF → go_etcd_io.etcd.server.v3.config.ServerConfig → Prop
  dValidate : GooseLocalGS GF → go_etcd_io.etcd.server.v3.config.ServerConfig → Prop
  dCi : GooseLocalGS GF → go_etcd_io.etcd.server.v3.config.ServerConfig → Prop
  dMembers : GooseLocalGS GF → go_etcd_io.etcd.server.v3.config.ServerConfig → Prop
  dClose : GooseLocalGS GF → go_etcd_io.etcd.server.v3.config.ServerConfig → Prop
  catchUp : GooseLocalGS GF → go_etcd_io.etcd.server.v3.config.ServerConfig → Prop
  codeRRestart : GooseLocalGS GF → Prop

end text

section hyps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The restart walk's hypotheses** (I-W, I-R, I-B, I-S, I-CU; pieces 2-4 take them; their owners prove them): the
WAL's calls over the code's handle (raftcrash), the data store's (kveq), C12 (walcu) and `codeR_restart.law`
(raftcrash), at the generation `hG.goose_localGS` and the member's configuration `cfg`. -/
structure RestartHyps (R : ImgR GF) (W : RestartWI GF) (T : RestartText GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop where
  wExist : walR.Exist.spec R cfg
  wUnsaved : walR.Unsaved.spec R cfg
  wValidSnaps : walR.ValidSnapshotEntries.spec R W cfg
  wDirW : walR.dirW.spec R cfg
  wOpen : walR.open.spec R W cfg
  wClose : walR.close.spec W
  wHandover : walR.handover.law W
  dExist : T.dExist hG.goose_localGS cfg
  dOpen : T.dOpen hG.goose_localGS cfg
  dSyncDir : T.dSyncDir hG.goose_localGS cfg
  dMetaBucket : T.dMetaBucket hG.goose_localGS cfg
  dRecover : T.dRecover hG.goose_localGS cfg
  dSize : T.dSize hG.goose_localGS cfg
  dValidate : T.dValidate hG.goose_localGS cfg
  dCi : T.dCi hG.goose_localGS cfg
  dMembers : T.dMembers hG.goose_localGS cfg
  dClose : T.dClose hG.goose_localGS cfg
  catchUp : T.catchUp hG.goose_localGS cfg
  codeRRestart : T.codeRRestart hG.goose_localGS

end hyps

end Skel
end etcd_dist
end EtcdGrove
end Perennial
