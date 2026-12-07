/-
**`PbCodecOk` at `walpb.Snapshot`, closed** (#37 S5, 2026-12-03): `pbSnapC_codecOk`
(`PbSnapshotCodecOk.lean`) applied to the linked proofs of `walpb.Snapshot`'s generated methods (the WAL's
`Link.lean`, which links them): the contract the generic `proto` specs take holds at `walpb.Snapshot`
(`#print axioms pbSnapC_codecOk_linked`: Lean's only; until #37 S5 the axiom `pbRegistryOk` claimed it). A
linking module (it imports `Link`): the WAL's proofs take the methods' specs and apply `pbSnapC_codecOk`;
nothing imports this module.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshotCodecOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs WalEnc WalFs

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [W : WalGS GF]
variable [sem : go.Semantics]
variable {Sio : IoSet}
variable [_root_.Perennial.encoding.binary.Assumptions]
variable [_root_.Perennial.bufio.Assumptions]
variable [syscall.Assumptions]
variable [_root_.Perennial.errors.Assumptions]
variable [os.Assumptions]
variable [_root_.Perennial.internal.filepathlite.Assumptions]
variable [_root_.Perennial.internal.stringslite.Assumptions]
variable [_root_.Perennial.path.filepath.Assumptions]
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [_root_.Perennial.fmt.Assumptions]
variable [go_uber_org.zap.Assumptions]
variable [go_uber_org.zap.internal.pool.Assumptions]
variable [go_uber_org.zap.zapcore.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]
variable [go_etcd_io.etcd.pkg.v3.crc.Assumptions]
variable [hash.crc32.Assumptions]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [go_etcd_io.etcd.pkg.v3.pbutil.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]
variable [_root_.Perennial.strings.Assumptions]
variable [_root_.Perennial.time.Assumptions]
variable [FsStepSat (NoIoErr Sio)]
variable [models_lab.pbcodec.Assumptions]
variable [_root_.Perennial.io.Assumptions]
variable [FsStepSat (NoMapLockErr Sio)]
variable [time.Assumptions]
variable [go_etcd_io.raft.v3.Assumptions]
variable [go_etcd_io.raft.v3.raftpb.Assumptions]

/-- **`walpb.Snapshot`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbSnapC_codecOk_linked [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : PbCodecOk (pbSnapC (GF := GF)) :=
  pbSnapC_codecOk
    walfs.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.wp_PbModelSize
    walfs.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.wp_PbModelAppend
    walfs.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.wp_PbModelIsInit
    walfs.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.wp_PbModelIsNil
    walfs.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.wp_PbModelUnmarshal
    walfs.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.wp_PbModelClone

end linked

-- the axioms of the check: Lean's only
#print axioms pbSnapC_codecOk_linked

end EtcdGrove
end Perennial
