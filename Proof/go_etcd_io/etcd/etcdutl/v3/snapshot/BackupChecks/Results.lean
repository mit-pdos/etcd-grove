/- Callee contracts for snapshot backup and restore. -/
module
public import Proof.crypto.sha256.Streaming
public import Proof.reflect.DeepEqualBytes32
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.SnapshotCompareLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.BackupChecks
open Iris Iris.BI backend.SnapshotPipe Sha256Stream

variable [GooseExts] [GoGlobalContext] [GooseSemantics] [GooseInterp]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

theorem compare [_root_.Perennial.reflect.Assumptions] :
    restore.compare32 (GF := GF) _root_.Perennial.reflect.DeepEqual.impl :=
  EtcdGrove.reflect.DeepEqual.implOk_bytes32 (GF := GF) (hG := hG)

theorem accumulator
    [FuncUnfold _root_.Perennial.crypto.sha256.New [] newImpl]
    [MethodUnfold receiver go!"Write" writeImpl]
    [MethodUnfold receiver go!"Sum" sumImpl]
    (hconn : go.typeSetContains receiver _root_.Perennial.syscall.Conn.ty = false)
    (hread : go.typeSetContains receiver _root_.Perennial.io.ReaderFrom.ty = false) :
    ∃ state : GoInterfaceOk → List w8 → IProp GF, hashFactory state Sha256Stream.digest :=
  Sha256Stream.factory hconn hread

end Perennial.EtcdGrove.BackupChecks
