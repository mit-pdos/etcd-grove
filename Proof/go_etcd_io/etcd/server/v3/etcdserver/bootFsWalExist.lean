/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootFsWalExist.lean` (B1, 2026-12-04):
`wal.Exist` of the fresh WAL area answers `false`: `bootFs.walExist_law_holds` (`BootFsLaws.lean`) over `wal.Exist.spec` at the WAL area's instances (the WAL Link's `wal.wp_Exist` at the server's marshaller). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootFsWalExist
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFsLaws

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem bootFsWalExist.wp_proof
    (hE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Exist.spec (GF := GF) walCodec walSrvMr) :
    bootFsWalExist.spec (GF := GF) (hG := hG) :=
  bootFs.walExist_law_holds hE

end proof

end EtcdGrove
end Perennial
