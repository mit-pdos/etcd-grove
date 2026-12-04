/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootFsTouchData.lean` (B1, 2026-12-04):
`TouchDirAll(lg, cfg.DataDir)` on the start: `bootFs.touchData_law_holds` (`BootFsLaws.lean`) over `TouchDirAll.specExisting` at every file-extension instance (the WAL Link's `fileutil.wp_TouchDirAllExisting`). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootFsTouchData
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

theorem bootFsTouchData.wp_proof
    (hT : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.specExisting (GF := GF) (hG := hG)) :
    bootFsTouchData.spec (GF := GF) (hG := hG) :=
  bootFs.touchData_law_holds hT

end proof

end EtcdGrove
end Perennial
