/- Lean-first (no Rocq counterpart).
Linking module (`Results.lean` under `crash/m1/RestartCaller/`): links `backend.newBackend.wp_proofInGH`
and `backend.New.wp_proofInGH` against `backend.Link` without editing `storage/` or `etc/api/backend.txt`.

Linking tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshBackendSelLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.newBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.New

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Fs backend

section linked_gh
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt reflectExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem backend.wp_newBackendInGH [HasExt reflectExt] :
    backend.newBackend.specInGH (GF := GF) (hG := hG) :=
  backend.newBackend.wp_proofInGH backend.wp_newBoltLoggerZap backend.BackendConfig.wp_mmapSize
    backend.zap.wp_NewNop backend.zap.wp_String backend.zap.wp_Error backend.zap.Logger.wp_Panic
    backend.wp_newBatchTxBuffered backend.backend.wp_runG bbolt.wp_Open

theorem backend.wp_NewInGH [HasExt reflectExt] :
    backend.New.specInGH (GF := GF) (hG := hG) :=
  backend.New.wp_proofInGH backend.wp_newBackendInGH

end linked_gh

end EtcdGrove
end Perennial
