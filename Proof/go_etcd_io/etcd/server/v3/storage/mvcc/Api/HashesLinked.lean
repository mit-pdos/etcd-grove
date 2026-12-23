/- `HashStorage()`'s two method contracts, linked (#99, 2026-12-19). -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashByRevLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashStorageHashesAnswer

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

theorem mvcc.api.store.HashStorage.wp_linked_answerH [ThreadBoundLe GF (2 ^ 30)] :
    mvcc.api.store.HashStorage.answerH (GF := GF) :=
  mvcc.api.store.HashStorage.wp_answerH mvcc.hashStorage.HashByRev.wp_linked_answer
    mvcc.hashStorage.wp_Hashes

theorem mvcc.api.watchableStore.HashStorage.wp_linked_answerH [ThreadBoundLe GF (2 ^ 30)] :
    mvcc.api.watchableStore.HashStorage.answerH (GF := GF) :=
  mvcc.api.watchableStore.HashStorage.wp_proofAnswerH mvcc.hashStorage.HashByRev.wp_linked_answer
    mvcc.hashStorage.wp_Hashes

end proof
end EtcdGrove
end Perennial
