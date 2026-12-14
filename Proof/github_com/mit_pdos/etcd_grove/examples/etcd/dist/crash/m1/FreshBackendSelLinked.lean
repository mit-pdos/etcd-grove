/- Lean-first (no Rocq counterpart).
I-B, I-F, I-L. **Linked selected-owner fresh `bootstrapBackend(cfg, false)`** (`wp_bootstrapBackendFirstSel`):
links `bootstrapBackend.wp_proofFirstExistSel` against `Link.lean`, `storage.wp_OpenBackendIn`,
`consistentIndex.SetBackend.wp_proofNC`, and `bootstrapBackend.metaSnap_rdTrue` at
`E_swap = ((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN` and `rd = true`, and plugs it into `dataU.bootstrapBackend_holdsB_Sel`.
Linking tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootstrapBackendFirstSel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornBackendSel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartBackendPrLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetBackendNC

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3

section linkedFirstSel
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [HasExt reflectExt] [HasExt idIssueExt]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- Linked `bootstrapBackend.specFirstExistSel` at `E_swap = ((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN` and `rd = true`,
using `storage.wp_OpenBackendIn`, `consistentIndex.SetBackend.wp_proofNC`, and `bootstrapBackend.metaSnap_rdTrue`. -/
theorem wp_bootstrapBackendFirstSel :
    bootstrapBackend.specFirstExistSel (GF := GF) (hG := hG)
      (((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN) true := by
  intro _ _
  have hE : (↑applyN : CoPset) ⊆ ((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN :=
    etcd_dist.Skel.setBackend_masks.2.2
  have hMS : bootstrapBackend.metaSnap.lawAt (GF := GF) true :=
    bootstrapBackend.metaSnap_rdTrue backend.backend.wp_ReadTx backend.readTx.wp_RLock
      backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange
      (backend.readTx.UnsafeRange.wp_proofBL backend.baseReadTx.wp_UnsafeRange) schema.bucket.wp_ID
      schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
  exact bootstrapBackend.wp_proofFirstExistSel (((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN) hE true
    config.ServerConfig.wp_BackendPath wp_NewConsistentIndex storage.wp_NewBackendHooks
    storage.wp_OpenBackendIn consistentIndex.SetBackend.wp_proofNC backend.backend.wp_BatchTx
    schema.wp_CreateMetaBucket consistentIndex.wp_ConsistentIndex zap.Logger.wp_Info zap.wp_Uint64
    storage.BackendHooks.wp_OnPreCommitUnsafe consistentIndex.wp_UnsafeSave
    backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange schema.bucket.wp_ID
    schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket mvcc.api.mvccApi_mvccW_alloc_law_holds
    hMS backend.backend.wp_Size backend.backend.wp_SizeInUse go_humanize.wp_Bytes zap.wp_Int64
    zap.wp_String schema.wp_Validate zap.Logger.wp_Error zap.wp_Error backend.backend.wp_Close
    wp_syncBackendDir

end linkedFirstSel

end EtcdGrove
end Perennial
