/-
`apply.applierV3backend.LeaseCheckpoint` (backend.go). Lean-first (no Rocq counterpart); the vocabulary is
`Proof/go_etcd_io/etcd/server/v3/etcdserver/apply/Chain.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Chain

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **`a.LeaseCheckpoint(lc)`** with at most one checkpoint: the lessor's `Checkpoint` of it (a critical section of the batch lock, or none); a fresh response with `newHeader()`. A request with several checkpoints writes in several critical sections (`nonissues/etcd-apply-lease-checkpoint-sections.md`): out of this triple. (#90 r35, H4) Each at remaining TTL `0` (`lessor.Checkpoint`'s premise; no deployment proposes a checkpoint: `rqOk` refuses the kind, ledger 2026-12-09 r34). -/
abbrev apply.applierV3backend.LeaseCheckpoint.spec : Prop :=
  ∀ (E : AEnv GF) (Ch : apply.KChan GF) (p r : Loc) (log : mvcc.Log) (Pre Q Post : IProp GF)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ apply.backendIs E Ch p ∗
      ((∃ cms : List CheckpointModel, apply.leaseCheckpointIs r cms ∗
        ⌜cms.length ≤ 1 ∧ ∀ cm ∈ cms, cm.remainingTTL = W64 0⌝) ∗ E.RW) ∗
      apply.applyTok E ∗ apply.mPreW E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post apply.bkRd }}
    (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"LeaseCheckpoint")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); apply.applyTok E ∗ apply.mPostW E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post ∗ applyErrIs err }}

end spec

end EtcdGrove
end Perennial
