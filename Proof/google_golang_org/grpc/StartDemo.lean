/-
Lean-first (no Rocq counterpart). A `main` that stores `false` to grpc's `EnableTracing` before its first goroutine, as
etcd's does (`server/etcdmain/etcd.go:44`): the store from grpc's package fact alone (`grpcInit`, whose first clause is
`startFlag`), by the holder of the package state (`ownInitLb`). No translated code reads the variable.
-/
module

public import Proof.runtime.StartCell
public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section demo
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `grpc.EnableTracing = false` -/
theorem grpcEnableTracing_store (g : GoString → IProp GF) (σ0 : GMap GoString Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ ownInitLb g σ0 }}
      (App (Val (GoInstruction (GoStore go.bool)))
        (Val (PairV #(globalAddr google_golang_org.grpc.EnableTracing) #false)))
    {{ RET #(); ownInitLb g σ0 }} := by
  wp_start_folded as Hown
  ihave Hgi : (_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hgi with ⟨#Hfl, -⟩
  wp_apply (wp_startFlag_store _ false g σ0) $$ [$Hfl $Hown] as Hown
  iapply HΦ
  iexact Hown

end demo

end EtcdGrove
end Perennial
