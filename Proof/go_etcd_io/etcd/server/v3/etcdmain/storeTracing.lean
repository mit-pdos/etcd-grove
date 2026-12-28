/-
The first statement of `startEtcdOrProxyV2`, `grpc.EnableTracing = false` (`server/etcdmain/etcd.go:44`): the proof of `etcdmain.storeTracing.law`
(`StartState.lean`), from grpc's package fact (`fixCell`). (#102, 2026-12-25) Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdmain.StartState

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

theorem etcdmain.storeTracing_law_holds : etcdmain.storeTracing.law (GF := GF) (hG := hG) := by
  intro g σ0
  iintro %Φ ⟨#Hpkg, Hown⟩ HΦ
  ihave #Hc := tracing_cell $$ Hpkg
  iapply wp_fixCell_store grpcFixers _ false g σ0 $$ [Hown] HΦ
  iframe Hc Hown

end EtcdGrove
end Perennial
