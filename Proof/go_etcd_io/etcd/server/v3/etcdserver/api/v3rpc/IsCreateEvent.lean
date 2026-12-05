/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.IsCreateEvent

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem v3rpc.IsCreateEvent.wp_proof : v3rpc.IsCreateEvent.spec (GF := GF) (hG := hG) := by
  intro e ev
  wp_start as #Hev
  icases mvcc.evRd_fields _ _ $$ Hev with ⟨%p, %Hn, #HT, #HK, #Hkv⟩
  icases mvcc.kvPtrFixed_fields _ _ $$ Hkv with ⟨-, %ks, %vs, -, -, #HC, #HM, -, -, -, -⟩
  wp_auto
  unfold mvcc.evType
  cases hd : ev.del
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_true]
    wp_auto
    iapply HΦ
    ipureintro
    simp
  · simp only [↓reduceIte, show decide (W32 1 = W32 0) = false from by decide]
    wp_auto
    iapply HΦ
    ipureintro
    simp

end proof

end EtcdGrove
end Perennial
