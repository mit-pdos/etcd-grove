/-
Proof of `Spec/google_golang_org/grpc/mem/DefaultBufferPool.lean` (#81 K-a1, 2026-12-04): the cell read
through `mem`'s package fact.
-/
module

public import Spec.google_golang_org.grpc.mem.DefaultBufferPool

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.mem.Assumptions]

theorem grpc.mem.DefaultBufferPool.wp_proof :
    grpc.mem.DefaultBufferPool.spec (GF := GF) (hG := hG) := by
  wp_start
  ihave #Hfact : (_root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.mem.memInit
      (hG := hG) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  unfold _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.mem.memInit
  icases Hfact with ⟨-, %p, #Hcell, #Hpool⟩
  wp_auto
  iapply HΦ
  iapply (grpc.mem.isBufferPool_iff_defaultPoolOk _).2
  iexact Hpool

end proof

end EtcdGrove
end Perennial
