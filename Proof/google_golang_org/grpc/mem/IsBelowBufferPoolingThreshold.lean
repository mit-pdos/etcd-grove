/-
Proof of `Spec/google_golang_org/grpc/mem/IsBelowBufferPoolingThreshold.lean` (grpc-mem, 2026-12-03):
the threshold read through `internal/mem`'s package fact.
-/
module

public import Spec.google_golang_org.grpc.mem.IsBelowBufferPoolingThreshold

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

theorem grpc.mem.IsBelowBufferPoolingThreshold.wp_proof :
    grpc.mem.IsBelowBufferPoolingThreshold.spec (GF := GF) (hG := hG) := by
  intro n
  wp_start
  ihave #Hdeps := isPkgInit_unfold_deps pkg_id.google_golang_org.grpc.mem $$ Hpkg
  isimp only [isPkgInitDeps] at Hdeps
  icases Hdeps with ⟨-, -, #Himem, -⟩
  ihave #Hfact : (_root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.internal.mem.internalMemInit
      (hG := hG) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Himem
  unfold _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.internal.mem.internalMemInit
  icases Hfact with ⟨-, #HT⟩
  wp_auto
  rw [show sint.Z (W64 1024) = 1024 from rfl]
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
