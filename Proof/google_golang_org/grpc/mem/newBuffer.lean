/-
Proof of `Spec/google_golang_org/grpc/mem/newBuffer.lean` (grpc-mem, 2026-12-03), over Perennial's
linked `sync.Pool.Get` and `mem`'s package fact (`bufferObjectPool`'s elements are owned `*buffer`s).
-/
module

public import Spec.google_golang_org.grpc.mem.newBuffer
public import Perennial.Proof.sync.Link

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

theorem grpc.mem.newBuffer.wp_proof : grpc.mem.newBuffer.spec (GF := GF) (hG := hG) := by
  wp_start
  ihave #Hfact : (_root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.mem.memInit
      (hG := hG) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  unfold _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.mem.memInit
  icases Hfact with ⟨⟨%f, %Hf, #Hpool⟩, -⟩
  ihave #Hdeps := isPkgInit_unfold_deps pkg_id.google_golang_org.grpc.mem $$ Hpkg
  isimp only [isPkgInitDeps] at Hdeps
  icases Hdeps with ⟨-, -, -, -, #Hsync, -⟩
  wp_auto
  wp_apply sync.Pool.wp_Get (globalAddr _root_.Perennial.google_golang_org.grpc.mem.bufferObjectPool) f
      iprop(True) _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.mem.bufObj $$ [] as %x ⟨Hx, -⟩
  · iframe #
  icases Hx with (Hx | %Hnil)
  · unfold _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.mem.bufObj
    icases Hx with ⟨%l, %v, %Hx, Hl⟩
    subst Hx
    wp_auto
    iapply HΦ
    iexists v; iexact Hl
  · exact absurd Hnil.1 Hf

end proof

end EtcdGrove
end Perennial
