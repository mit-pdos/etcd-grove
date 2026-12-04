/-
Proof of `Spec/google_golang_org/grpc/encoding/proto/codecV2__Unmarshal.lean` (#81 K-a1, 2026-12-04): the
slice materialized into one buffer of the default pool (`MaterializeToBuffer`, spending one credit), its
bytes read (`ReadOnlyData`) and decoded (`proto.UnmarshalPbReuse`), and the buffer freed by the deferred
`Free`.
-/
module

public import Spec.google_golang_org.grpc.encoding.proto.codecV2__Unmarshal
public import Spec.google_golang_org.grpc.encoding.proto.messageV2Of
public import Spec.google_golang_org.protobuf.proto.UnmarshalPbReuse
public import Spec.google_golang_org.grpc.mem.DefaultBufferPool
public import Spec.google_golang_org.grpc.mem.BufferSlice__MaterializeToBuffer
public import Spec.google_golang_org.grpc.mem.Buffer__ReadOnlyData
public import Spec.google_golang_org.grpc.mem.Buffer__Free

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
variable [package_sem : google_golang_org.grpc.encoding.proto.Assumptions]

theorem grpc.encoding.proto.codecV2__Unmarshal.wp_proof
    (wp_messageV2Of : grpc.encoding.proto.messageV2Of.spec (GF := GF) (hG := hG))
    (wp_DefaultBufferPool : grpc.mem.DefaultBufferPool.spec (GF := GF) (hG := hG))
    (wp_MaterializeToBuffer : grpc.mem.BufferSlice__MaterializeToBuffer.spec (GF := GF) (hG := hG))
    (wp_ReadOnlyData : grpc.mem.Buffer__ReadOnlyData.spec (GF := GF) (hG := hG))
    (wp_UnmarshalPbReuse : proto.UnmarshalPbReuse.spec (GF := GF) (hG := hG))
    (wp_Free : grpc.mem.Buffer__Free.spec (GF := GF) (hG := hG)) :
    grpc.encoding.proto.codecV2__Unmarshal.spec (GF := GF) (hG := hG) := by
  intro I hok O hO cv s k cs l hcs
  wp_start as ⟨Hs, Hany⟩
  ihave #Hdeps := isPkgInit_unfold_deps pkg_id.google_golang_org.grpc.encoding.proto $$ Hpkg
  isimp only [isPkgInitDeps] at Hdeps
  icases Hdeps with ⟨-, -, #Hmem, #Hproto, -, -⟩
  wp_auto
  wp_bind (App (Val wrapDefer) _)
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_apply wp_messageV2Of I hok l $$ Hpkg
  try wp_auto
  wp_apply wp_DefaultBufferPool $$ Hmem as %p #Hp
  try wp_auto
  rw [method_unfold (t := go.GoType.PointerType google_golang_org.grpc.mem.BufferSlice.ty)]
  wp_auto
  wp_apply wp_MaterializeToBuffer s k 0 cs p (by decide) hcs $$ [Hs] as %r ⟨Hs, Hr⟩
  · iframe; iframe #
  try wp_auto
  wp_apply wp_ReadOnlyData r 0 cs.flatten $$ Hr as %sl ⟨%dq, Hsl, Hback⟩
  wp_apply wp_UnmarshalPbReuse I hok O hO sl cs.flatten dq l $$ [$Hproto Hsl Hany]
    as %e ⟨Hsl, %Hok, Hdec, Hfail⟩
  · iframe
  try wp_auto
  ihave Hr := Hback $$ Hsl
  wp_apply wp_Free r 0 cs.flatten $$ Hr
  iapply HΦ
  iframe Hs Hdec Hfail
  ipureintro; exact Hok

end proof

end EtcdGrove
end Perennial
