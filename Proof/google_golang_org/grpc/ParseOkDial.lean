/-
**grpc's dial targets satisfy `url.Parse.spec`'s premise** (mit-pdos/etcd-grove#81 D5): `parseOk`
(`Proof/net/url/ParseDefs.lean`) holds of the target of a passthrough dial, explicit
(`dialPassthrough`: `passthrough:///a`, `a` of `passthroughByteOk` bytes, so no `#` or `?`) or by the
default scheme (`dialDefaultPassthrough`: a target whose first byte is a digit), by
`Proof/net/url/ParseOk.lean`. So grpc's `parseTarget` calls `url.Parse` within its spec.
-/
module

public import Proof.google_golang_org.grpc.InvDial
public import Proof.net.url.ParseOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

private theorem passthroughByteOk_ne (b : w8) (hb : passthroughByteOk b) :
    b ≠ W8 35 ∧ b ≠ W8 63 := by
  unfold passthroughByteOk at hb
  constructor <;> (rintro rfl; revert hb; decide)

/-- The target of an explicit passthrough dial is `parseOk`. -/
theorem dialPassthrough_parseOk (ds : List GrpcDialOpt) (target : GoString) (addrs : List GoString)
    (h : dialPassthrough ds target addrs) : net.url.parseOk target := by
  obtain ⟨-, a, -, hb, rfl, -⟩ := h
  exact net.url.parseOk_passthrough a (fun hm => (passthroughByteOk_ne _ (hb _ hm)).1 rfl)
    (fun hm => (passthroughByteOk_ne _ (hb _ hm)).2 rfl)

/-- The target of a dial passthrough by the default scheme is `parseOk`. -/
theorem dialDefaultPassthrough_parseOk (ds : List GrpcDialOpt) (target : GoString)
    (addrs : List GoString) (h : dialDefaultPassthrough ds target addrs) : net.url.parseOk target := by
  obtain ⟨-, -, -, ⟨b, rest, rfl, h1, h2⟩, -⟩ := h
  exact net.url.parseOk_digit b rest ⟨h1, h2⟩

end defs

end EtcdGrove
end Perennial
