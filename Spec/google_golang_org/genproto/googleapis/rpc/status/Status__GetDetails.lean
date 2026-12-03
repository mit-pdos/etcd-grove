/-
`x.GetDetails()` on genproto's `*status.Status` (`google.rpc.Status`, protoc-gen-go's getter,
`status.pb.go:110-115`: `x.Details`, or `nil` for a `nil` `x`; with its body; grpc-s0, 2026-12-03,
#81 group S stage 0: the server transport's `writeEarlyAbort` and `WriteStatus` read a status's
details). Proved in `Proof/google_golang_org/genproto/googleapis/rpc/status/Status__GetDetails.lean`.
-/
module

public import Proof.google_golang_org.grpc.status.StatusRO

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `p.GetDetails()` of a read-only `*spb.Status` (`status.pbStatusRO`, what `RawStatusProto` returns)
returns the slice its field `Details` holds, read-only, each element `nil` or a read-only `*anypb.Any`
(`status.pbAnyRO`). -/
abbrev spb.Status.GetDetails.spec : Prop :=
  ∀ (p : Loc) (c : w32) (m : GoString),
  {{ status.pbStatusRO (GF := GF) p c m }}
    (App (Val (p @!! go.GoType.PointerType google_golang_org.genproto.googleapis.rpc.status.Status.ty @!!
      go!"GetDetails")) (Val #()))
  {{ (d : GoSlice), RET #d; ∃ ds : List Loc,
      p.[google_golang_org.genproto.googleapis.rpc.status.Status, go!"Details"] ↦□ d ∗ d ↦*□ ds ∗
      [∗list] a ∈ ds, status.pbAnyRO a }}

end spec

end EtcdGrove
end Perennial
