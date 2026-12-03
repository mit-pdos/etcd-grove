/-
`internal/status.RawStatusProto(s)` (grpc's `internal/status/status.go:240-246`, with its body;
grpc-s0, 2026-12-03, #81 group S stage 0: the server transport's `writeEarlyAbort` and `WriteStatus`
read the status's details from it). Proved in
`Proof/google_golang_org/grpc/internal/status/RawStatusProto.lean`.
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

/-- `RawStatusProto(s)` of a read-only status of code `c` and message `m` (`status.statusAt`, so `s`
is not `nil`) returns the `*spb.Status` it holds (`s.s`), read-only with that code and message
(`status.pbStatusRO`: its `Code`, `Message`, `unknownFields` and `Details` never written). -/
abbrev istatus.RawStatusProto.spec : Prop :=
  ∀ (s : Loc) (c : w32) (m : GoString),
  {{ status.statusAt (GF := GF) s c m }}
    (App (Val (@! google_golang_org.grpc.internal.status.RawStatusProto)) (Val #s))
  {{ (p : Loc), RET #p; status.pbStatusRO p c m }}

end spec

end EtcdGrove
end Perennial
