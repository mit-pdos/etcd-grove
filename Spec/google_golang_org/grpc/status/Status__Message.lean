/-
`(*status.Status).Message()` (grpc's `internal/status`, translated with its body) of a read-only status
(`status.statusAt`): its message. The server stream's `WriteStatus` sends it as `grpc-message` (#81 stage
A12). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base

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

/-- `s.Message()` of a read-only status of message `m` returns `m`. Go (`internal/status/status.go`):
`if s == nil || s.s == nil { return "" }; return s.s.Message`, for a non-nil `s` with a non-nil `s.s`
(`status.statusAt`). -/
abbrev status.Status.Message.spec : Prop :=
  ∀ (s : Loc) (c : w32) (m : GoString),
  {{ EtcdGrove.status.statusAt (GF := GF) s c m }}
    (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.status.Status.ty @!! go!"Message"))
      (Val #()))
  {{ RET #m; True }}

end spec

end EtcdGrove
end Perennial
