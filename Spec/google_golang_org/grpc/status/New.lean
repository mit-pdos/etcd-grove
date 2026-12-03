/-
`status.New(c, msg)` (grpc's `status`, `status/status.go:48-50`: `internal/status.New(c, msg)`,
`&Status{s: &spb.Status{Code: int32(c), Message: msg}}`): a fresh read-only status of code `c` and
message `msg` (`status.statusAt`), which `Code()`, `Message()`, `Err()` read. Lean-first (#81
group S, 2026-12-03: the server's header path, `operateHeaders`' `status.New(codes.Internal, ...)`).
Proved in `Proof/google_golang_org/grpc/status/New.lean`.
-/
module

public import Proof.google_golang_org.grpc.status.StatusRO
public import GeneratedProof.google_golang_org.grpc.status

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

/-- `status.New(c, msg)` returns a status `s` of code `c` and message `msg`, read-only for good
(`status.statusAt s c msg`). Any code, `OK` included (grpc's `statusOK = status.New(codes.OK, "")`). -/
abbrev status.New.spec : Prop :=
  ∀ (c : w32) (msg : GoString),
  {{ (True : IProp GF) }}
    (App (App (Val (@! google_golang_org.grpc.status.New)) (Val #c)) (Val #msg))
  {{ (s : Loc), RET #s; EtcdGrove.status.statusAt s c msg }}

end spec

end EtcdGrove
end Perennial
