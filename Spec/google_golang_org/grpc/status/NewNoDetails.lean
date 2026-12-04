/-
`status.New(c, msg)` (grpc's `status`, `status/status.go:48-50`), as `status.New.spec` with the status's
`Details` empty too (`srvStatusNoDetails`): what the server transport's `writeEarlyAbort` needs of the
statuses `operateHeaders` builds (#81 stage A7: `&spb.Status{Code: int32(c), Message: msg}` has no
details). A variant of `Spec/google_golang_org/grpc/status/New.lean`, for the server transport; proved in
`Proof/google_golang_org/grpc/status/NewNoDetails.lean`.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcSrvConn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `status.New(c, msg)` returns a status `s` of code `c` and message `msg`, read-only for good
(`status.statusAt`), with no details (`srvStatusNoDetails`). -/
abbrev status.NewNoDetails.spec : Prop :=
  ∀ (c : w32) (msg : GoString),
  {{ (True : IProp GF) }}
    (App (App (Val (@! google_golang_org.grpc.status.New)) (Val #c)) (Val #msg))
  {{ (s : Loc), RET #s; EtcdGrove.status.statusAt s c msg ∗ srvStatusNoDetails s }}

end spec

end EtcdGrove
end Perennial
