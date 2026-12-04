/-
`status.Newf(c, format, a...)` (grpc's `status`, `status/status.go:53-55`), as `status.Newf.spec` with the
status's `Details` empty too (`srvStatusNoDetails`): what the server transport's `writeEarlyAbort` needs
of the statuses `operateHeaders` builds (#81 stage A7). A variant of
`Spec/google_golang_org/grpc/status/Newf.lean`, for the server transport; proved in
`Proof/google_golang_org/grpc/status/NewfNoDetails.lean`.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcSrvConn
public import Proof.google_golang_org.grpc.status.Init
public import Perennial.Spec.fmt.Sprintf

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `status.Newf.spec`, with no details (`srvStatusNoDetails`) in the post. -/
abbrev status.NewfNoDetails.spec : Prop :=
  ∀ (c : w32) (format : GoString) (ps : List _root_.Perennial.fmt.Piece) (args_sl : GoSlice)
    (xs : List GoInterface) (args : List _root_.Perennial.fmt.Arg) (dq : DFrac),
    format = _root_.Perennial.fmt.encode ps → _root_.Perennial.fmt.Fits ps args →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.status ∗ args_sl ↦*{dq} xs ∗
      [∗list] x;a ∈ xs;args, _root_.Perennial.fmt.isArg x a }}
    (App (App (App (Val (@! google_golang_org.grpc.status.Newf)) (Val #c)) (Val #format))
      (Val #args_sl))
  {{ (s : Loc), RET #s; ∃ m : GoString, args_sl ↦*{dq} xs ∗
      ([∗list] x;a ∈ xs;args, _root_.Perennial.fmt.isArg x a) ∗ ⌜_root_.Perennial.fmt.Out ps args m⌝ ∗
      EtcdGrove.status.statusAt s c m ∗ srvStatusNoDetails s }}

end spec

end EtcdGrove
end Perennial
