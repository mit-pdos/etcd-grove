/-
`status.Newf(c, format, a...)` (grpc's `status`, `status/status.go:53-55`: `New(c, fmt.Sprintf(format,
a...))`): a fresh read-only status of code `c` whose message is what `Sprintf` returns. Lean-first (#81
group S, 2026-12-03: the server's header path, `operateHeaders`' `status.Newf(codes.Internal,
"malformed grpc-timeout: %v", err)`). Proved in `Proof/google_golang_org/grpc/status/Newf.lean`.
-/
module

public import Proof.google_golang_org.grpc.status.StatusRO
public import Proof.google_golang_org.grpc.status.Init
public import Perennial.Spec.fmt.Sprintf

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `status.Newf(c, format, args...)`, a format of the pieces `ps` and arguments that are the `args`
(`fmt.isArg`), in `fmt.Sprintf`'s verified subset (`fmt.Fits`): a status `s` of code `c` (any code)
and message the string `m` `Sprintf` returns (`fmt.Out ps args m`), read-only for good
(`status.statusAt s c m`); the arguments' slice and what `isArg` holds come back (as in
`status.Errorf.spec_args`). -/
abbrev status.Newf.spec : Prop :=
  ∀ (c : w32) (format : GoString) (ps : List _root_.Perennial.fmt.Piece) (args_sl : GoSlice)
    (xs : List GoInterface) (args : List _root_.Perennial.fmt.Arg) (dq : DFrac),
    format = _root_.Perennial.fmt.encode ps → _root_.Perennial.fmt.Fits ps args →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.status ∗ args_sl ↦*{dq} xs ∗
      [∗list] x;a ∈ xs;args, _root_.Perennial.fmt.isArg x a }}
    (App (App (App (Val (@! google_golang_org.grpc.status.Newf)) (Val #c)) (Val #format))
      (Val #args_sl))
  {{ (s : Loc), RET #s; ∃ m : GoString, args_sl ↦*{dq} xs ∗
      ([∗list] x;a ∈ xs;args, _root_.Perennial.fmt.isArg x a) ∗ ⌜_root_.Perennial.fmt.Out ps args m⌝ ∗
      EtcdGrove.status.statusAt s c m }}

end spec

end EtcdGrove
end Perennial
