/-
`errCodeString(c)` (the grpc model's `model_wire.go`, http2.ErrCode.String): the name of the HTTP/2 error
code `c`, `http2ErrCodeNames[c]` (grpc's package fact `grpcInit`: `grpcHttp2ErrCodeNames`) when it has one,
else `fmt.Sprintf("unknown error code 0x%x", c)`. Lean-first (#81 group C, row 14's callee).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Perennial.Spec.fmt.Sprintf

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev grpc.errCodeString.spec : Prop :=
  ∀ (c : w32),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc }}
    (App (Val (@! google_golang_org.grpc.errCodeString)) (Val #c))
  {{ (s : GoString), RET #s;
      ⌜(uint.nat c < 14 ∧ _root_.Perennial.go_etcd_io.etcd.cache.v3.grpcHttp2ErrCodeNames[uint.nat c]? = some s) ∨
       (14 ≤ uint.nat c ∧ _root_.Perennial.fmt.Out
          [.lit go!"unknown error code 0x", .dir none _root_.Perennial.fmt.verb_x] [.int (uint.Z c)] s)⌝ }}

end spec

end EtcdGrove
end Perennial
