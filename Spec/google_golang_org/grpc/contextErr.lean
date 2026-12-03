/-
`contextErr(err)` (the grpc model's `model_transport.go`, http2's `ContextErr`): the status error of
a context's error. Its argument is what a context's `Err()` returns (`isContext`'s `"#HErr"`): `nil`,
or `context.Canceled`'s or `context.DeadlineExceeded`'s value (`context.isCtxErr`). The result is a
`*status.Error` (`srvEndErr`, what a server stream may end with) of a code other than `OK`, one grpc's
`status` accepts (`statusErrOk`), with its description and code: `Canceled` and `DeadlineExceeded`
for the two context errors, `Internal` ("Unexpected error from context packet: <nil>") for `nil`.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcSrvConn
public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net go_etcd_io.etcd.cache.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [σs : NetSlotGS]

/-- See the file header. -/
abbrev grpc.contextErr.spec : Prop :=
  ∀ (err : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      (⌜err = interface.nil⌝ ∨ _root_.Perennial.context.isCtxErr err) }}
    (App (Val (@! google_golang_org.grpc.contextErr)) (Val #err))
  {{ (e : GoError), RET #e; ⌜srvEndErr e ∧ hasGRPCStatus e⌝ ∗ statusErrOk e ∗
      ∃ (m : GoString) (c : w32), ⌜(#c : val) ≠ google_golang_org.grpc.codes.OK⌝ ∗ descIs e m ∗
        statusCodeIs e c }}

end spec

end EtcdGrove
end Perennial
