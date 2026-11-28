/-
`proto.Size` of a gRPC reply (etcd#21401, pr-nocrash follow-up 3): the trust boundary
(`google.golang.org/protobuf` is names-only), for etcd's log interceptor, which sizes the response a
handler returned before grpc sends it (`logUnaryResponseStats`). Lean-first.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcBase
public import GeneratedProof.google_golang_org.protobuf.proto

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI google_golang_org.protobuf

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`proto.Size(m)` of a reply grpc is about to send**: a `*T` of a Go type whose reply model the
server registers (`grpcRepModelOf`: the models grpc's server sends replies at) that is `nil`
(protobuf-go's `Size` of a typed nil message is `0`) or holds the model's message (`T.send l m`):
some `int`, the reply's resource back. `Size` reads the message's fields and stores sizes in their
size caches atomically; the reply's fields are read by nobody else and written by nobody after the
handler returned it, which is what grpc's own marshaling of the reply (`proto.Marshal`: `Size`, then
the encoding) relies on under the same model (`T.send`), so this claims no more of the reply than the
server's send does. -/
abbrev proto.SizeReply.spec : Prop :=
  ∀ (T : ProtoMsgT GF) (l : Loc),
  grpcRepModelOf GF T.ty = some T →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗
      (⌜l = null⌝ ∨ ∃ m : T.M, T.send l m) }}
    (App (Val (@! proto.Size))
      (Val #(interface.mkOk (go.GoType.PointerType T.ty) #l)))
  {{ (n : w64), RET #n; ⌜l = null⌝ ∨ ∃ m : T.M, T.send l m }}

end spec

end EtcdGrove
end Perennial
