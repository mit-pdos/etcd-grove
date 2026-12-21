/-
`(*clientv3.retryKVClient).RangeStream(ctx, in, opts...)` (`client/v3/retry.go`; #101 item 7, the streamed
range). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvKVConn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `rkv.RangeStream(ctx, in, opts...)` on a `*retryKVClient` whose stub is the `*kVClient` `kc` (I-N):
stated as its body, `rkv.kc.RangeStream(ctx, in, opts...)` (no retry option: a stream is not retried),
so that its caller passes the stub's contract (`kVClient.RangeStream`'s) through: any triple of the
stub's call from `P` to `Q` is one of the wrapper's. -/
abbrev retryKVClient.RangeStream.spec : Prop :=
  ∀ (rkv kc : Loc) (ctx : GoInterface) (inp : Loc) (opts : GoSlice) (P : IProp GF)
    (Q : GoInterface → GoInterface → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      structFieldRef go_etcd_io.etcd.client.v3.retryKVClient go!"kc" rkv ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.kVClient.ty) #kc : GoInterface) ∗ P ∗
      ({{ P }}
        (App (App (App (Val (kc @!! go.GoType.PointerType etcdserverpb.kVClient.ty @!! go!"RangeStream"))
          (Val #ctx)) (Val #inp)) (Val #opts))
      {{ (st err : GoInterface), RET (PairV #st #err); Q st err }}) }}
    (App (App (App (Val (rkv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.retryKVClient.ty @!!
        go!"RangeStream")) (Val #ctx)) (Val #inp)) (Val #opts))
  {{ (st err : GoInterface), RET (PairV #st #err); Q st err }}

end spec

end EtcdGrove
end Perennial
