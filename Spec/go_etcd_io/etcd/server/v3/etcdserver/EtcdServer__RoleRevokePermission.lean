/-
`s.RoleRevokePermission(ctx, r)` (`v3_server.go`): `raftRequest` on `&pb.InternalRaftRequest{AuthRoleRevokePermission: r}`. Lean-first
(no Rocq counterpart); the auth plan's A3, the API layer (2026-10-24), vocabulary `AuthEntry.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthEntry

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.RoleRevokePermission(ctx, r)`** for the request `r` naming the role `role`, the key `key` and the range end `rangeEnd`: `raftRequest` on the request
`irrRoleRevokePermission role key rangeEnd` (`&pb.InternalRaftRequest{AuthRoleRevokePermission: r}`), taken as the contract `authRaftOk` for the
response type `*pb.AuthRoleRevokePermissionResponse` (`AuthEntry.lean`: the proposal path is proved for the KV requests
only, `reqPropOk`), over the caller's `P` answering `Q`; the outcome `authEntryOut`: the applied
response (typed) with `Q resp nil`, or `nil` and the error with `Q null err`. The admin check of
this request is the apply layer's (`apply.adminPass`, for the header's principal).
The request is the codec's frozen message (`EtcdPb.authRoleRevokePermissionReqRoC`, 2026-12-23, #91): its hidden cells are in
protobuf's invariant, which `proto.MarshalIRR` needs, since `Marshal` writes the size cache.
The request's encoded size is below `EtcdPb.reqSizeMax` (2026-12-23, #91): a real restriction, not a vacuous one. `Marshal`
allocates that size, and Go's `make` panics from `2 ^ 48` bytes on; this says nothing about a call with a larger request, which
Go accepts. It excludes no request that arrives through gRPC (`grpcMsgMax`). -/
abbrev EtcdServer.RoleRevokePermission.spec : Prop :=
  ∀ (s : Loc) (ctx : GoInterfaceOk) (r : Loc) (role key rangeEnd : GoString) (P : IProp GF)
    (Q : Loc → GoInterface → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      (∃ c, EtcdPb.authRoleRevokePermissionReqRoC r c ∗
        ⌜c.role = role ∧ c.key = key ∧ c.rangeEnd = rangeEnd ∧
          EtcdPb.authRoleRevokePermissionReqSize c < EtcdPb.reqSizeMax⌝) ∗ P ∗
      authRaftOk s ctx (irrRoleRevokePermission role key rangeEnd) etcdserverpb.AuthRoleRevokePermissionResponse.ty P Q }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"RoleRevokePermission"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); applyErrIs err ∗ authEntryOut Q resp err }}

end spec

end EtcdGrove
end Perennial
