/-
`s.Alarm(ctx, r)` (`v3_server.go:838-844` at the pin): `raftRequest` on `&pb.InternalRaftRequest{Alarm: r}`,
then `resp.(*pb.AlarmResponse)`. Lean-first (no Rocq counterpart); #89 step 5 (2026-12-10), vocabulary
`AlarmEntry.lean` and `AuthEntry.lean`. SpecPlan's: `SpecPlan/Spec/.../etcdserver/EtcdServer__Alarm.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AlarmEntry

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

/-- **`s.Alarm(ctx, r)`** for a request `r` holding `am` (any action, `NONE` alarm included):
`raftRequest` on the request `irrAlarm am` (`&pb.InternalRaftRequest{Alarm: r}`), taken as the contract
`authRaftOk` for the response type `*pb.AlarmResponse` (`reqPropOk` covers
the alarm requests of `alarmKindOk` only, #89 piece E), over the caller's `P` answering `Q`; the outcome `authEntryOut`: the applied response (typed)
with `Q resp nil`, or `nil` and the error with `Q null err`, an error the apply package's facts
describe (`applyErrIs`). What the request does at apply (activate, deactivate, get; `NONE`) is the
contract's, the apply layer's (`uberApplier.Alarm`, `applierV3backend.Alarm`): this function adds nothing
but the wrapping and the type assertion, which does not panic because the contract's success is a
`*pb.AlarmResponse`.
The request is the codec's frozen message (`EtcdPb.alarmReqRoC`, 2026-12-23, #91): its hidden cells are in
protobuf's invariant, which `proto.MarshalIRR` needs, since `Marshal` writes the size cache.
The request's encoded size is below `EtcdPb.reqSizeMax` (2026-12-23, #91): a real restriction, not a vacuous one. `Marshal`
allocates that size, and Go's `make` panics from `2 ^ 48` bytes on; this says nothing about a call with a larger request, which
Go accepts. It excludes no request that arrives through gRPC (`grpcMsgMax`). -/
abbrev EtcdServer.Alarm.spec : Prop :=
  ∀ (s : Loc) (ctx : GoInterfaceOk) (r : Loc) (am : apply.AlarmModel) (P : IProp GF)
    (Q : Loc → GoInterface → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      (∃ c, EtcdPb.alarmReqRoC r c ∗
        ⌜c.action = am.action ∧ c.alarm = am.alarm ∧ c.memberID = am.memberID ∧
          EtcdPb.alarmReqSize c < EtcdPb.reqSizeMax⌝) ∗ P ∗
      authRaftOk s ctx (irrAlarm am) etcdserverpb.AlarmResponse.ty P Q }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Alarm"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); applyErrIs err ∗ authEntryOut Q resp err }}

end spec

end EtcdGrove
end Perennial
