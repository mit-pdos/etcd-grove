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

/-- **`s.Alarm(ctx, r)`** for a request `r` holding `am` (`apply.alarmRequestIs`: not `null`, its
`Action`, `Alarm` and `MemberID` read-only; any action, `NONE` alarm included), its hidden
`unknownFields` read-only (`apply.ufRoIs`, as the auth entry points': `proto.Marshal` copies them):
`raftRequest` on the request `irrAlarm am` (`&pb.InternalRaftRequest{Alarm: r}`), taken as the contract
`authRaftOk` for the response type `*pb.AlarmResponse` (`reqPropOk` covers no alarm request yet, #89's
step 3), over the caller's `P` answering `Q`; the outcome `authEntryOut`: the applied response (typed)
with `Q resp nil`, or `nil` and the error with `Q null err`, an error the apply package's facts
describe (`applyErrIs`). What the request does at apply (activate, deactivate, get; `NONE`) is the
contract's, the apply layer's (`uberApplier.Alarm`, `applierV3backend.Alarm`): this function adds nothing
but the wrapping and the type assertion, which does not panic because the contract's success is a
`*pb.AlarmResponse`. -/
abbrev EtcdServer.Alarm.spec : Prop :=
  ∀ (s : Loc) (ctx : GoInterfaceOk) (r : Loc) (am : apply.AlarmModel) (P : IProp GF)
    (Q : Loc → GoInterface → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ apply.alarmRequestIs r am ∗
      apply.ufRoIs etcdserverpb.AlarmRequest r ∗ P ∗
      authRaftOk s ctx (irrAlarm am) etcdserverpb.AlarmResponse.ty P Q }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Alarm"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); applyErrIs err ∗ authEntryOut Q resp err }}

end spec

end EtcdGrove
end Perennial
