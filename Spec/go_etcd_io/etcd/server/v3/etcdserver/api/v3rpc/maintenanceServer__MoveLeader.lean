/-
`v3rpc.maintenanceServer.MoveLeader` (`maintenance.go:307-318`). Lean-first (no Rocq counterpart);
#101 item 10 (2026-12-21). The server's `MoveLeader` is abstracted as a callee triple
(`v3rpc.moveLeaderCallee`), as `maintenanceServer.Defragment`'s `defragCallee`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvKV
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMoveLeaderRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMoveLeaderResponse

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI EtcdPb go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **The server's `MoveLeader` at the context `ctx`, as the handler calls it** (`ms.lt.MoveLeader`, the
server `s`): under the caller's resources `P`, given back, `nil` or a non-nil error the server's request path
reports (`applyErrIs`, which `togRPCError` takes). `EtcdServer.MoveLeader.spec` gives it (its sentinels
forgotten). -/
def v3rpc.moveLeaderCallee (s : Loc) (ctx : GoInterfaceOk) (P : IProp GF) : IProp GF :=
  iprop(∀ (lead tr : w64), {{ P }}
      (App (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"MoveLeader"))
        (Val #(GoInterface.ok ctx))) (Val #lead)) (Val #tr))
    {{ (err : GoInterface), RET #err; P ∗
        (⌜err = GoInterface.nil⌝ ∨ (⌜err ≠ GoInterface.nil⌝ ∗ applyErrIs err)) }})

/-- **`ms.MoveLeader(ctx, tr)`** (`maintenance.go:307-318`), with the handler's fields (`rg` and `lt` the
server `s`, its member id `s.memberID`, the header `hdr` with its revision resource `A.revR`), the frozen
request `r` (`tr.TargetID` read), and the server's `MoveLeader` as a callee under `A.revR` and the
caller's `P` together (`v3rpc.moveLeaderCallee`): if this member is not the leader (`s.MemberID() != s.Leader()`, at one load),
`rpctypes.ErrGRPCNotLeader` (a `*status.Error`, `v3rpc.errVarSet`); else the server's `MoveLeader` from the
leader read again to `TargetID`, whose error goes through `togRPCError`; else a fresh response with a filled
header. Success (`nil` and a frozen `MoveLeaderResponse`, its `Header` filled) says only that the server's
`MoveLeader` returned `nil` (`EtcdServer.MoveLeader.spec`: some load of `s.lead` saw the target), not that
the target is (still) the leader. Failure: `nil` and an error grpc's server takes (`srvErrOk`). -/
abbrev v3rpc.maintenanceServer.MoveLeader.spec : Prop :=
  ∀ (ms s : Loc) (A : v3rpc.KVAns GF) (cid mid sid : w64) (ctx : GoInterfaceOk) (r : Loc)
    (c : MoveLeaderReqC) (P : IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        structFieldRef v3rpc.maintenanceServer go!"rg" ms ↦□
          (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface) ∗
        structFieldRef v3rpc.maintenanceServer go!"lt" ms ↦□
          (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface) ∗
        structFieldRef go_etcd_io.etcd.server.v3.etcdserver.EtcdServer go!"memberID" s ↦□ sid ∗
        v3rpc.hdrIs (structFieldRef v3rpc.maintenanceServer go!"hdr" ms) s A cid mid ∗
        go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.errVarSet
          go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCNotLeader ∗
        moveLeaderReqRoC r c ∗ A.revR ∗ P ∗ v3rpc.moveLeaderCallee s ctx iprop(A.revR ∗ P) }}
      (App (App (Val (ms @!! go.GoType.PointerType v3rpc.maintenanceServer.ty @!! go!"MoveLeader"))
        (Val #(GoInterface.ok ctx))) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        A.revR ∗ P ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ c : MoveLeaderRespC, moveLeaderRespRoC resp c) ∨
         (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ go_etcd_io.etcd.cache.v3.srvErrOk err)) }}

end spec
end EtcdGrove
end Perennial
