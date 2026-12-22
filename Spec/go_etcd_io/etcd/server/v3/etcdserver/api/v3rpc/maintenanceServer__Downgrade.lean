/-
`v3rpc.maintenanceServer.Downgrade` (`maintenance.go:320-328`): #102 item 10, 2026-12-22. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvKV
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvDowngrade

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

/-- **The server's `Downgrade` of the request `r` at the context `ctx`, as the handler calls it** (`ms.d.Downgrade`, the server
`s`): under the caller's resources `P`, given back, `srvDgOut` with `ok` on success. `EtcdServer.Downgrade.spec` gives it at
`srvDgOk c`, `c` the request's content. -/
def v3rpc.downgradeCallee (s : Loc) (ctx : GoInterfaceOk) (r : Loc) (ok : Prop) (P : IProp GF) : IProp GF :=
  iprop({{ P }}
      (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Downgrade")) (Val #(GoInterface.ok ctx))) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); P ∗ srvDgOut ok resp err }})

/-- **`ms.Downgrade(ctx, r)`** (`maintenance.go:320-328`), with the handler's fields (`d` the server `s`, the header `hdr` with its
revision resource `A.revR`) and the server's `Downgrade` as a callee under `P` (`v3rpc.downgradeCallee`): on success (`nil`, and
`ok`), a frozen `DowngradeResponse` with a filled header, an ASCII version and no unknown fields; else no response and an error grpc's server
takes (`srvErrOk`), `togRPCError` of the server's. The contract on the request is the callee's
(`EtcdServer.Downgrade.spec`). -/
abbrev v3rpc.maintenanceServer.Downgrade.spec : Prop :=
  ∀ (ms s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64) (ctx : GoInterfaceOk) (r : Loc) (ok : Prop) (P : IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        structFieldRef v3rpc.maintenanceServer go!"d" ms ↦□
          (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface) ∗
        v3rpc.hdrIs (structFieldRef v3rpc.maintenanceServer go!"hdr" ms) s A cid mid ∗
        A.revR ∗ P ∗ v3rpc.downgradeCallee s ctx r ok P }}
      (App (App (Val (ms @!! go.GoType.PointerType v3rpc.maintenanceServer.ty @!! go!"Downgrade"))
        (Val #(GoInterface.ok ctx))) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        A.revR ∗ P ∗
        ((⌜err = GoInterface.nil ∧ ok⌝ ∗ ∃ c : DowngradeRespC, downgradeRespRoC resp c ∗ ⌜asciiStr c.version ∧ c.uf = []⌝) ∨
         (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ go_etcd_io.etcd.cache.v3.srvErrOk err)) }}

end spec

end EtcdGrove
end Perennial
