/-
`(*clientv3.progressRequest).toPB()` (`client/v3/watch.go`; the watch slice's unit W-C). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvWatch

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3 client

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- `pr.toPB()`: a `*pb.WatchRequest` the client sends holding a progress request (the request model's
message, `pbWatchRequestU.send`: #81 S-B for Watch, L2). -/
abbrev progressRequest.toPB.spec : Prop :=
  ∀ (pr : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 }}
    (App (Val (pr @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.progressRequest.ty @!! go!"toPB"))
      (Val #()))
  {{ (p : Loc), RET #p; (v3rpc.pbWatchRequestU (GF := GF)).send p .progress }}

end spec

end EtcdGrove
end Perennial
