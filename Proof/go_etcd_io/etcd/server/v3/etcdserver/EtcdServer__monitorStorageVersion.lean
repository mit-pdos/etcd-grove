/-
The trust boundary: `(*EtcdServer).monitorStorageVersion()` (`server.go`) (names-only).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__monitorStorageVersion

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

axiom EtcdServer.monitorStorageVersion.wp_proof [_root_.Perennial.context.Assumptions] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.os.Assumptions] : EtcdServer.monitorStorageVersion.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
