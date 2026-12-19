/- The Maintenance constructor, retaining the hash storage and header. -/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.NewMaintenanceServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvAuthAdmin
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashSample

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

abbrev v3rpc.NewMaintenanceServer.hashSpec : Prop :=
    ∀ (s : Loc) (A : v3rpc.KVAns GF) (lg0 wsl : Loc) (hn : GoInterface) (γ : mvcc.api.MvccName),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.raftKV s A ∗ srvCfgFieldAddr s go!"Logger" ↦□ lg0 ∗
        srvKVAddr s ↦□ v3rpc.wsIface wsl ∗ □ mvcc.api.isMvcc (v3rpc.wsIface wsl) γ }}
      (App (App (Val (@! v3rpc.NewMaintenanceServer)) (Val #s)) (Val #hn))
    {{ (v : GoInterface), RET #v; ∃ (p ms aa : Loc) (hs : GoInterface) (cid mid : w64),
        ⌜v = interface.mkOk (go.GoType.PointerType v3rpc.authMaintenanceServer.ty) #p⌝ ∗
        v3rpc.amsIs p ms aa ∗ ⌜aa ≠ null⌝ ∗
        structFieldRef v3rpc.AuthAdmin go!"ag" aa ↦□
          (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface) ∗
        structFieldRef v3rpc.maintenanceServer go!"hasher" ms ↦□ hs ∗
        mvcc.api.hashStoreAnswer γ hs ∗
        v3rpc.hdrIs (structFieldRef v3rpc.maintenanceServer go!"hdr" ms) s A cid mid }}

end spec
end EtcdGrove
end Perennial
