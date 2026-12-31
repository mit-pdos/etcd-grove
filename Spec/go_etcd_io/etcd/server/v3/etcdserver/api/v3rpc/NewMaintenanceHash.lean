/- The Maintenance constructor, retaining the hash storage and header. -/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.NewMaintenanceServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvAuthAdmin
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashSample
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.maintenanceServer__Status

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

/-- **The slots for `Snapshot`'s copies** (2026-12-26): the handler puts an element into the channel before it
starts a copy, or refuses the request when the channel is full, and the copying goroutine takes one out at its
end. The elements carry nothing: the channel's capacity alone is the limit, and nothing here relies on it. -/
def v3rpc.snapSlots (ms : Loc) : IProp GF :=
  iprop(∃ (ch : Loc) (γ : ChanNames),
    structFieldRef v3rpc.maintenanceServer go!"snapshots" ms ↦□ ch ∗
    isChanBag γ ch (fun _ : Unit => iprop(True)))

instance v3rpc.snapSlots_persistent (ms : Loc) : Persistent (v3rpc.snapSlots (GF := GF) ms) := by
  unfold v3rpc.snapSlots; infer_instance

/-- The inner Maintenance receiver's logger and delegates (and, #101 item 10, the leader
getter `rg` and transferrer `lt` `MoveLeader` reads, and, #102 item 10, the `d` `Downgrade` calls: the server; and `Snapshot`'s slots). -/
def v3rpc.maintFields (ms s : Loc) (hn : GoInterface) : IProp GF :=
  iprop(∃ lg : Loc,
    structFieldRef v3rpc.maintenanceServer go!"lg" ms ↦□ lg ∗ zapLoggerOk lg ∗
    structFieldRef v3rpc.maintenanceServer go!"defrag" ms ↦□
      (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface) ∗
    structFieldRef v3rpc.maintenanceServer go!"a" ms ↦□
      (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface) ∗
    structFieldRef v3rpc.maintenanceServer go!"healthNotifier" ms ↦□ hn ∗
    structFieldRef v3rpc.maintenanceServer go!"rg" ms ↦□
      (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface) ∗
    structFieldRef v3rpc.maintenanceServer go!"lt" ms ↦□
      (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface) ∗
    structFieldRef v3rpc.maintenanceServer go!"d" ms ↦□
      (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface) ∗
    v3rpc.snapSlots ms)

instance v3rpc.maintFields_persistent (ms s : Loc) (hn : GoInterface) :
    Persistent (v3rpc.maintFields (GF := GF) ms s hn) := by
  unfold v3rpc.maintFields; infer_instance

abbrev v3rpc.NewMaintenanceServer.hashSpec : Prop :=
    ∀ (s : Loc) (A : v3rpc.KVAns GF) (lg0 wsl : Loc) (hn : GoInterface) (γ : mvcc.api.MvccName),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.raftKV s A ∗ srvCfgFieldAddr s go!"Logger" ↦□ lg0 ∗
        srvKVAddr s ↦□ v3rpc.wsIface wsl ∗ □ mvcc.api.isMvcc (v3rpc.wsIface wsl) γ ∗ zapLoggerOrNil lg0 }}
      (App (App (Val (@! v3rpc.NewMaintenanceServer)) (Val #s)) (Val #hn))
    {{ (v : GoInterface), RET #v; ∃ (p ms aa : Loc) (hs : GoInterface) (cid mid : w64),
        ⌜v = interface.mkOk (go.GoType.PointerType v3rpc.authMaintenanceServer.ty) #p⌝ ∗
        v3rpc.amsIs p ms aa ∗ ⌜aa ≠ null⌝ ∗
        structFieldRef v3rpc.AuthAdmin go!"ag" aa ↦□
          (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface) ∗
        structFieldRef v3rpc.maintenanceServer go!"hasher" ms ↦□ hs ∗
        mvcc.api.hashStoreAnswer γ hs ∗
        v3rpc.hdrIs (structFieldRef v3rpc.maintenanceServer go!"hdr" ms) s A cid mid ∗
        v3rpc.maintFields ms s hn ∗
        -- (d4-status-srv, 2026-12-21) the fields `Status` reads, its version adapter `va`
        ∃ va : Loc, v3rpc.maintStatusFields ms s va }}

end spec
end EtcdGrove
end Perennial
