/- Allocate the concrete server and return it through v3lockpb.LockServer. -/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.NewLockServer

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.v3lock
open Iris Iris.BI Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.Assumptions]

theorem NewLockServer.wp_proof : NewLockServer.spec (GF := GF) (hG := hG) := by
  intro c
  wp_start
  wp_auto
  wp_alloc ls as Hls
  ihave %hn := typedPointsto_not_null _ _ _ $$ Hls
  iStructNamed Hls
  ipersist c
  wp_auto
  iapply HΦ
  unfold isLockService isLockServer
  iexists ls
  iframe c
  ipureintro; exact ⟨rfl, hn⟩

end Perennial.EtcdGrove.v3lock
end
