/- What a member sees on the second hop through the proxy. -/
module
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.RangeModel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.RangeModel

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy

/-- The only change to a decoded wire request is that explicit ascending
key order becomes the default. The server treats those identically, even
with a limit or revision filters. This says nothing about cache hits. -/
theorem rangeForward (o : OpFull) :
    let incoming := rangeWireOf o
    let forwarded := rangeWireOf (proxyRange incoming)
    v3rpc.rangeCheck forwarded = v3rpc.rangeCheck incoming ∧
    forwarded.base.rev = incoming.base.rev ∧
    forwarded.base.serializable = incoming.base.serializable ∧
    txn.rangeLimitOf forwarded = txn.rangeLimitOf incoming ∧
    txn.srvRangeOk forwarded = txn.srvRangeOk incoming ∧
    txn.srvCount forwarded = txn.srvCount incoming := by
  dsimp only
  by_cases h : sortTargetWire o = W32 0 ∧ sortOrderWire o = W32 1
  · unfold rangeWireOf
    rw [h.1, h.2]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [show rangeWireOf (proxyRange (rangeWireOf o)) = rangeWireOf o from
      rangeWireOf_proxyRange _ _ _ _ _ _ _ _ _ _ _ _ _ h]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Perennial.EtcdGrove.grpcproxy
end
