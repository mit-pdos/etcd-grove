/-
**The watch responses' wire part, heap-free** (#81 switch step S-B for Watch, 2026-12-05): the projection
`watchRespWire` (the model without its ghost source) and the header's content as the model's header
`watchHdrToM`, moved here from `WatchRespCodec.lean` (unchanged) so that the interface laws
(`WatchIface.lean`) and `serverWatchStream.newResponseHeader.spec` name them without importing the codec.
It imports only the model (`WatchMsgModel`), so that the old reply model (`InvWatchStream.lean`'s
`watchRespMsg`, C2b) can name `watchHdrToM`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchMsgModel
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeaderWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

/-- **A watch response's wire part**: the model without its ghost source. -/
def watchRespWire (m : WatchRespM) : WatchRespM := { m with src := none }

/-- A `ResponseHeader`'s content as the header model. -/
def watchHdrToM (h : EtcdPb.HdrC) : HdrM := ⟨h.clusterId, h.memberId, h.revision, h.raftTerm, h.leaderId⟩

end v3rpc
end EtcdGrove
end Perennial
