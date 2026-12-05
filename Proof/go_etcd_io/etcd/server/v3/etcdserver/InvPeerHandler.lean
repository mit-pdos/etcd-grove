/-
**What each request etcd's peer handler serves borrows** (#84 track A, 2026-12-04; #85 7397437214, R1). Lean-first
(no Rocq counterpart).

`peerReqRes γn τ`: the resource a member's peer handler (`etcdhttp.NewPeerHandler`'s mux: rafthttp's handlers, the
members, promote, lease, hash-KV, downgrade and version handlers) lends each request it serves, the `Rs` of
`http.handlerOk` in `NewPeerHandler_dist.spec`'s post and `PeerServe_dist.specG`'s precondition, beside the thread
token of the goroutine `http.Serve` runs the request on (#85 S2: `iprop(peerReqRes γn τ ∗ threadTok)`). Today it is the
raft handler's (`srvServeRes`); the other routes' needs are lent by the token and the gRPC run pool
(`srvPeerServeOk`), `notes/newpeerhandler-assembly.md` §2.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftHandler

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **What each request etcd's peer handler serves borrows** (see the file header): for now the raft handler's
(`srvServeRes`: a reader's token of the transport's lock and the transport's `R`). #85 may extend it (#85 7397437214,
R1): etcd's other peer handlers (lease, read, promote) need more per request (a `levelTok`, the lessor's or the read
path's tokens), added here with the binders they need; `PeerServe_dist.specG`'s caller then supplies
`httpProcSlots` copies of the extended resource. -/
def peerReqRes (γn : NetNames GF) (τ : SrvTr GF) : IProp GF := srvServeRes γn τ

end defs

end EtcdGrove
end Perennial
