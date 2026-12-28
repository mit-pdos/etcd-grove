/-
**The server's network payload** `srvNet` (lease 7(b) Phase B, 2026-12-11: moved down from `InvApplyAll.lean`, name
and statement unchanged, so that `InvProposer`'s `srvPeersOk` can name it; `InvApplyAll` imports `InvProposer`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **What the server's messages carry over the network** (D21 M2, 2026-10-19; the network's
payload, `NetPayload`; 2026-10-27: the node API's): persistently, the protocol facts
(`sentMsg`); once, the credits of a `MsgReadIndex` or a forwarded `MsgProp`, delivered at most
once; any other message may be duplicated, its credits made anew (`msgCredits_intro`, any but a
`MsgProp`'s; 2026-10-30, the repair: until then `msgCredits_none`). (2026-10-19,
D22 S-i) A snapshot's database image carries `srvImage` (`dbImage` at the fresh cluster's start;
the server's clusters send no snapshot); (2026-11-03, the auth-on pair's F8) in the cluster's auth
mode, `srvImageM` (`srvImageOn` when it runs auth on). (2026-10-31, S1: moved here from `InvBuild`, for
`isServerApplyAll`'s transport.) (raft-entsize §4, 2026-11-10) Its messages are of bounded size when the
cluster states a bound on proposed data (`Sz`). (2026-12-28) Its members may answer the lease time-to-live path as
the cluster's names say (`lans`). -/
def srvNet (γ : SrvRaft) : NetPayload GF :=
  letI := srvStor (GF := GF) γ
  { P := fun st => iprop(∃ sid, sentMsg γ.cl srvClusterN sid st ∗
        nodeSnapStepped γ.cl st.msg.To' (decide (st.msg.Type' = MsgSnap)))
    O := fun st => msgCredits γ.cl srvClusterN st
    once := fun st => st.msg.Type' = MsgReadIndex ∨ st.msg.Type' = MsgProp
    P_pers := fun st => by infer_instance
    dup := fun st h => msgCredits_intro γ.cl srvClusterN st (fun e => h (Or.inr e))
    Sz := γ.cl.maxData ≠ none
    img := fun i D => srvImageM γ i D
    img_pers := fun i D => by infer_instance
    lans := γ.lans = true }

end defs

end EtcdGrove
end Perennial

end
