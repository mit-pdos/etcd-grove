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

section pureWand
variable {GF : BundledGFunctors}

/-- A wand from a pure premise to a persistent proposition is persistent (by cases on the premise). Stated over
`GF` alone: in `defs`' section it would take `defs`' instances (`sem`, `raftAsm`), and so would `srvNet`, which
uses it. -/
theorem srvNet_pureWand_persistent (φ : Prop) (P : IProp GF) [Persistent P] :
    Persistent iprop(⌜φ⌝ -∗ P) := by
  constructor
  by_cases h : φ
  · iintro H
    ihave #HP := H $$ %h
    imodintro
    iintro %_
    iexact HP
  · iintro -
    imodintro
    iintro %h'
    exact absurd h' h

end pureWand

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

attribute [local instance] srvNet_pureWand_persistent

/-- **What the server's messages carry over the network** (D21 M2, 2026-10-19; the network's
payload, `NetPayload`; 2026-10-27: the node API's): persistently, the protocol facts
(`sentMsg`); once, the credits of a `MsgReadIndex` or a forwarded `MsgProp`, delivered at most
once; any other message may be duplicated, its credits made anew (`msgCredits_intro`, any but a
`MsgProp`'s; 2026-10-30, the repair: until then `msgCredits_none`). (2026-10-19,
D22 S-i) A snapshot's database image carries `srvImage` (`dbImage` at the fresh cluster's start;
the server's clusters send no snapshot); (2026-11-03, the auth-on pair's F8) in the cluster's auth
mode, `srvImageM` (`srvImageOn` when it runs auth on). (2026-10-31, S1: moved here from `InvBuild`, for
`isServerApplyAll`'s transport.) (raft-entsize §4, 2026-11-10) Its messages are of bounded size when the
cluster states a bound on proposed data (`Sz`). (#90 R2, text 2, design (d), coordinator-E #84 7643699076) A
forwarded lease renewal's answer carries the leader's promise (`renewP`, `leaseRenewAsPrimary.spec`'s nil arm) at
the cluster's KV names, pinned at `γ.kvp` (`srvKvPin`): every member's names are `kvCongr` to them (`srvKvTie`), so
the leader wraps its promise in and a follower unwraps it at its own (`validUntilUnderK_kvCongr`). (#90 R2 (A)+(B),
E #84 7679383217) The same for a forwarded renewal's grant witness (`grantW`) and its `404`'s not-found evidence
(`nfP`, `leaseRenewAsPrimary.spec`'s `ErrLeaseNotFound` arm). (#90 R2 (iv-b), E #84 7680380773) That evidence
is vacuous (`γ.lr = false`) where the peer addresses do not route `/leases` to the lease handler. -/
def srvNet (γ : SrvRaft) : NetPayload GF :=
  letI := srvStor (GF := GF) γ
  { P := fun st => iprop(∃ sid, sentMsg γ.cl srvClusterN sid st)
    O := fun st => msgCredits γ.cl srvClusterN st
    once := fun st => st.msg.Type' = MsgReadIndex ∨ st.msg.Type' = MsgProp
    P_pers := fun st => by infer_instance
    dup := fun st h => msgCredits_intro γ.cl srvClusterN st (fun e => h (Or.inr e))
    Sz := γ.cl.maxData ≠ none
    img := fun i D => srvImageM γ i D
    img_pers := fun i D => by infer_instance
    renewP := fun id τ0 ttl => iprop(∃ γk : KVNames, dghostVar γ.kvp DfracDiscarded γk ∗
      (⌜γk.lm = .revocable⌝ -∗ ⌜lease.xS3⌝ -∗ ∃ e : w64, validUntilUnderK γk id e (promiseUntilK τ0 ttl)))
    renewP_pers := fun id τ0 ttl => by infer_instance
    grantW := fun id => iprop(∃ γk : KVNames, dghostVar γ.kvp DfracDiscarded γk ∗ grantSeenK γk id)
    grantW_pers := fun id => by infer_instance
    nfP := fun id => iprop(⌜γ.lr = false⌝ ∨ ∃ γk : KVNames, dghostVar γ.kvp DfracDiscarded γk ∗
      (⌜γk.lm = .revocable⌝ -∗ ⌜γk.au = true⌝ ∨ revokedK γk id))
    nfP_pers := fun id => by infer_instance }

end defs

end EtcdGrove
end Perennial

end
