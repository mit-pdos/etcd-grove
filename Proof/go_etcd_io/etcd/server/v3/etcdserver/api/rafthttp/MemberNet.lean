/-
**A member's network, sealed** (the one-`NewServer`-spec plan's M1, `notes/etcd-one-spec-plan.md` §2.7 and "M1
decision: memberNet's owner and signature", 2026-12-06). Lean-first.
* `netDirOk` (moved here from etcdserver's `InvApRes`, same statement): the network's directory well formed.
* `peerAddrsOk γn` (persistent): every listed member's peer URL answers the raft protocol (#89 T5), every member's,
  the member's own included.
* `rafthttp.memberNet γn N vs id dir` (sealed): `NewServer`'s network conjunct, `netHttpOk γn id ∗ peerAddrsOk γn`
  and the names' ties (`γn.N = N`, `γn.dir = dir`, `netDirOk dir`, `rafthttp.bootCfg dir vs`), with its intro and
  elimination laws (`memberNet_intro`, `memberNet_elim`). It names nothing of etcdserver: the server writes
  `rafthttp.memberNet γn (srvNet γ) γ.vs id dir`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.TransportState
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.URLs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api

section pure
variable [GooseExts]

/-- **The network's directory, well formed** (rafthttp stage 6d, 2026-10-24; a premise of
`NewServer.spec`, of the caller's directory): no member `0` (raft's ids are not `0`; the directory
gives an unknown host the owner `0`, `netOwner`), each host of one member's URLs only
(`dirHostsDistinct`), every peer URL a plain `http://` URL (`types.plainPeerURL`: what the
transport's `AddPeer` parses). (Until 2026-12-06 in etcdserver's `InvApRes`.) -/
def netDirOk (dir : w64 → List GoString) : Prop :=
  dir 0 = [] ∧ dirHostsDistinct dir ∧ ∀ (id : w64) (s : GoString), s ∈ dir id → types.plainPeerURL s

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **Every listed member's peer URL answers the raft protocol** (#89 T5, agreed 2026-12-05): each host of a peer
URL of the directory, of any member, is set to the network's raft protocol and dialed directly (`http.httpProtoAt`).
What a client of a peer URL (`leasehttp.RenewHTTP`, `PromoteMember`) needs of it. -/
def peerAddrsOk (γn : NetNames GF) : IProp GF :=
  iprop(□ ∀ (id : w64) (h : GoString), ⌜go!"http://" ++ h ∈ γn.dir id⌝ -∗
    http.httpProtoAt h (raftProto (netRh γn)))

instance peerAddrsOk_persistent (γn : NetNames GF) : Persistent (peerAddrsOk γn) := by
  unfold peerAddrsOk; infer_instance

/-- **The member `id`'s network** (sealed; `NewServer`'s network conjunct, §2.7): the network's HTTP side ready for
`id` (`netHttpOk`), every listed peer URL answering the raft protocol (`peerAddrsOk`), the network's payload `N`
and directory `dir`, the directory well formed (`netDirOk`) and naming exactly raft's peers `vs`
(`rafthttp.bootCfg`). -/
@[no_expose] def rafthttp.memberNet (γn : NetNames GF) (N : NetPayload GF) (vs : List w64) (id : w64)
    (dir : w64 → List GoString) : IProp GF :=
  iprop(netHttpOk γn id ∗ peerAddrsOk γn ∗
    ⌜γn.N = N ∧ γn.dir = dir ∧ netDirOk dir ∧ rafthttp.bootCfg dir vs⌝)

instance rafthttp.memberNet_persistent (γn : NetNames GF) (N : NetPayload GF) (vs : List w64) (id : w64)
    (dir : w64 → List GoString) : Persistent (rafthttp.memberNet γn N vs id dir) := by
  unfold rafthttp.memberNet; infer_instance

/-- **`memberNet`'s introduction** (the producers': `etcd_dist.memberNet_of_facts`, `etcdstart.netHttp_reserveLP`'s
users). -/
theorem rafthttp.memberNet_intro (γn : NetNames GF) (N : NetPayload GF) (vs : List w64) (id : w64)
    (dir : w64 → List GoString) (hN : γn.N = N) (hd : γn.dir = dir) (hok : netDirOk dir)
    (hb : rafthttp.bootCfg dir vs) :
    netHttpOk γn id ∗ peerAddrsOk γn ⊢ rafthttp.memberNet γn N vs id dir := by
  iintro ⟨#Hh, #Hp⟩
  unfold rafthttp.memberNet
  iframe Hh Hp
  ipure_intro
  exact ⟨hN, hd, hok, hb⟩

/-- **`memberNet`'s elimination** to today's pieces (`NewServer`'s `#Hnet`, `Hγn`, `netDirOk`, `rafthttp.bootCfg`,
and the peer URLs' protocol). -/
theorem rafthttp.memberNet_elim (γn : NetNames GF) (N : NetPayload GF) (vs : List w64) (id : w64)
    (dir : w64 → List GoString) :
    rafthttp.memberNet γn N vs id dir ⊢
      netHttpOk γn id ∗ peerAddrsOk γn ∗
        ⌜γn.N = N ∧ γn.dir = dir ∧ netDirOk dir ∧ rafthttp.bootCfg dir vs⌝ := by
  unfold rafthttp.memberNet
  iintro H
  iexact H

end defs

end EtcdGrove
end Perennial

end
