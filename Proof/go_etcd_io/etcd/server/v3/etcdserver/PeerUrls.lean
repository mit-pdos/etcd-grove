/-
**The cluster's peer URLs, as the request path needs them** (lease 7(b), Phase A, 2026-12-09; ledger
"2026-12-09 — lease 7(b)", coordinator-E #84 7554080062, 7554089587). Lean-first.
* `srvClusterDir cl dir` (persistent): the cluster `cl` at members' URLs `U` (`isRaftClusterU`) that are the
  directory's (`U k = some us → us = dir k`). `Finalize` makes the cluster's lock invariant at exactly that `U`
  (the first start's `bootGo.memMap`, a restart's image `mem'`); `bootOk`/`bootOkR` keep it (`#Hrcd`).
* `srvPeerUrlsPlain cl` (persistent): the cluster at members' URLs that are all `types.plainPeerURL`
  (`http://` and a host:port, no path): `srvPeersOk`'s, for the forwarding loops of `EtcdServer.LeaseRenew` and
  `EtcdServer.PromoteMember` (through `waitLeader`). From `srvClusterDir` and the directory's `netDirOk`.
* (Phase B, 2026-12-11; ledger "2026-12-11 — lease 7(b) Phase B") `srvPeerUrlsOk γ cl` (persistent): the cluster's
  members' URLs are the directory of a network `γn` whose listed peer URLs answer the raft protocol (`peerAddrsOk`) and
  whose payload is the server's (`srvNet γ`): `srvPeersOk`'s, in place of `srvPeerUrlsPlain`. `srvLeaderUrls γ urls`:
  `waitLeader`'s, the leader's URLs one member's entry of that directory; what `LeaseRenew` needs to send `RenewHTTP`
  to the leader over the raft protocol.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Defs
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.URLs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.MemberNet
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvNet

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The cluster's members' peer URLs are the directory's** (persistent): the cluster `cl` at the URLs `U`,
each member's the directory's. -/
def srvClusterDir (cl : Loc) (dir : w64 → List GoString) : IProp GF :=
  iprop(∃ U, membership.isRaftClusterU cl U ∗ ⌜∀ k us, U k = some us → us = dir k⌝)

instance srvClusterDir_persistent (cl : Loc) (dir : w64 → List GoString) :
    Persistent (srvClusterDir (GF := GF) cl dir) := by
  unfold srvClusterDir; infer_instance

/-- **The cluster's members' peer URLs are plain** (persistent): the cluster `cl` at the URLs `U`, every one a
`types.plainPeerURL`. -/
def srvPeerUrlsPlain (cl : Loc) : IProp GF :=
  iprop(∃ U, membership.isRaftClusterU cl U ∗
    ⌜∀ k us u, U k = some us → u ∈ us → types.plainPeerURL u⌝)

instance srvPeerUrlsPlain_persistent (cl : Loc) :
    Persistent (srvPeerUrlsPlain (GF := GF) cl) := by
  unfold srvPeerUrlsPlain; infer_instance

/-- **Plain from the directory's**: a directory whose URLs are plain (`netDirOk`'s third conjunct) makes the
cluster's plain. -/
theorem srvPeerUrlsPlain_of_dir (cl : Loc) (dir : w64 → List GoString)
    (hd : ∀ (id : w64) (s : GoString), s ∈ dir id → types.plainPeerURL s) :
    srvClusterDir (GF := GF) cl dir ⊢ srvPeerUrlsPlain cl := by
  iunfold srvClusterDir
  iunfold srvPeerUrlsPlain
  iintro ⟨%U, #Hc, %HU⟩
  iexists U
  iframe Hc
  ipureintro
  intro k us u hk hu
  rw [HU k us hk] at hu
  exact hd k u hu

/-- **The cluster, forgetting its URLs**. -/
theorem srvClusterDir_isRaftCluster (cl : Loc) (dir : w64 → List GoString) :
    srvClusterDir (GF := GF) cl dir ⊢ membership.isRaftCluster cl := by
  iunfold srvClusterDir
  iintro ⟨%U, #Hc, -⟩
  iunfold membership.isRaftCluster
  iexists U
  iexact Hc

end defs

section net
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The cluster's members' peer URLs are served by the server's raft network** (persistent; lease 7(b) Phase B,
2026-12-11). Developer invariant: the peer URLs etcd's cluster stores for its members (`--initial-cluster`, each member's
`--initial-advertise-peer-urls`) are the addresses its peers' raft-over-HTTP handlers listen on, so a request to any of
them reaches a member of this cluster. Formally: some network `γn` whose directory holds the cluster's members' URLs
(`srvClusterDir`), whose every listed host answers the raft protocol (`peerAddrsOk`), well formed (`netDirOk`), and whose
payload is the server's (`srvNet γ`). -/
def srvPeerUrlsOk (γ : SrvRaft) (cl : Loc) : IProp GF :=
  iprop(∃ γn : NetNames GF, srvClusterDir cl γn.dir ∗ peerAddrsOk γn ∗ ⌜netDirOk γn.dir ∧ γn.N = srvNet γ⌝)

instance srvPeerUrlsOk_persistent (γ : SrvRaft) (cl : Loc) :
    Persistent (srvPeerUrlsOk (GF := GF) γ cl) := by
  unfold srvPeerUrlsOk; infer_instance

/-- **The leader's peer URLs, a member's entry of the server's raft network** (persistent; lease 7(b) Phase B): what
`waitLeader` gives. Developer invariant: the `PeerURLs` of the member `waitLeader` returns are one member's advertised
peer URLs, served by the raft protocol of the server's network. -/
def srvLeaderUrls (γ : SrvRaft) (urls : List GoString) : IProp GF :=
  iprop(∃ (γn : NetNames GF) (k : w64), peerAddrsOk γn ∗ ⌜netDirOk γn.dir ∧ γn.N = srvNet γ ∧ urls = γn.dir k⌝)

instance srvLeaderUrls_persistent (γ : SrvRaft) (urls : List GoString) :
    Persistent (srvLeaderUrls (GF := GF) γ urls) := by
  unfold srvLeaderUrls; infer_instance

/-- **`srvPeerUrlsOk`'s introduction** (`NewServer`'s arms: `bootOk`'s `#Hrcd`, the arms' `#Hpao`, `%Hγn`, `netDirOk`). -/
theorem srvPeerUrlsOk_intro (γ : SrvRaft) (cl : Loc) (γn : NetNames GF) (dir : w64 → List GoString)
    (hd : γn.dir = dir) (hok : netDirOk dir) (hN : γn.N = srvNet γ) :
    srvClusterDir (GF := GF) cl dir ∗ peerAddrsOk γn ⊢ srvPeerUrlsOk γ cl := by
  subst hd
  iintro ⟨#Hc, #Hp⟩
  iunfold srvPeerUrlsOk
  iexists γn
  iframe Hc Hp
  ipureintro
  exact ⟨hok, hN⟩

/-- **Plain, from the network's** (`srvPeerUrlsPlain_of_dir` at the network's directory). -/
theorem srvPeerUrlsOk_plain (γ : SrvRaft) (cl : Loc) :
    srvPeerUrlsOk (GF := GF) γ cl ⊢ srvPeerUrlsPlain cl := by
  iunfold srvPeerUrlsOk
  iintro ⟨%γn, #Hc, -, %Hok⟩
  iapply (srvPeerUrlsPlain_of_dir cl γn.dir Hok.1.2.2)
  iexact Hc

/-- **Each leader URL, a raft host** (lease 7(b) Phase B, R2's requirement, coordinator-E's relay 2026-12-11): one
network `γn` with the server's payload, and every URL of the list `http://` followed by a host `h` that is a valid URL host
(`http.urlHostOk`: `RenewHTTP`'s `urlOf h …` premise) and answers the raft protocol of `γn` (`http.httpProtoAt`); and
(#90 R2) the network's renewal registry (`peerAddrsOk_reg`), which `RenewHTTP.specProto` takes. -/
theorem srvLeaderUrls_hosts (γ : SrvRaft) (urls : List GoString) :
    srvLeaderUrls (GF := GF) γ urls ⊢
      ∃ γn : NetNames GF, ⌜γn.N = srvNet γ⌝ ∗ leasehttp.renewRegInv γn.rnw ∗
        □ ∀ u : GoString, ⌜u ∈ urls⌝ -∗ ∃ h : GoString, ⌜u = go!"http://" ++ h ∧ http.urlHostOk h⌝ ∗
          http.httpProtoAt h (raftProto (netRh γn)) := by
  iunfold srvLeaderUrls
  iintro ⟨%γn, %k, #Hp, %Hok⟩
  obtain ⟨Hd, HN, rfl⟩ := Hok
  iexists γn
  isplitr
  · ipureintro; exact HN
  isplitr
  · iapply peerAddrsOk_reg γn $$ Hp
  iintro !> %u %hu
  have hpl : types.plainPeerURL u := Hd.2.2 k u hu
  obtain ⟨hpre, hhp⟩ := hpl
  have hs : u = go!"http://" ++ u.drop 7 := by
    have h := List.isPrefixOf_iff_prefix.1 hpre
    obtain ⟨t, ht⟩ := h
    rw [← ht]; simp
  iexists u.drop 7
  isplitr
  · ipureintro; exact ⟨hs, hhp⟩
  ihave #Hp := peerAddrsOk_at γn $$ Hp
  have hm : go!"http://" ++ u.drop 7 ∈ γn.dir k := by rw [← hs]; exact hu
  iapply Hp $$ %k %(u.drop 7) %hm

end net

end EtcdGrove
end Perennial

end
