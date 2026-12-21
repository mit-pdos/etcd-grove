/-
The server-side URL condition on names-only peer HTTP requests. The immutable cluster
field identifies the server's own cluster. Its membership uses the raft directory's URLs.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The member URLs of the server's cluster have no path or query. -/
def srvPlainPeerUrls (s : Loc) : IProp GF :=
  iprop(∃ cl : Loc, structFieldRef EtcdServer go!"cluster" s ↦□ cl ∗ srvPeerUrlsPlain cl)

instance srvPlainPeerUrls_persistent (s : Loc) : Persistent (srvPlainPeerUrls (GF := GF) s) := by
  unfold srvPlainPeerUrls; infer_instance

theorem isServerReqM_plainPeerUrls [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    (au : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isServerReqM (GF := GF) au s E ρ ⊢ srvPlainPeerUrls s := by
  iintro #Hreq
  iunfold isServerReqM at Hreq
  icases Hreq with ⟨⟨%rv, #Hrf⟩, -⟩
  iunfold srvReqFieldsAtM at Hrf
  icases Hrf with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hcl, -, #Hpeers, -⟩
  iunfold srvPeersOk at Hpeers
  icases Hpeers with ⟨-, -, -, #Hdir⟩
  iunfold srvPlainPeerUrls
  iexists rv.cluster
  iframe Hcl
  iapply srvPeerUrlsOk_plain ρ.raft.raft rv.cluster
  iexact Hdir

/-- **The server's cluster's peer URLs answer the raft protocol** (R1, 2026-12-21; `isServerReqM`'s `srvPeersOk`,
lease 7(b) Phase B): the cluster `cl` of the server's immutable `cluster` field is at the members' URLs of a network
`γn` with the server's payload whose every listed host is set to `raftProto (netRh γn)` (`srvPeerUrlsOk`:
`srvClusterDir cl γn.dir ∗ peerAddrsOk γn`). What a follower's `leaseTimeToLive` forward needs of the leader's peer
URLs (with `waitLeader`'s `srvLeaderUrls`, `srvLeaderUrls_hosts`, `leasehttp.raftProto_leaseProtoOk`,
`leasehttp.raftProto_ttlProtoOk`), in place of the opaque `leasePeersOk`. -/
theorem isServerReqM_peerUrlsOk [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    (au : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isServerReqM (GF := GF) au s E ρ ⊢
      ∃ cl : Loc, structFieldRef EtcdServer go!"cluster" s ↦□ cl ∗ srvPeerUrlsOk ρ.raft.raft cl := by
  iintro #Hreq
  iunfold isServerReqM at Hreq
  icases Hreq with ⟨⟨%rv, #Hrf⟩, -⟩
  iunfold srvReqFieldsAtM at Hrf
  icases Hrf with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hcl, -, #Hpeers, -⟩
  iunfold srvPeersOk at Hpeers
  icases Hpeers with ⟨-, -, -, #Hdir⟩
  iexists rv.cluster
  iframe Hcl Hdir

end defs
end EtcdGrove
end Perennial
