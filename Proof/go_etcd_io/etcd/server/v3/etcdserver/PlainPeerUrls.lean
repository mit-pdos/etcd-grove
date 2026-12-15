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

end defs
end EtcdGrove
end Perennial
