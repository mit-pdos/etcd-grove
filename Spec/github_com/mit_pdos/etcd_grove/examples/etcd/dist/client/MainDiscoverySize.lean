/-
`MainDiscoverySize(d)` (`examples/etcd/dist/client/discovery.go`): the machine that prepares the discovery service of the deployment `d`:
it writes the cluster's size at `discSizeKey d.token` in the discovery service's KV, until a write succeeds. Lean-first (no Rocq
counterpart).

**The triple:** from the level token and, if `d` is well formed and has a discovery service, `discSizeShare`: some view `γk` of the
discovery service's KV, served at each of its members' client addresses, and a persistent atomic update for the one put the program
does (it may do it any number of times: a put whose reply is an error may have been applied). The program returns, or tries for ever.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Repr
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DeploymentDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KVWorkDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Proof.go_etcd_io.etcd.client.v3.InvClientNew
public import Proof.strconv.FormatIntDefs
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.discoverySizeKey
public import Perennial.TrustedCode.crypto.fips140

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- What `MainDiscoverySize` writes: the number of the cluster's members, in decimal. -/
def discSizeVal (d : Deployment) : GoString := fmtInt (W64 d.members.length) (W64 10)

/-- **`MainDiscoverySize`'s share** (see the file header). -/
def discSizeShare (d : Deployment) : IProp GF :=
  iprop(∃ Γ : DistView, ([∗list] a ∈ d.discovery.map Member.client, kvViewAt a Γ.kv) ∗
    □ AU <{ ∃∃ (σ : KVState), etcdKV Γ.kv σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV Γ.kv (kvOpStep (.put (putKeyOp (discSizeKey d.token) (discSizeVal d))) σ) ∗ ⌜kvRoom σ⌝, COMM True }>)

/-- See the file header. -/
abbrev MainDiscoverySize.spec : Prop :=
  ∀ (v : deployment.Deployment) (d : Deployment),
  crypto.fips140.GodebugFips140Off →
  Nonempty (WEnv GF) → threadBound GF ≤ 2 ^ 30 →
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ deploymentRepr (GF := GF) v d ∗ (⌜d.WellFormed ∧ d.discovery ≠ []⌝ -∗ discSizeShare d) }}
    (App (Val (@! client.MainDiscoverySize)) (Val #v))
  {{ RET #(); levelTok 0 }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
