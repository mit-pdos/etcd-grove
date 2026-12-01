/- Lean-first (no Rocq counterpart).

# The well-formed deployment the driver's proofs are about

`PxCfg`: a well-formed deployment (`paxos_dist.Deployment.WF`), as a class, as rabia's `RbCfg`. The
protocol proof's shape (`PaxosNs`: `nA`, `nL`, `nC`) is its sizes (`PxCfg.toPaxosNs`), and the node
addresses the protocol runs over (`RunServer`'s and `NewNetCluster`'s `addrs`) are its paxos
addresses (`pxAddrs`, Go's `PaxosAddrs(d)`). The start makes the instance from the statement's
deployment when it is well formed.
-/
module

public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.DeployDefs
public import Paxos.Proof.github_com.xiang90.paxos.Ids

@[expose] public section

noncomputable section

namespace Perennial

namespace github_com.xiang90.paxos.examples.paxosnet

/-- A well-formed deployment. -/
class PxCfg where
  cfgD : paxos_dist.Deployment
  cfgWF : cfgD.WF

variable [PxCfg]

open PxCfg

/-- The protocol's shape: the deployment's sizes. -/
instance PxCfg.toPaxosNs : github_com.xiang90.paxos.PaxosNs where
  nA := cfgD.na
  nL := cfgD.nl
  nC := cfgD.nc
  nA_pos := cfgWF.na_pos
  nA_le := cfgWF.na_le
  nL_le := cfgWF.nl_le
  nC_pos := cfgWF.nc_pos
  nC_le := cfgWF.nc_le

theorem nA_eq : github_com.xiang90.paxos.nA = cfgD.na := rfl
theorem nL_eq : github_com.xiang90.paxos.nL = cfgD.nl := rfl
theorem nC_eq : github_com.xiang90.paxos.nC = cfgD.nc := rfl

/-- The paxos node addresses (Go's `PaxosAddrs(d)`). -/
abbrev pxAddrs : List GoString := cfgD.paxosAddrs

/-- Client `c`'s serve address. -/
def serveAddr (c : Nat) : GoString := cfgD.serveAddrs.getD c []

theorem pxAddrs_length :
    pxAddrs.length = github_com.xiang90.paxos.nA + github_com.xiang90.paxos.nL +
      github_com.xiang90.paxos.nC :=
  cfgD.length_paxosAddrs

theorem addrs_nodup : cfgD.addrs.Nodup := cfgWF.nodup

theorem addrs_ok : ∀ a ∈ cfgD.addrs, Net.addrOk a = true := cfgWF.ok

theorem serveAddrs_length : cfgD.serveAddrs.length = github_com.xiang90.paxos.nC :=
  cfgD.length_serveAddrs

end github_com.xiang90.paxos.examples.paxosnet

end Perennial
