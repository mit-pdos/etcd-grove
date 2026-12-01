/- Lean-first (no Rocq counterpart).

# vr's go-vsr addresses: the deployment's

The class `VsrWire.Cfg` is the well-formed deployment the proof is about (`cfgD`, `cfgWF`); the go-vsr
addresses of its machines are one list, `VsrWire.addrs` (the clients', then the servers':
`vr_dist.Deployment.vsrAddrs`), over which the wire's protocols (`Wire/Basic.lean`) and `ipv4port`'s
configured addresses (`Spec/ipv4port.lean`) are; the members, `VsrWire.members` (the servers'), are
what go-vsr's replicas and clients are configured with. The top-level proof makes the instance from a
well-formed deployment.
-/
module

public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.DeployDefs
public import Vr.Proof.github_com.tangledbytes.go_vsr.Proof.ipv4port.AddrOk

@[expose] public section

noncomputable section

namespace VsrWire

open Perennial

/-- The deployment the proof is about, well formed. -/
class Cfg where
  cfgD : vr_dist.Deployment
  cfgWF : cfgD.WF

/-- The go-vsr addresses of the machines: the clients', then the servers'. -/
abbrev addrs [Cfg] : List GoString := Cfg.cfgD.vsrAddrs

/-- The members: the servers' go-vsr addresses (replica `i`'s at `i`). -/
abbrev members [Cfg] : List GoString := Cfg.cfgD.members

theorem members_sub [Cfg] : ∀ a ∈ members, a ∈ addrs := Cfg.cfgD.members_sub

/-- Every go-vsr address parses back (go-vsr's `FromHostPort` succeeds on it and its `String()` gives
it back): it is `AddrOk` (`ipv4port.parsesBack_of_addrOk`). -/
theorem addrs_back [Cfg] : ∀ a ∈ addrs, github_com.tangledbytes.go_vsr.pkg.ipv4port.parsesBack a = true :=
  fun a ha => github_com.tangledbytes.go_vsr.pkg.ipv4port.parsesBack_of_addrOk
    (Cfg.cfgWF.ok a (Cfg.cfgD.vsrAddrs_sub a ha))

end VsrWire
