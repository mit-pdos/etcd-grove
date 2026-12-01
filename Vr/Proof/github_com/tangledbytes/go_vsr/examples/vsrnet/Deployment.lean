/- Lean-first (no Rocq counterpart).

# vr: the deployment, as the programs receive it

Go's `vsrnet.Deployment`, field by field (`deployment.go`): the structures the statement
(`Vr/Spec/.../vsrnet/TopLevelRobustness.lean`) quantifies over, and `TopLevelDefs.lean` writes as a
Go value. Which deployments the programs run is Go's `vsrnet.WellFormed`; on any other, every
machine's program returns at once.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

namespace Perennial

namespace vr_dist

/-- Go's `vsrnet.ServerAddrs`: a server machine's go-vsr address (its replica's) and its
configuration listener's. -/
structure ServerAddrs where
  vsr : GoString
  conf : GoString

/-- Go's `vsrnet.ClientAddrs`: a client machine's serve address (the orchestrator's calls), its
configuration listener's, and its go-vsr client's own (parsed by go-vsr, never listened on). -/
structure ClientAddrs where
  serve : GoString
  conf : GoString
  vsr : GoString

/-- Go's `vsrnet.Deployment`: the server machines (`servers[i]` runs replica `i`) and the client
machines (`clients[c]` is client `c`'s, go-vsr client ID `c + 1`). Which deployments the programs
run is Go's `vsrnet.WellFormed`: 1 to 255 servers, 1 to `2 ^ 13` clients, every address valid
(`Net.addrOk`) and distinct from the others, the servers' go-vsr addresses increasing in go-vsr's
member order; on any other deployment every machine's program returns at once. -/
structure Deployment where
  servers : List ServerAddrs
  clients : List ClientAddrs

end vr_dist

end Perennial
