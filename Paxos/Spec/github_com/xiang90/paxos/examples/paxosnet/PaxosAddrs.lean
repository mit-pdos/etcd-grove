/- Lean-first (no Rocq counterpart).

`paxosnet.PaxosAddrs`'s spec: a new slice of the deployment's paxos node addresses (`D.paxosAddrs`).
-/
module

public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.DeployRepr

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.xiang90.paxos.examples.paxosnet.Assumptions]

open github_com.xiang90.paxos.examples.paxosnet paxos_dist

/-- Of a Go value `v` holding `D`, `PaxosAddrs(v)` returns a new slice of `D`'s paxos node addresses, in
paxos's layout (with its capacity, for appending). -/
abbrev github_com.xiang90.paxos.examples.paxosnet.PaxosAddrs.spec : Prop :=
  ∀ (v : github_com.xiang90.paxos.examples.paxosnet.Deployment) (D : paxos_dist.Deployment),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.paxos.examples.paxosnet ∗ deployRepr v D }}
    (App (Val (@! github_com.xiang90.paxos.examples.paxosnet.PaxosAddrs)) (Val #v))
  {{ (sl : GoSlice), RET #sl; sl ↦* D.paxosAddrs ∗ ownSliceCap GoString sl (DFrac.own 1) }}

end spec

end Perennial
