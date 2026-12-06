/-
`RunLeaseTiming(nodes, caches, ops, maxTTL)` (`examples/etcd/dist/client/client.go`): the leaseTiming workload of
`etcd_safe` (kind 11, `examples/etcd/dist/leasetiming`, etcd-grove#90), on its orchestrator machine: `leasetiming.Run`
over its client machines `nodes` (the caches first, then the writers), then `Tally` for the note. Lean-first (no Rocq
counterpart).

**The triple (interim, `notes/lease-timing-scw-proof.md`):** from the package's `isPkgInit`, the level token and the
client machines' addresses `nodes` (read-only), `RunLeaseTiming` returns (no panic: porcupine never finds the history
not linearizable), the token given back. The orchestrator's share of the start is to come with the proof (the
start gives none yet, `wlShare_leaseTiming`); its proof is `sorry` until then.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KVWorkDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- See the file header. -/
abbrev RunLeaseTiming.spec : Prop :=
  ∀ [π : NetProtoGS] (nodes : GoSlice) (ns : List GoString) (caches ops maxTTL : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ nodes ↦*□ ns }}
    (App (App (App (App (Val (@! client.RunLeaseTiming)) (Val #nodes)) (Val #caches)) (Val #ops))
      (Val #maxTTL))
  {{ (r : client.Result), RET #r; levelTok 0 }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
