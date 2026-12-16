/-
**grpc-prometheus's server metrics** (split out of `InvGrpcServer.lean`, 2026-11-25,
`notes/phase7-endstate.md` §4): `promSrvMetrics m`, persistent, opaque (`□` of the opaque `promSrvMetricsRaw`): a `*ServerMetrics` `m`
made by `NewServerMetrics` (its counters and histograms, safe from any goroutine), whose
interceptors are transparent. (Its options, `promSrvMetricsOpt`, are defined in
`Proof/github_com/grpc_ecosystem/go_grpc_middleware/providers/prometheus/Defs.lean`.)
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.GooseLang.Lang

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- `promSrvMetrics`' fact, raw (opaque; until etcd-grove#94 pinS mw, 2026-12-16, `promSrvMetrics` itself was an
`axiom` predicate, with its persistence a second axiom: an `opaque` is no claim, and the persistence is now the
definition's). -/
opaque promSrvMetricsRaw {GF : BundledGFunctors} [GooseExts] (m : Loc) : IProp GF

/-- **grpc-prometheus's server metrics `m`** (persistent; see the file header): made only by
`NewServerMetrics`' trust-boundary axiom (`grpc_prometheus.NewServerMetrics.implOk`). -/
def promSrvMetrics {GF : BundledGFunctors} [GooseExts] (m : Loc) : IProp GF := iprop(□ promSrvMetricsRaw m)

instance promSrvMetrics_persistent {GF : BundledGFunctors} [GooseExts] (m : Loc) :
    Persistent (promSrvMetrics (GF := GF) m) := by
  unfold promSrvMetrics; infer_instance

end EtcdGrove
end Perennial
