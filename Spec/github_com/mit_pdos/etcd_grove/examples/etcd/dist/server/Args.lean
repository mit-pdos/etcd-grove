/- Lean-first (no Rocq counterpart).

`server.Args(c)` (`examples/etcd/dist/server/etcdmain.go`, approved text of `p2-realmain` `3ea5e612447`): the command line with which etcd's own `main`
runs the member with configuration `c`: the program's name and the settings `mainArgs c ps` (`Proof/.../server/MainArgs.lean`), each as `--name=value`.

With the quota (`--quota-backend-bytes`, after `--snapshot-catchup-entries`: decided by zeldovich 2026-12-28) and, for a member with a health
address, `--listen-metrics-urls` (etcd's `serveMetrics` then serves `/health`, `/livez`, `/readyz` and `/metrics` there).
-/
module

public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainEnv
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]

/-- **`Args(c)`**: a fresh slice of `argTextsD c ps disc`, `disc` the discovery service's addresses (none: `argTexts c ps`,
`argTextsD_none`); the bound on their length is `strings.Join.spec`'s. The corruption check's period, and the retention when it is a period,
are not negative: `mainArgs` has the text of such a duration only. (The third period is passed only when it is positive.) -/
abbrev Args.spec : Prop :=
  ∀ (c : server.Config) (ps : List server.Peer) (disc : List GoString),
  0 ≤ sint.Z c.CorruptCheckTime' → (c.CompactorMode' = go!"periodic" → 0 ≤ sint.Z c.Retention') →
  ((go!",").intercalate disc).length < 2 ^ 61 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗ c.Cluster' ↦*□ ps ∗
      c.Discovery' ↦*□ disc }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Args)) (Val #c))
  {{ (sl : GoSlice), RET #sl; sl ↦* argTextsD c ps disc }}

end spec

end server
end etcd_dist
end EtcdGrove
end Perennial
