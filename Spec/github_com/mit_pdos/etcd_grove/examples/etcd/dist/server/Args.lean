/- Lean-first (no Rocq counterpart).

`server.Args(c)` (`examples/etcd/dist/server/etcdmain.go`, approved text of `p2-realmain` `3ea5e612447`): the command line with which etcd's own `main`
runs the member with configuration `c`: the program's name and the settings `mainArgs c ps` (`Proof/.../server/MainArgs.lean`), each as `--name=value`.

**Not provable of today's Go text** (mainarm, 2026-12-28): `mainArgs` passes the quota (`--quota-backend-bytes`, `MainArg.quota`, plan section 13), and
`Args` does not. The statement is the one for `Args` with that flag after `--snapshot-catchup-entries` (the text proposed in
`/shared/tmp/ps2/serve/mainarm/HANDOFF.md`); its proof is then the port of `p2-su-wrapper`'s (`c9ab6826e38`, written for the `mainArgs` without the quota).
Only members without a health address: with one, `Args` passes `--listen-metrics-urls`, which `Stage1.memberFlags` leaves out.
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

/-- **`Args(c)`** of a member without a health address: a fresh slice of `argTexts c ps`. The corruption check's period, and the retention when it is a period,
are not negative: `mainArgs` has the text of such a duration only. (The third period is passed only when it is positive.) -/
abbrev Args.spec : Prop :=
  ∀ (c : server.Config) (ps : List server.Peer),
  c.Health' = go!"" → 0 ≤ sint.Z c.CorruptCheckTime' → (c.CompactorMode' = go!"periodic" → 0 ≤ sint.Z c.Retention') →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗ c.Cluster' ↦*□ ps }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Args)) (Val #c))
  {{ (sl : GoSlice), RET #sl; sl ↦* argTexts c ps }}

end spec

end server
end etcd_dist
end EtcdGrove
end Perennial
