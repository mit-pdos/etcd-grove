/- Lean-first (no Rocq counterpart).

`server.Args(c)` (`examples/etcd/dist/server/etcdmain.go`; proposal, branch `p2-realmain`): the command line with which etcd's own `main` runs the member with
configuration `c`: the program's name and the settings `mainArgs c ps` (`Proof/.../server/MainArgs.lean`), each as `--name=value`.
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

/-- **The case with a health address, not proved**: whether `Args` passes it as `--listen-metrics-urls`, as it does now, is not decided. If it does, this holds
of the same `argTexts`; if it does not, this statement goes, and `Args.spec` holds of `{ c with Health' := "" }` for every `c`. -/
abbrev Args.specHealth : Prop :=
  ∀ (c : server.Config) (ps : List server.Peer),
  c.Health' ≠ go!"" → 0 ≤ sint.Z c.CorruptCheckTime' → (c.CompactorMode' = go!"periodic" → 0 ≤ sint.Z c.Retention') →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗ c.Cluster' ↦*□ ps }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Args)) (Val #c))
  {{ (sl : GoSlice), RET #sl; sl ↦* argTexts c ps }}

end spec

end server
end etcd_dist
end EtcdGrove
end Perennial
