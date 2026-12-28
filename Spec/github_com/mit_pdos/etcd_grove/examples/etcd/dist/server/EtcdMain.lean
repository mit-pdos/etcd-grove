/- Lean-first (no Rocq counterpart).

`server.EtcdMain(c)` (`examples/etcd/dist/server/etcdmain.go`; proposal, branch `p2-realmain`): the member `c` run by etcd's own `main`. It returns without
starting anything when a check fails: a proxy variable, a variable `ETCD_*` or `NOTIFY_SOCKET` is set, or `c` is not in its own cluster. Otherwise it calls
`etcdmain.Main(Args(c))`, which does not return.
-/
module

public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server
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

/-- **`EtcdMain(c)`** of a member whose cluster is the slice of `ps`. `Q` is what etcd's `main` needs beyond what the wrapper
gives it; the proof says how it is used (`mainRuns`, `MainEnv.lean`). The premises on the durations are `Args.spec`'s; `c` has no
discovery service (`mainRuns`' command line is `argTexts`). -/
abbrev EtcdMain.spec (Q : IProp GF) (c : server.Config) (ps : List server.Peer) : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt],
  0 ≤ sint.Z c.CorruptCheckTime' → (c.CompactorMode' = go!"periodic" → 0 ≤ sint.Z c.Retention') → c.Discovery' = slice.nil →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗ c.Cluster' ↦*□ ps ∗ Q }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.EtcdMain)) (Val #c))
  {{ RET #(); True }}

end spec

end server
end etcd_dist
end EtcdGrove
end Perennial
