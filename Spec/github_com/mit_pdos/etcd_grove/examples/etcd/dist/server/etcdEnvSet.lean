/- Lean-first (no Rocq counterpart).

`server.etcdEnvSet()` (`examples/etcd/dist/server/etcdmain.go`; proposal, branch `p2-realmain`): whether the environment has an entry that starts with `ETCD_`,
from which etcd's `main` takes settings (`pkg/flags`) or with which it refuses to start. It reads the environment the process was launched with
(`os.Environ`), the one `os.Getenv` reads.
-/
module

public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainEnv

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

/-- **`etcdEnvSet()`**: when it returns `false`, no variable `ETCD_*` is set. -/
abbrev etcdEnvSet.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt],
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.etcdEnvSet)) (Val #()))
  {{ (b : Bool), RET #b; if b then iprop(True) else etcdEnvClean (hG := hG) }}

end spec

end server
end etcd_dist
end EtcdGrove
end Perennial
