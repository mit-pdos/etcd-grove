/- Lean-first (no Rocq counterpart).

`server.notifySocketSet()` (`examples/etcd/dist/server/etcdmain.go`; decided by zeldovich 2026-12-28): whether `NOTIFY_SOCKET` is set (nonempty),
the variable etcd's `main` notifies its readiness to (`daemon.SdNotify`, through `etcdmain.notifySystemd`). When it returns `false`, the process's
environment has it empty (`notifySocketClean`, from `os.Getenv`'s spec).
-/
module

public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainEnv
public import Perennial.Proof.internal.testlog.Base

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

/-- **`notifySocketSet()`**: when it returns `false`, `NOTIFY_SOCKET` reads empty. -/
abbrev notifySocketSet.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt],
  {{ isPkgInit (PROP := IProp GF) pkg_id.internal.testlog }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.notifySocketSet)) (Val #()))
  {{ (b : Bool), RET #b; if b then iprop(True) else notifySocketClean (hG := hG) }}

end spec

end server
end etcd_dist
end EtcdGrove
end Perennial
