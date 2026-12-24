/- Lean-first (no Rocq counterpart).

`server.proxyEnvSet()` (`examples/etcd/dist/server`): whether one of the four proxy variables net/http reads
is nonempty; when it returns `false`, the process has none set (net/http's `http.noProxyEnv`, from
`os.Getenv`'s spec: the value read is the process's environment's, the Linux extension's `Fs.fsEnv`). It takes
`internal/testlog`'s `isPkgInit`, as `os.Getenv` does (env80, 2026-12-02). As `os.Getenv`'s (#80), it holds for
every registration of the Linux extension (whose operation `Getenv` is).
-/
module

public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.S5Interim
public import Perennial.Proof.internal.testlog.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]

/-- See the file header. -/
abbrev proxyEnvSet.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt],
  {{ isPkgInit (PROP := IProp GF) pkg_id.internal.testlog }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.proxyEnvSet)) (Val #()))
  {{ (b : Bool), RET #b; if b then iprop(True) else http.noProxyEnv (hG := hG) }}

end spec

end server
end etcd_dist
end EtcdGrove
end Perennial

end
