/- `proxyEnvSet()` (`examples/etcd/dist/client/health.go`): `server.proxyEnvSet`'s code, and its spec: when it returns
`false`, the process has no proxy variable set (net/http's `http.noProxyEnv`). Lean-first. -/
module

public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.S5Interim
public import Perennial.Proof.internal.testlog.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI
open etcd_dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- See the file header. -/
abbrev proxyEnvSet.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt],
  {{ isPkgInit (PROP := IProp GF) pkg_id.internal.testlog }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.proxyEnvSet)) (Val #()))
  {{ (b : Bool), RET #b; if b then iprop(True) else http.noProxyEnv (hG := hG) }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial

end
