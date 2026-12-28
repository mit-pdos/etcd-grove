/- `proxyEnvSet()` (`quepaxanet.go`; #102, 2026-12-25): `examples/etcd/dist/server`'s `proxyEnvSet`, copied, and its
spec: when it returns `false`, the process has no proxy variable set (`http.noProxyEnv`), so its gRPC dials are direct
(`grpcDialDirect`). Lean-first. -/
module

public import QuePaxa.GeneratedProof.raxos.examples.quepaxanet
public import Proof.net.http.ProxyEnv
public import Perennial.Proof.internal.testlog.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace raxos.examples.quepaxanet

open Iris Iris.BI
open EtcdGrove

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.examples.quepaxanet.Assumptions]

/-- See the file header. -/
abbrev proxyEnvSet.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt],
  {{ isPkgInit (PROP := IProp GF) pkg_id.internal.testlog }}
    (App (Val (@! raxos.examples.quepaxanet.proxyEnvSet)) (Val #()))
  {{ (b : Bool), RET #b; if b then iprop(True) else http.noProxyEnv (hG := hG) }}

end spec

end raxos.examples.quepaxanet
end Perennial

end
