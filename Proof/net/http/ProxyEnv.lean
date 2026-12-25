/-
**No proxy variable is set in this process** (`noProxyEnv`): what net/http's and grpc's dials read a proxy
from. Moved out of `Boundary.lean`, text unchanged (#102, 2026-12-25), so that grpc's dial
(`Proof/google_golang_org/grpc/InvDial.lean`, `grpcDialDirect`) uses the same fact: grpc-go's delegating
resolver calls the same `http.ProxyFromEnvironment`. The environment is the one the process starts with: no
model writes it (`os.Setenv` has no translation, `GooseLang/Ext/Fs/Impl.lean`). Lean-first (no Rocq
counterpart).
-/
module

public import Perennial.Proof.ProofPrelude
public import GooseLang.Ext.Fs.World

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- The variables net/http's `ProxyFromEnvironment` reads a proxy from (`golang.org/x/net/http/httpproxy`'s
`FromEnvironment`: `HTTP_PROXY` or `http_proxy` for `http` URLs, `HTTPS_PROXY` or `https_proxy` for `https` ones;
`NO_PROXY` and `REQUEST_METHOD` only turn a proxy off). (#84 S3, 2026-12-04: a copy of `etcd_dist.proxyEnvKeys`,
`S5Interim.lean`, which the distributed line's next step retires.) -/
def proxyEnvKeys : List GoString :=
  [go!"HTTP_PROXY", go!"http_proxy", go!"HTTPS_PROXY", go!"https_proxy"]

/-- **This process uses no HTTP proxy** (persistent): each proxy variable is unset or empty in the process's
environment (the Linux extension's, `Fs.fsEnv k = ""`, which must be registered: `Fs.EnvIs`; #80; until 2026-12-25
`Fs.EnvAll`, true for free where it is not, #102). (#84 S3,
2026-12-04: as `etcd_dist.noProxyEnv`, `S5Interim.lean`.) -/
def noProxyEnv : IProp GF :=
  iprop(⌜Fs.EnvIs (L := hG.goose_localGS) (fun e => ∀ k ∈ proxyEnvKeys, e k = go!"")⌝)

/-- `noProxyEnv`'s fact, for any `hlc` (what a package's fact can say). -/
def NoProxyEnv {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] : Prop :=
  Fs.EnvIs (L := hG.goose_localGS) (fun e => ∀ k ∈ proxyEnvKeys, e k = go!"")

theorem noProxyEnv_pure : noProxyEnv (hG := hG) ⊢ ⌜NoProxyEnv (hG := hG)⌝ := .rfl

instance noProxyEnv_persistent : Persistent (noProxyEnv (hG := hG)) := by
  unfold noProxyEnv; infer_instance

end defs

end http
end EtcdGrove
end Perennial
