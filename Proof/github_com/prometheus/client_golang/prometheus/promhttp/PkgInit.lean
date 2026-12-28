/-
client_golang's `promhttp`: its package fact is `True` (`pickDelegator`, which its initializer fills, is read only by handlers that are not translated).
Lean-first (real start-up, 2026-12-26). Its `wp_initialize'`: `Init.lean`, generated.
-/
module

public import GeneratedProof.github_com.prometheus.client_golang.prometheus.promhttp
public import Proof.github_com.prometheus.client_golang.prometheus.PkgInit
public import Proof.net.http.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace github_com.prometheus.client_golang.prometheus.promhttp

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus.promhttp :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst [EtcdGrove.prometheus.PromRegGS GF] :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus.promhttp :=
  build_get_is_pkg_init_wf

end init

end github_com.prometheus.client_golang.prometheus.promhttp
end Perennial
