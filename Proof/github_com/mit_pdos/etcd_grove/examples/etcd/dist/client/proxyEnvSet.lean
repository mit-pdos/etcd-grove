/- `proxyEnvSet()` (`examples/etcd/dist/client/health.go`): `server.proxyEnvSet`'s code, and its proof: when it returns
`false`, the process has no proxy variable set (`noProxyEnv`, `S5Interim.lean`). Lean-first. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.proxyEnvSet
public import Spec.os.Getenv

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode
open etcd_dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

theorem proxyEnvSet.wp_proof (wp_Getenv : os.Getenv.spec (GF := GF) (hG := hG)) :
    proxyEnvSet.spec (GF := GF) (hG := hG) := by
  intro _ _ _
  wp_start
  (try wp_auto)
  wp_apply wp_Getenv $$ [$Hpkg]
  (try wp_auto)
  by_cases h1 : Fs.fsEnv (L := hG.goose_localGS) go!"HTTP_PROXY" = go!""
  rotate_left
  · rw [decide_eq_false h1]
    (try wp_auto)
    iapply HΦ; (try simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]); itrivial
  rw [decide_eq_true h1]
  (try wp_auto)
  wp_apply wp_Getenv $$ [$Hpkg]
  (try wp_auto)
  by_cases h2 : Fs.fsEnv (L := hG.goose_localGS) go!"http_proxy" = go!""
  rotate_left
  · rw [decide_eq_false h2]
    (try wp_auto)
    iapply HΦ; (try simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]); itrivial
  rw [decide_eq_true h2]
  (try wp_auto)
  wp_apply wp_Getenv $$ [$Hpkg]
  (try wp_auto)
  by_cases h3 : Fs.fsEnv (L := hG.goose_localGS) go!"HTTPS_PROXY" = go!""
  rotate_left
  · rw [decide_eq_false h3]
    (try wp_auto)
    iapply HΦ; (try simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]); itrivial
  rw [decide_eq_true h3]
  (try wp_auto)
  wp_apply wp_Getenv $$ [$Hpkg]
  (try wp_auto)
  by_cases h4 : Fs.fsEnv (L := hG.goose_localGS) go!"https_proxy" = go!""
  rotate_left
  · rw [decide_eq_false h4]
    (try wp_auto)
    iapply HΦ; (try simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]); itrivial
  rw [decide_eq_true h4]
  (try wp_auto)
  iapply HΦ
  try simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  iunfold http.noProxyEnv
  ipureintro
  apply Fs.envAll_of
  intro k hk
  simp only [http.proxyEnvKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> assumption

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
