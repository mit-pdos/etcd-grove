/- The proof of `proxyEnvSet` (`QuePaxa/Spec/raxos/examples/quepaxanet/proxyEnvSet.lean`), as `examples/etcd/dist/client`'s
(#102, 2026-12-25). Lean-first. -/
module

public import QuePaxa.Spec.raxos.examples.quepaxanet.proxyEnvSet
public import Spec.os.Getenv

@[expose] public section

noncomputable section

namespace Perennial
namespace raxos.examples.quepaxanet

open Iris Iris.BI Iris.ProofMode
open EtcdGrove

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.examples.quepaxanet.Assumptions]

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

end raxos.examples.quepaxanet
end Perennial
