/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/server/notifySocketSet.lean`: one `os.Getenv`, whose value is the environment's
(`Fs.fsEnv`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.notifySocketSet
public import Spec.os.Getenv

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]

theorem notifySocketSet.wp_proof (wp_Getenv : os.Getenv.spec (GF := GF) (hG := hG)) :
    notifySocketSet.spec (GF := GF) (hG := hG) := by
  intro _ _ _
  wp_start
  (try wp_auto)
  wp_apply wp_Getenv $$ [$Hpkg]
  (try wp_auto)
  by_cases h1 : Fs.fsEnv (L := hG.goose_localGS) go!"NOTIFY_SOCKET" = go!""
  · rw [decide_eq_true h1]
    (try wp_auto)
    iapply HΦ
    try simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    iunfold notifySocketClean
    ipureintro
    exact Fs.envIs_of h1
  · rw [decide_eq_false h1]
    (try wp_auto)
    iapply HΦ; (try simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]); itrivial

end proof

end server
end etcd_dist
end EtcdGrove
end Perennial
