/- Lean-first (no Rocq counterpart).

`d.Node(n)`'s proof (`Spec/github_com/mit_pdos/etcd_grove/examples/k8s/dist/Deployment__Node.lean`), over
`NodeCount.spec`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.Deployment__Node
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.NodeCount

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.k8s

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : dist.Assumptions]

theorem Deployment.Node.wp_proof (hNC : NodeCount.spec (GF := GF) (hG := hG)) :
    Deployment.Node.spec (GF := GF) (hG := hG) := by
  intro v d n Hsw Hcw
  wp_start
  try wp_auto
  wp_if_destruct
  · iapply HΦ
    ipureintro
    simp only [Bool.false_eq_true, ↓reduceIte, Deployment.nodeOf]
    rw [ite_eq_left (by simpa using Hif)]
  wp_apply hNC
  try wp_auto
  wp_if_destruct
  · iapply HΦ
    ipureintro
    simp only [↓reduceIte, Deployment.nodeOf]
    rename_i h0
    have h0' : ¬ sint.Z n < 0 := by simpa using h0
    rw [← Hsw]
    simp only [h0', Hif, ↓reduceIte]
  wp_apply hNC
  try wp_auto
  wp_if_destruct
  · iapply HΦ
    ipureintro
    simp only [↓reduceIte, Deployment.nodeOf]
    rename_i h0 h1
    have h0' : ¬ sint.Z n < 0 := by simpa using h0
    rw [← Hsw, ← Hcw]
    simp only [h0', h1, Hif, ↓reduceIte]
  try wp_auto
  iapply HΦ
  ipureintro
  simp only [Bool.false_eq_true, ↓reduceIte, Deployment.nodeOf]
  rename_i h0 h1
  have h0' : ¬ sint.Z n < 0 := by simpa using h0
  rw [← Hsw, ← Hcw]
  simp only [h0', h1, Hif, ↓reduceIte]

end proof

end k8s_dist
end EtcdGrove
end Perennial
