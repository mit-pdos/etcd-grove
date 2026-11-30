/- Lean-first (no Rocq counterpart).
The proof of `EncStoreOut` (`Spec/.../k8s/dist/EncStoreOut.lean`): `compacted` by the given triple, then
`encOutput`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.EncStoreOut
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.encOutput

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc
open k8s k8s_etcd3
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [enc_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Assumptions]


theorem EncStoreOut.wp_proof
    (wp_encOutput : encOutput.spec (GF := GF) (hG := hG)) :
    EncStoreOut.spec (GF := GF) (hG := hG) := by
  intro _ y c
  wp_start as #Hc
  wp_auto
  wp_apply Hc
  try wp_auto
  wp_apply wp_encOutput ⟨y, c⟩ as %b Hb
  try wp_auto
  iapply HΦ
  iexact Hb

end proof

end k8s_dist
end EtcdGrove
end Perennial
