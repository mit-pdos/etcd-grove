/- Lean-first (no Rocq counterpart).

`Seeded.RealCheck.wp_proof`: `Seeded.RealCheck` calls `realCheck` at the seeded store.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Seeded__RealCheck
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.realCheck

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode k8s_correctness
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Seeded)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

theorem Seeded.RealCheck.wp_proof (wp_realCheck : realCheck.spec (GF := GF) (hG := hG)) :
    Seeded.RealCheck.spec (GF := GF) (hG := hG) := by
  intro s g0 sl lops dur dq hlin hhist hok hrun hn hitems
  wp_start as ⟨#Hcc, Hs0, Hsl, #Hio⟩
  wp_auto
  wp_apply wp_realCheck s.st0' g0 sl lops dur dq hlin hhist hok hrun hn hitems $$ [Hs0 Hsl] as %r %Hr
  · iframe; iframe #
  iapply HΦ
  ipureintro; exact Hr

end proof

end k8s_etcd3
end EtcdGrove
end Perennial
