/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/aaErr.lean`: the timeout context with no
outgoing metadata (`client.wp_WithTimeout_bgMd`), the caller's `f`, the cancel. Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaErr
public import Perennial.Spec.context.Background
public import Spec.context.WithTimeoutBackgroundMd
public import Spec.context.ErrAny
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

theorem aaErr.wp_proof
    (hWT : context.WithTimeoutBackgroundMd.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG)) :
    aaErr.spec (GF := GF) (hG := hG) := by
  intro _ _ _ f R Ψ hAs
  wp_start as ⟨Hlt, HR, #Hf⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  wp_auto
  wp_apply context.wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bgMd hWT wp_ErrAny hAs _) $$ []
    as %cctx %cd %cancel ⟨#Hcancel, #Hok, #Hce, -, #Hnone, -⟩
  (try wp_auto)
  ihave #Hf' := Hf $$ %cctx %cd
  wp_apply Hf' $$ [$Hlt $HR] as %err ⟨Hlt, HΦ'⟩
  · iframe #
  (try wp_auto)
  wp_apply Hcancel
  (try wp_auto)
  iapply HΦ
  iframe Hlt HΦ'

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
