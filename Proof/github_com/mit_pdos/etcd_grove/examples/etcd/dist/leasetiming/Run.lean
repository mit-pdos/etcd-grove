/-
Lean-first (no Rocq counterpart).

The proof of `Run` (`Spec/.../dist/leasetiming/Run.lean`): `RunPrefix`'s spec at `Prefix`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Run
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.RunPrefix

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming
open github_com.mit_pdos.etcd_grove.examples.lib.remote github_com.mit_pdos.etcd_grove.examples.lib
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

theorem Run.wp_proof
    (wp_RunPrefix : RunPrefix.spec (GF := GF) (hG := hG)) :
    Run.spec (GF := GF) (hG := hG) := by
  intro U libState Eapp P nodes ns caches ops maxTTL hlaw hE hrb hlen hops hmul
  wp_start as Hpre
  (try wp_auto)
  wp_apply wp_RunPrefix U libState Eapp P go!"lt/" nodes ns caches ops maxTTL hlaw hE hrb hlen hops hmul
    $$ [Hpre] as %sl %hs Hr
  · iframe
  (try wp_auto)
  icases Hr with ⟨#Hs, #Hio, %Hl⟩
  iapply HΦ
  iframe Hs
  iframe Hio
  ipureintro
  exact Hl

end proof

end leasetiming
end EtcdGrove
end Perennial
