/-
Lean-first (no Rocq counterpart).

The proof of `RunPrefix` (`Spec/.../dist/leasetiming/RunPrefix.lean`): `clampTTL(maxTTL) * 1e9` is `ltWait maxTTL`
(at most `9e18`, no overflow), then `RunSized`'s spec at `NKeys` keys.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.RunPrefix
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.RunSized
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.clampTTL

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

theorem RunPrefix.wp_proof
    (wp_clampTTL : clampTTL.spec (GF := GF) (hG := hG))
    (wp_RunSized : RunSized.spec (GF := GF) (hG := hG)) :
    RunPrefix.spec (GF := GF) (hG := hG) := by
  intro U libState Eapp P pfx nodes ns caches ops maxTTL hlaw hE hrb hlen hops hmul
  wp_start as Hpre
  (try wp_auto)
  wp_apply wp_clampTTL maxTTL as %m %Hm
  (try wp_auto)
  have hw : m * W64 1000000000 = ltWait maxTTL := by
    unfold ltWait
    rw [← Hm]
    word
  rw [hw]
  wp_apply wp_RunSized U libState Eapp P pfx (W64 3) (ltWait maxTTL) nodes ns caches ops maxTTL hlaw hE hrb
    (by decide) hlen hops hmul $$ [Hpre] as %sl %hs Hr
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
