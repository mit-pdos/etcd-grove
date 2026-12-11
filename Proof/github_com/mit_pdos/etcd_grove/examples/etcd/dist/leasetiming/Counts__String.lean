/-
Lean-first (no Rocq counterpart).

The proof of `Counts.String` (`Spec/.../dist/leasetiming/Counts__String.lean`): ten `strconv.Itoa`s and concatenations.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Counts__String
public import Spec.strconv.Itoa

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]

theorem Counts.String.wp_proof (wp_Itoa : strconv.Itoa.spec (GF := GF) (hG := hG)) :
    Counts.String.spec (GF := GF) (hG := hG) := by
  intro n
  wp_start
  ihave #Psc : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  (try wp_auto)
  iterate 10 (wp_apply wp_Itoa as %_ %_; (try wp_auto))
  iapply HΦ
  itrivial

end proof

end leasetiming
end EtcdGrove
end Perennial
