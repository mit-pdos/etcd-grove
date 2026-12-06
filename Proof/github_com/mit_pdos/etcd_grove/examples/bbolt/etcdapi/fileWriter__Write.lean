/-
Lean-first (no Rocq counterpart).

The proof of `fileWriter.Write`: the call `w.f.Write(p)`, whose WP the caller supplies.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.fileWriter__Write

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

theorem fileWriter.Write.wp_proof : fileWriter.Write.spec (GF := GF) (hG := hG) := by
  intro w p Ψ
  wp_start as Hw
  wp_method_call
  wp_call
  try wp_auto
  wp_bind (App (Val _) (Val #p))
  wp_method_call
  iapply wp_wand $$ Hw
  iintro %v ⟨%n, %err, %hv, HΨ⟩
  subst hv
  try wp_auto
  iapply HΦ
  iexact HΨ

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
