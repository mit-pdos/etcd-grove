/-
The proof of `(*cMux).Close`.
-/
module

public import Spec.github_com.soheilhy.cmux.cMux__Close
public import Spec.github_com.soheilhy.cmux.cMux__closeDoneChans

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net github_com.soheilhy

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.soheilhy.cmux.Assumptions]
variable [π : NetProtoGS]

theorem cmux.cMux.Close.wp_proof
    (hClose : cmux.cMux.closeDoneChans.spec (GF := GF) (hG := hG)) :
    cmux.cMux.Close.spec (GF := GF) (hG := hG) := by
  intro m
  wp_start as #Hm
  wp_auto
  wp_apply hClose m $$ [$Hm]
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
