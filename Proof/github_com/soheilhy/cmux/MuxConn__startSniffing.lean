/-
The proof of `(*MuxConn).startSniffing`.
-/
module

public import Spec.github_com.soheilhy.cmux.MuxConn__startSniffing
public import Spec.github_com.soheilhy.cmux.bufferedReader__reset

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

theorem cmux.MuxConn.startSniffing.wp_proof
    (hReset : cmux.bufferedReader.reset.spec (GF := GF) (hG := hG)) :
    cmux.MuxConn.startSniffing.spec (GF := GF) (hG := hG) := by
  intro mc Rd
  wp_start as H
  wp_auto
  wp_apply hReset _ Rd true $$ [$H] as H
  iapply HΦ $$ H

end proof

end EtcdGrove
end Perennial
