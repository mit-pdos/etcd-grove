/-
The proof of `(*MuxConn).Read`.
-/
module

public import Spec.github_com.soheilhy.cmux.MuxConn__Read
public import Spec.github_com.soheilhy.cmux.bufferedReader__Read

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

theorem cmux.MuxConn.Read.wp_proof
    (hRead : cmux.bufferedReader.Read.spec (GF := GF) (hG := hG)) :
    cmux.MuxConn.Read.spec (GF := GF) (hG := hG) := by
  intro mc ii S Rd sn k e R p xs
  wp_start as ⟨#Hmc, #HR, %hpos, HS, H, Hp⟩
  iunfold cmux.isMuxConn at Hmc
  icases Hmc with ⟨-, #Hsrc⟩
  wp_auto
  wp_apply hRead _ ii S Rd sn k e R p xs $$ [HS H Hp] as %n %err H
  · iframe Hsrc HR HS H Hp
    ipureintro; exact hpos
  iapply HΦ $$ H

end proof

end EtcdGrove
end Perennial
