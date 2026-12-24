/-
`(*http.Transport).RegisterProtocol` (see its spec), over `registerProtocol`'s: its error is `nil`, so no panic.
-/
module

public import Spec.net.http.Transport__RegisterProtocol
public import Spec.net.http.Transport__registerProtocol_

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.net.http.Assumptions]

theorem http.Transport.RegisterProtocol.wp_proof
    (wp_reg : http.Transport.registerProtocol.spec (GF := GF) (hG := hG)) :
    http.Transport.RegisterProtocol.spec (GF := GF) (hG := hG) := by
  intro t scheme rt v M Hh2 Hh3 HM
  wp_start as Hpre
  try wp_auto
  wp_apply wp_reg t scheme rt v M Hh2 Hh3 HM $$ [$Hpre $Hpkg] as %m Hpost
  try wp_auto
  iapply HΦ
  iexact Hpost

end proof

end EtcdGrove
end Perennial
