/-
Proof of `Spec/go_uber_org/zap/SugaredLogger__Debugf.lean` over zap's code: `s.log(level, template, args, nil)`,
below `DPanicLevel`, over `log`'s spec.
-/
module

public import Spec.go_uber_org.zap.SugaredLogger__Debugf
public import Spec.go_uber_org.zap.SugaredLogger__log

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_uber_org.zap.Assumptions]

theorem zap.SugaredLogger.Debugf.wp_proof
    (wp_log : zap.SugaredLogger.log.spec (GF := GF) (hG := hG)) :
    zap.SugaredLogger.Debugf.spec (GF := GF) (hG := hG) := by
  intro s template args
  wp_start as #Hs
  wp_auto
  wp_apply (wp_log s (W8 (-1)) template args _ (by decide)) $$ []
  · iexact Hs
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
