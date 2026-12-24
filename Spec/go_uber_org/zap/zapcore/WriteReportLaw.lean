/-
`CheckedEntry.Write`'s report of a core's write error (p2-su-zap, 2026-12-24): PROTOTYPE hypothesis of its proof,
not proved yet (it prints a `time.Time` with `%v`: `time.Time.String`, untranslated in Perennial).
-/
module

public import Spec.go_uber_org.zap.zapcore.CoreWrites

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
variable [package_sem : go_uber_org.zap.zapcore.Assumptions]

/-- `fmt.Fprintf(ce.ErrorOutput, "%v write error: %v\\n", ce.Time, err)` returns. -/
abbrev zapcore.writeReport.law : Prop :=
  ∀ (e err : GoInterface) (t : time.Time) (sl : GoSlice),
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ zapcore.errSinkOk e ∗ fmtErrorOkOrNil err ∗
        sl ↦* [interface.mkOk time.Time.ty #t, err] }}
      (App (App (App (Val (@! fmt.Fprintf)) (Val #e)) (Val #go!"%v write error: %v\n")) (Val #sl))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err); True }}

end proof

end EtcdGrove
end Perennial
