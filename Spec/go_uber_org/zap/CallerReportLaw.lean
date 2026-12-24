/-
`Logger.check`'s report that it found no caller (p2-su-zap, 2026-12-24). Not proved: `fmt` formats a `time.Time` with
`%v` (notes/perennial-changes.md).
-/
module

public import Spec.go_uber_org.zap.Defs
public import Proof.go_uber_org.zap.PkgInit

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_uber_org

section law
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_uber_org.zap.Assumptions]

/-- `check`'s report that no caller was found (`fmt.Fprintf(log.errorOutput, ..., ent.Time.UTC())`) returns. -/
abbrev zap.callerReport.law : Prop :=
  ∀ (e : GoInterface) (t : time.Time) (sl : GoSlice),
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ zapcore.errSinkOk e ∗
        sl ↦* [interface.mkOk time.Time.ty #t] }}
      (App (App (App (Val (@! fmt.Fprintf)) (Val #e))
        (Val #go!"%v Logger.check error: failed to get caller\n")) (Val #sl))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err); True }}

end law

end EtcdGrove
end Perennial
