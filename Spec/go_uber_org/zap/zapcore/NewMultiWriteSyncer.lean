/-
`zapcore.NewMultiWriteSyncer` (`zapcore/write_syncer.go`) of one sink. p2-su-zap, 2026-12-24.
-/
module

public import Proof.go_uber_org.zap.PkgInit

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_uber_org

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_uber_org.zap.zapcore.Assumptions]

/-- `NewMultiWriteSyncer(w)` is `w`. -/
abbrev zapcore.NewMultiWriteSyncer.specOne : Prop :=
  ∀ (s : GoSlice) (w : GoInterface),
    {{ (s ↦* [w] : IProp GF) }} (App (Val (@! zap.zapcore.NewMultiWriteSyncer)) (Val #s))
    {{ RET #w; s ↦* [w] }}

end spec

end EtcdGrove
end Perennial
