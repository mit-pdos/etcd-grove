/-
zap's `(*SugaredLogger).log(lvl, template, fmtArgs, context)` (zap v1.28.0 `sugar.go:346-357`): below
`DPanicLevel` it returns at once when the base logger's core is not enabled at `lvl`, as at every level
below `ErrorLevel` (`zap.sugarOk`), without reading the template or the arguments (pinS boot, 2026-12-16,
etcd-grove#94). Lean-first.
-/
module

public import GeneratedProof.go_uber_org.zap
public import Spec.go_uber_org.zap.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_uber_org

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev zap.SugaredLogger.log.spec : Prop :=
  ∀ (s : Loc) (lvl : w8) (template : GoString) (fmtArgs context : GoSlice),
  sint.Z lvl < 2 →
  {{ zap.sugarOk (GF := GF) s }}
    (App (App (App (App (Val (s @!! go.GoType.PointerType zap.SugaredLogger.ty @!! go!"log")) (Val #lvl))
      (Val #template)) (Val #fmtArgs)) (Val #context))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
