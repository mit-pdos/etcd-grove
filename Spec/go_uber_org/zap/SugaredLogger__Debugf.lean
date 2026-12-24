/-
zap's `(*SugaredLogger).Debugf(template, args...)` (zap v1.28.0 `sugar.go:197`: `s.log(DebugLevel, template, args,
nil)`): of a sugared logger that writes nothing below `ErrorLevel` (`zap.sugarOk`), it returns at once (pinS boot,
2026-12-16, etcd-grove#94; the formatting methods of etcd's raft logger and bbolt logger forward to it).
Lean-first.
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
abbrev zap.SugaredLogger.Debugf.spec : Prop :=
  ∀ (s : Loc) (template : GoString) (args : GoSlice),
  {{ zap.sugarOk (GF := GF) s }}
    (App (App (Val (s @!! go.GoType.PointerType zap.SugaredLogger.ty @!! go!"Debugf")) (Val #template))
      (Val #args))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
