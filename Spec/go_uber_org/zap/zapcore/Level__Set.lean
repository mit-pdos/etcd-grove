/-
`(*zapcore.Level).Set(s)`: any text is accepted or gives an error; it does not panic. Which level a text gives is left open.
-/
module

public import Proof.go_uber_org.zap.zapcore.Init

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_uber_org.zap.zapcore.Assumptions]

/-- See the file header. -/
abbrev zapcore.Level.Set.spec : Prop :=
  ∀ (l : Loc) (v : _root_.Perennial.go_uber_org.zap.zapcore.Level) (s : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.zapcore ∗ l ↦ v }}
    (App (Val (l @!! go.GoType.PointerType _root_.Perennial.go_uber_org.zap.zapcore.Level.ty @!! go!"Set")) (Val #s))
  {{ (err : GoInterface), RET #err; ∃ v' : _root_.Perennial.go_uber_org.zap.zapcore.Level, l ↦ v' }}

end spec

end EtcdGrove
end Perennial
