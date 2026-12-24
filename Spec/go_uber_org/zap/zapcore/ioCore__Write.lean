/-
`(*zapcore.ioCore).Write` as the core contract asks for it (p2-su-zap, 2026-12-24). Not proved: the function is names-only.
-/
module

public import Spec.go_uber_org.zap.zapcore.CoreOk
public import Proof.go_uber_org.zap.PkgInit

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
variable [package_sem : go_uber_org.zap.zapcore.Assumptions]

/-- `(*ioCore).Write` as the contract asks for it: whatever the entry and the fields, it returns nil or an
error `fmt` can print. -/
abbrev zapcore.ioCore.Write.spec : Prop :=
  ∀ (c : Loc) (ent : zap.zapcore.Entry) (fields : GoSlice),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.zapcore ∗ ⌜c ≠ null⌝ }}
      (App (App (Val (c @!! go.GoType.PointerType zap.zapcore.ioCore.ty @!! go!"Write")) (Val #ent)) (Val #fields))
    {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err }}

end spec

end EtcdGrove
end Perennial
