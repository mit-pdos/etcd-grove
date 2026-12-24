/-
`zapcore.Lock` (`zapcore/write_syncer.go`). p2-su-zap, 2026-12-24.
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

/-- `Lock(ws)` for a sink that is not already locked: a new `lockedWriteSyncer` around it, its mutex not
used yet. -/
abbrev zapcore.Lock.spec : Prop :=
  ∀ (w : GoInterfaceOk), w.ty ≠ go.GoType.PointerType zap.zapcore.lockedWriteSyncer.ty →
    {{ (True : IProp GF) }} (App (Val (@! zap.zapcore.Lock)) (Val #(GoInterface.ok w)))
    {{ (l : Loc), RET #(interface.mkOk (go.GoType.PointerType zap.zapcore.lockedWriteSyncer.ty) #l);
        l ↦ (zap.zapcore.lockedWriteSyncer.mk (zero_val _) (GoInterface.ok w)) }}

end spec

end EtcdGrove
end Perennial
