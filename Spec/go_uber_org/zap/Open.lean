/-
`zap.Open` (`writer.go`) of the one path `"stderr"`. p2-su-zap, 2026-12-24.
-/
module

public import Spec.go_uber_org.zap.Registries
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
variable [package_sem : go_uber_org.zap.Assumptions]

/-- `Open("stderr")`: a new `lockedWriteSyncer`, its mutex not used yet, and no error. -/
abbrev zap.Open.specStderr : Prop :=
  ∀ (ps : GoSlice) (dq : DFrac),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ zap.sinksOk ∗ ps ↦*{dq} [go!"stderr"] }}
      (App (Val (@! zap.Open)) (Val #ps))
    {{ (l : Loc) (close : GoFunc) (v : zap.zapcore.lockedWriteSyncer),
        RET (PairV (PairV #(interface.mkOk (go.GoType.PointerType zap.zapcore.lockedWriteSyncer.ty) #l) #close) #interface.nil);
        l ↦ v ∗ ⌜v.Mutex' = zero_val _ ∧ ∃ w, v.ws' = GoInterface.ok w ∧ zap.stderrSink w⌝ ∗ ps ↦*{dq} [go!"stderr"] }}

end spec

end EtcdGrove
end Perennial
