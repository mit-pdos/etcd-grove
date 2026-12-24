/-
`zap.open` (`writer.go`) of the one path `"stderr"`. p2-su-zap, 2026-12-24.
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

/-- `open([]string{"stderr"})`: the one sink `nopCloserSink{os.Stderr}`, and no error. -/
abbrev zap.open.specStderr : Prop :=
  ∀ (ps : GoSlice) (dq : DFrac),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ zap.sinksOk ∗ ps ↦*{dq} [go!"stderr"] }}
      (App (Val (@! zap.«open»)) (Val #ps))
    {{ (s : GoSlice) (close : GoFunc) (w : GoInterfaceOk), RET (PairV (PairV #s #close) #interface.nil);
        s ↦* [GoInterface.ok w] ∗ ⌜zap.stderrSink w⌝ ∗ ps ↦*{dq} [go!"stderr"] }}

end spec

end EtcdGrove
end Perennial
