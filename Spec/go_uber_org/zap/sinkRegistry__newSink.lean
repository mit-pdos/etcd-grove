/-
`zap.sinkRegistry.newSink` (`sink.go`) of `"stderr"`. p2-su-zap, 2026-12-24.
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

/-- `sr.newSink("stderr")` is `nopCloserSink{os.Stderr}`. -/
abbrev zap.sinkRegistry.newSink.specStderr : Prop :=
  ∀ (sr : Loc),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ zap.sinkRegistryOk sr }}
      (App (Val (sr @!! go.GoType.PointerType zap.sinkRegistry.ty @!! go!"newSink")) (Val #(go!"stderr")))
    {{ (s : GoInterfaceOk), RET (PairV #(GoInterface.ok s) #interface.nil); ⌜zap.stderrSink s⌝ }}

end spec

end EtcdGrove
end Perennial
