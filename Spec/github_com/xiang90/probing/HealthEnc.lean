/-
The generated JSON encoder for a probe response. The server observes error presence
and passes the successful encoding to the response writer.
-/
module

public import GeneratedProof.github_com.xiang90.probing

@[expose] public section
noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.xiang90.probing.Assumptions]

/-- At the value passed to the JSON model, encoding either returns its own bytes with their
capacity or reports a non-nil error. The timestamp uses the location supplied by `time.Now`. -/
abbrev probing.Health.JSONModelMarshal.spec : Prop :=
  ∀ (h : github_com.xiang90.probing.Health) (l : Loc), h.Now'.loc' = l →
  {{ (globalAddr time.Local ↦□ l : IProp GF) }}
    (App (Val #(methods github_com.xiang90.probing.Health.ty go!"JSONModelMarshal" #h))
      (Val #(interface.mkOk github_com.xiang90.probing.Health.ty #h)))
  {{ (s : GoSlice) (err : GoInterface), RET (PairV #s #err);
      (⌜err = interface.nil⌝ ∗ ∃ bs : List w8, s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1)) ∨
      ⌜err ≠ interface.nil⌝ }}

end spec

end EtcdGrove
end Perennial
