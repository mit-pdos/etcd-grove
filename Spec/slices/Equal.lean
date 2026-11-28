/-
`slices.Equal(s1, s2)` of two string slices (names only in Perennial's translation; pr-nocrash/etcd-22328:
`clientv3.Client.SetEndpoints` compares the client's endpoints with the new ones). Lean-first.
-/
module

public import Perennial.GeneratedProof.slices

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace slices

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `slices.Equal(s1, s2)` of `[]string`s holding `xs1` and `xs2` (each read at any fraction): whether
they are equal, element by element. -/
abbrev Equal.spec : Prop :=
  ∀ (s1 s2 : GoSlice) (dq1 dq2 : DFrac) (xs1 xs2 : List GoString),
  {{ (s1 ↦*{dq1} xs1 ∗ s2 ↦*{dq2} xs2 : IProp GF) }}
    (App (App (Val #(functions _root_.Perennial.slices.Equal [go.GoType.SliceType go.string, go.string]))
      (Val #s1)) (Val #s2))
  {{ RET #(decide (xs1 = xs2)); s1 ↦*{dq1} xs1 ∗ s2 ↦*{dq2} xs2 }}

end spec

end slices
end EtcdGrove
end Perennial
