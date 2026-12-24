/-
`fmt.Sprintf(text + "%q", ss)` of one `[]string`: some string; the slices are only read. Its one use is a flag's usage
text (`etcdmain.newConfig`). Not proved: Perennial's proof of the real `Sprintf` has no slice argument but `[]byte`
(`printValue`'s slice case, by reflection, has no spec: `notes/perennial-changes.md`), so `newConfig`'s proof takes this
spec as a hypothesis. Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Spec.fmt.ErrorfErrs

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
variable [package_sem : _root_.Perennial.fmt.Assumptions]

/-- See the file header. -/
abbrev fmt.SprintfStrs.spec : Prop :=
  ∀ (text : GoString) (args_sl sl : GoSlice) (ss : List GoString) (dq dqs : DFrac),
  W8 37 ∉ text →
  {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗
      args_sl ↦*{dq} [interface.ok (interface.mk (go.GoType.SliceType go.string) #sl)] ∗ sl ↦*{dqs} ss }}
    (App (App (Val (@! _root_.Perennial.fmt.Sprintf)) (Val #(text ++ go!"%q"))) (Val #args_sl))
  {{ (s : GoString), RET #s; True }}

end spec

end EtcdGrove
end Perennial
