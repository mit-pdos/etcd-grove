/-
`writeAsCSV(vals)`: the values as one CSV record. Which text, the spec does not say: `StringSliceVar` only keeps it, to print a flag's
default. Scope (`csv.fits`): at most one value, whose text fits in the writer's buffer; etcd's flags have no longer defaults.
Lean-first (real start-up, 2026-12-25; no Rocq counterpart).
-/
module

public import Proof.github_com.spf13.pflag.Defs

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
variable [package_sem : _root_.Perennial.github_com.spf13.pflag.Assumptions]

/-- See the file header. -/
abbrev pflag.writeAsCSV.spec : Prop :=
  ∀ (sl : GoSlice) (vs : List GoString) (dq : DFrac) (hv : csv.fits vs 4096),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.spf13.pflag ∗ sl ↦*{dq} vs }}
    (App (Val (@! _root_.Perennial.github_com.spf13.pflag.writeAsCSV)) (Val #sl))
  {{ (s : GoString), RET (PairV #s #interface.nil); sl ↦*{dq} vs }}

end spec

end EtcdGrove
end Perennial
