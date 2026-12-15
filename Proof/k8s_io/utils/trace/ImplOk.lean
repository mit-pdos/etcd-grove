/-
**`k8s.io/utils/trace`'s names-only method over an `opaque` body** (etcd-grove#94 N9a, 2026-12-15; coordinator-E
7742304004, 7742572960). `(*Trace).LogIfLong`, whose axiom named the table entry, is goose `trusted`
(`Code/k8s_io/utils/trace.toml`): its body is the `opaque Trace.LogIfLong.impl`
(`TrustedCode/k8s_io/utils/trace.lean`), to which the package's `Assumptions` pin the entry
(`MethodUnfold (ptr Trace)`). `implSpec impl` is the spec with `impl` in place of the entry, the axiom
`implOk` is `implSpec Trace.LogIfLong.impl`, and `wp_proof` (`Trace__LogIfLong.lean`) is a theorem from it.
Witness: `ImplOkWitness.lean`.
-/
module

public import Spec.k8s_io.utils.trace.Trace__LogIfLong

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section stmts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.utils.trace.Assumptions]

/-- `trace.Trace.LogIfLong.spec` of the body `impl` in place of the table entry. -/
abbrev trace.Trace.LogIfLong.implSpec (impl : val) : Prop :=
  ∀ (t : Loc) (d : w64),
  {{ (⌜trace.fromNew t⌝ : IProp GF) }}
    (App (App (Val impl) (Val #t)) (Val #d))
  {{ RET #(); True }}

end stmts

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.utils.trace.Assumptions]

include sem in
/-- The trust boundary of `(*Trace).LogIfLong` (until etcd-grove#94 N9a the axiom `trace.Trace.LogIfLong.wp_proof`, over
the table entry); see its spec (`Spec/k8s_io/utils/trace/Trace__LogIfLong.lean`). -/
axiom trace.Trace.LogIfLong.implOk [_root_.Perennial.k8s_io.utils.trace.Assumptions] :
  trace.Trace.LogIfLong.implSpec (GF := GF) (hG := hG) k8s_io.utils.trace.Trace.LogIfLong.impl

end axioms

end EtcdGrove
end Perennial
