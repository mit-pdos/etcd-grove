/-
**go-cmp's `cmp.Diff` over an `opaque` body** (etcd-grove#94 N10, 2026-12-15; coordinator-E's batch plan
7742304004 and option (a) 7742572960). `Diff`, names-only, whose axiom named the table entry
(`Diff.lean`), is goose `trusted` (`Code/github_com/google/go_cmp/cmp.toml`): its body is an `opaque
Diff.impl` (`TrustedCode/github_com/google/go_cmp/cmp.lean`), the same in every semantics instance, to
which the package's `Assumptions` pin the entry (`FuncUnfold`). `cmp.Diff.implSpec_eventRefs impl` is
`cmp.Diff.spec_eventRefs` with the body `impl` in place of the entry, the axiom
`cmp.Diff.implOk_eventRefs` is it for `Diff.impl` (the argument: the spec's file header), and
`Diff.lean`'s `cmp.Diff.wp_proof_eventRefs` is a theorem from it. No witness yet
(`notes/axiom-review/pinN10-unreached.md`).
-/
module

public import Spec.github_com.google.go_cmp.cmp.Diff

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section stmts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `cmp.Diff.spec_eventRefs` of the body `impl` in place of the table entry (etcd-grove#94 N10). -/
abbrev cmp.Diff.implSpec_eventRefs (impl : val) : Prop :=
  ∀ (s1 s2 : GoSlice)
    (xs1 xs2 : List github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.correctness.eventReference)
    (dq1 dq2 : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.google.go_cmp.cmp ∗
      s1 ↦*{dq1} xs1 ∗ s2 ↦*{dq2} xs2 }}
    (App (App (App (Val impl)
      (Val #(interface.mkOk (go.GoType.SliceType
        github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.correctness.eventReference.ty) #s1)))
      (Val #(interface.mkOk (go.GoType.SliceType
        github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.correctness.eventReference.ty) #s2)))
      (Val #slice.nil))
  {{ (d : GoString), RET #d;
      ⌜d = go!"" ↔ ((s1 = slice.nil ↔ s2 = slice.nil) ∧ xs1 = xs2)⌝ ∗
      s1 ↦*{dq1} xs1 ∗ s2 ↦*{dq2} xs2 }}

end stmts

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **Trust-boundary axiom** (until etcd-grove#94 N10 the axiom `cmp.Diff.wp_proof_eventRefs`, over the
table entry): go-cmp's `cmp.Diff` with no options on two `[]eventReference` returns `""` iff they have the
same nil-ness and equal elements; why that is true of Go is in the spec's file header, with its Go tests. -/
axiom cmp.Diff.implOk_eventRefs [_root_.Perennial.github_com.google.go_cmp.cmp.Assumptions] :
  cmp.Diff.implSpec_eventRefs (GF := GF) (hG := hG) _root_.Perennial.github_com.google.go_cmp.cmp.Diff.impl

end axioms

end EtcdGrove
end Perennial
