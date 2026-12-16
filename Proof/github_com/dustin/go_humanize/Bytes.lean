/-
The trust boundary: `go_humanize.Bytes` (`github.com/dustin/go-humanize` is names-only).

(etcd-grove#94 N8, 2026-12-15) The table entry is pinned by the package's `Assumptions` to an `opaque`
body (`TrustedCode/`, goose `trusted`): the axiom is `go_humanize.Bytes.implOk`, of that body, with the model witness
`go_humanize.Bytes.implOk_witness`, and `go_humanize.Bytes.wp_proof` is a theorem from it.
-/
module

public import Spec.github_com.dustin.go_humanize.Bytes

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.dustin.go_humanize.Assumptions]

/-- `go_humanize.Bytes.spec` (`Spec/github_com/dustin/go_humanize/Bytes.lean`) of a body `impl` in place of the table entry. -/
abbrev go_humanize.Bytes.implSpec (impl : val) : Prop :=
  ∀ (n : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.dustin.go_humanize }}
    (App (Val impl) (Val #n))
  {{ (str : GoString), RET #str; True }}

include sem in
/-- **Trust boundary**: `go_humanize.Bytes.spec` of the `opaque` body `github_com.dustin.go_humanize.Bytes.impl` (`TrustedCode/`, goose
`trusted`; etcd-grove#94 N8, 2026-12-15), to which the package's `Assumptions` pin the table entry. Until
then the axiom `go_humanize.Bytes.wp_proof` over the entry itself, which an instance could bind to another body. -/
axiom go_humanize.Bytes.implOk [_root_.Perennial.github_com.dustin.go_humanize.Assumptions] : go_humanize.Bytes.implSpec (GF := GF) (hG := hG) _root_.Perennial.github_com.dustin.go_humanize.Bytes.impl

/-- **A model of `github_com.dustin.go_humanize.Bytes.impl`**: the body that returns the empty string has `go_humanize.Bytes.implSpec`, in every
semantics instance, so interpreting the `opaque` as it turns `go_humanize.Bytes.implOk` into this theorem. -/
theorem go_humanize.Bytes.implOk_witness :
    go_humanize.Bytes.implSpec (GF := GF) (hG := hG)
      (λ: "n", #(go!"") : val) := by
  intro n
  wp_start
  iapply HΦ
  itrivial

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.dustin.go_humanize.Assumptions]

/-- `go_humanize.Bytes.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem go_humanize.Bytes.wp_proof : go_humanize.Bytes.spec (GF := GF) (hG := hG) := by
  unfold go_humanize.Bytes.spec
  simp only [func_unfold]
  exact go_humanize.Bytes.implOk

end link

end EtcdGrove
end Perennial
