/-
The trust boundary: `time.Time.Format` (names-only in Perennial; see `Spec/time/Time__Format.lean`).
**Pending the user's review** (WAL leaf specs, 2026-11-13).

(etcd-grove#94 pinP, 2026-12-16) The axiom is `time.Time.Format.implOk`, of Perennial's `opaque` body
`time.Time.Format.impl`, with the witness `time.Time.Format.implOk_witness`; `time.Time.Format.wp_proof` is
a theorem from it.
-/
module

public import Spec.time.Time__Format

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

/-- `time.Time.Format.spec` (`Spec/time/Time__Format.lean`) of a body `impl` in place of the method table
entry (applied to the receiver, as `MethodUnfold` gives it). -/
abbrev time.Time.Format.implSpec (impl : val) : Prop :=
  ∀ (t : time.Time) (layout : GoString),
  {{ (True : IProp GF) }}
    (App (App (Val impl) (Val #t)) (Val #layout))
  {{ (s : GoString), RET #s; True }}

include sem in
/-- **Trust boundary**: Go's `Time.Format` returns some string (the spec's file header).

(etcd-grove#94 pinP, 2026-12-16) Stated of the `opaque` body `time.Time.Format.impl` (Perennial's
`TrustedCode/time.lean`, goose `trusted`), to which `time`'s `Assumptions` pin the method table entry
(`Time.TypeAssumptions.Format_unfold`); until then the axiom `time.Time.Format.wp_proof` over the entry
itself, which an instance could bind to another body. -/
axiom time.Time.Format.implOk [_root_.Perennial.time.Assumptions] :
  time.Time.Format.implSpec (GF := GF) (hG := hG) _root_.Perennial.time.Time.Format.impl

/-- **A model of `time.Time.Format.impl`**: the body that returns the empty string has
`time.Time.Format.implSpec`, in every semantics instance, so interpreting the `opaque` as it turns
`time.Time.Format.implOk` into this theorem (and `time.Time.Format.implOkBroken`, the same model:
`Time__FormatBroken.lean`). -/
theorem time.Time.Format.implOk_witness :
    time.Time.Format.implSpec (GF := GF) (hG := hG) (λ: "t", λ: "layout", #(go!"") : val) := by
  intro t layout
  wp_start
  try wp_auto
  iapply HΦ
  itrivial

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- `time.Time.Format.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem time.Time.Format.wp_proof : time.Time.Format.spec (GF := GF) (hG := hG) := by
  intro t layout
  wp_start
  wp_apply (time.Time.Format.implOk t layout)
  iexact HΦ

end link

end EtcdGrove
end Perennial
