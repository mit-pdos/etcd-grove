/-
The trust boundary of `strings.ToLower` (see its spec).

(etcd-grove#94 pinP, 2026-12-16) The table entry is pinned by `strings`' `Assumptions` (`ToLower_unfold`) to
Perennial's `opaque` body `strings.ToLower.impl` (goose `trusted`, `Perennial/TrustedCode/strings.lean`): the
axiom is `strings.ToLower.implOk`, of that body, and `strings.ToLower.wp_proof` is a theorem from it. No
witness: a model must compute `strings.lowersTo` (a closed lowering loop over the string's bytes, the
spellings `İ` and the Kelvin sign included), a shared model of `ToLower` not written yet (option (a),
`notes/axiom-review/pinP-e1.md`).
-/
module

public import Spec.strings.ToLower

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `strings.ToLower.spec` (`Spec/strings/ToLower.lean`) of a body `impl` in place of the table entry. -/
abbrev strings.ToLower.implSpec (impl : val) : Prop :=
  ∀ (s : GoString),
  {{ (True : IProp GF) }}
    (App (Val impl) (Val #s))
  {{ (r : GoString), RET #r;
      ⌜∀ w : GoString, strings.lowerWord w → (r = w ↔ strings.lowersTo s w = true)⌝ }}

include sem in
/-- **Trust-boundary assumption** (an axiom, not a proof): Go's `strings.ToLower` returns some
string and never panics, and when that string is a lower-case ASCII word `w`, `s` lower-cases to it
(`strings.lowersTo`); why that is true of Go is in the spec's file header.

(etcd-grove#94 pinP, 2026-12-16) Stated of the `opaque` body `strings.ToLower.impl` (Perennial's
`TrustedCode/strings.lean`, goose `trusted`), to which `strings`' `Assumptions` pin the table entry; until
then the axiom `strings.ToLower.wp_proof` over the entry itself, which an instance could bind to another
body. -/
axiom strings.ToLower.implOk [_root_.Perennial.strings.Assumptions] :
  strings.ToLower.implSpec (GF := GF) (hG := hG) _root_.Perennial.strings.ToLower.impl

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.strings.Assumptions]

/-- `strings.ToLower.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem strings.ToLower.wp_proof : strings.ToLower.spec (GF := GF) (hG := hG) := by
  unfold strings.ToLower.spec
  simp only [func_unfold]
  exact strings.ToLower.implOk

end link

end EtcdGrove
end Perennial
