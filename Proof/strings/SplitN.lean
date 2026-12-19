/-
Proof of `Spec/strings/SplitN.lean`: a trust-boundary axiom (item 5, client construction). Lean-first (no
Rocq counterpart).

(etcd-grove#94 pinP, 2026-12-16) The table entry is pinned by `strings`' `Assumptions` (`SplitN_unfold`) to
Perennial's `opaque` body `strings.SplitN.impl` (goose `trusted`, `Perennial/TrustedCode/strings.lean`): the
axiom is `strings.SplitN.implOk`, of that body, with the model witness `strings.SplitN.implOk_witness`, and
`strings.SplitN.wp_proof` is a theorem from it.
-/
module

public import Spec.strings.SplitN

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `strings.SplitN.spec` (`Spec/strings/SplitN.lean`) of a body `impl` in place of the table entry. -/
abbrev strings.SplitN.implSpec (impl : val) : Prop :=
  ∀ (s sep : GoString) (n : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.strings }}
    (App (App (App (Val impl) (Val #s)) (Val #sep)) (Val #n))
  {{ (sl : GoSlice), RET #sl; ∃ xs : List GoString, sl ↦* xs ∗
      ⌜n = W64 2 → sep ≠ [] → ¬ (sep <:+: s) → xs.length < 2⌝ }}

include sem in
/-- **Trust boundary** (item 5): `strings.SplitN` returns a fresh slice (`genSplit`: `make`), or
`nil` for `n == 0`; it does not panic (go1.27.3 `strings/strings.go`, `SplitN` and `genSplit`).
With n = 2 and a nonempty separator absent from s, the loop either has zero iterations
or breaks at the first Index. Only the remainder is returned (#98).

(etcd-grove#94 pinP, 2026-12-16) Stated of the `opaque` body `strings.SplitN.impl` (Perennial's
`TrustedCode/strings.lean`, goose `trusted`), to which `strings`' `Assumptions` pin the table entry; until
then the axiom `strings.SplitN.wp_proof` over the entry itself, which an instance could bind to another
body. -/
axiom strings.SplitN.implOk [_root_.Perennial.strings.Assumptions] :
  strings.SplitN.implSpec (GF := GF) (hG := hG) _root_.Perennial.strings.SplitN.impl

/-- **A model of `strings.SplitN.impl`**: the body that returns the `nil` slice (what Go's `SplitN`
returns for `n == 0`, `strings.go`: `if n == 0 { return nil }`) has `strings.SplitN.implSpec`, in every
semantics instance, so interpreting the `opaque` as it turns `strings.SplitN.implOk` into this theorem. -/
theorem strings.SplitN.implOk_witness :
    strings.SplitN.implSpec (GF := GF) (hG := hG)
      (λ: "s", λ: "sep", λ: "n", #slice.nil : val) := by
  intro s sep n
  wp_start
  try wp_auto
  ihave Hb : (slice.nil ↦* ([] : List GoString) : IProp GF) $$ []
  · iapply ownSlice_nil
  iapply HΦ
  iexists []
  iframe Hb
  ipureintro; intros; decide

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.strings.Assumptions]

/-- `strings.SplitN.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem strings.SplitN.wp_proof : strings.SplitN.spec (GF := GF) (hG := hG) := by
  unfold strings.SplitN.spec
  simp only [func_unfold]
  exact strings.SplitN.implOk

end link

end EtcdGrove
end Perennial
