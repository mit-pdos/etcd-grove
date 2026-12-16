/-
**TRUST-BOUNDARY AXIOM** (2026-11-22, the user's approval): `time.Time.Format` at the WAL's layout
`"20060102.150405.999999"` (`cleanupWAL`, the broken directory's name) returns a string with no `/` and
no NUL byte, does not panic, and changes nothing else (`Spec/time/Time__FormatBroken.lean`,
`time.Time.Format.specBroken`). Review: `notes/axiom-review/time-format-broken.md`.

Why an axiom: Perennial's `time` has `Time.Format` names-only (no body: the call cannot be stepped), and
a model would need `appendFormat` with `Time`'s calendar arithmetic and `Location` lookup translated.
The claim is the WAL's whole use of the result (`brokenName_nameOk`) and is far weaker than what Go's
`appendFormat` does at this layout: every byte it appends is a digit, `.` (the layout's two literal dots,
the fraction's), or a `-` (a negative year) -- see the spec's header. It never panics on a `Time` whose
`Location` no one writes: `appendFormat` handles every layout and every `Time` (no index or division by
a value it does not bound), and the `Location` lookup of `Local` (`initLocal` under a `sync.Once`,
falling back to UTC on a missing or malformed zone file) or of `UTC` has no failure path. A write to the
`Location` racing with `Format` does make it panic (`Location.lookup`, index out of range), hence the
precondition: the `Location` is `UTC`'s or `Local`'s, which no program can write (the spec's header;
independent review 2026-11-22).

(etcd-grove#94 pinP, 2026-12-16) The axiom is `time.Time.Format.implOkBroken`, of Perennial's `opaque` body
`time.Time.Format.impl`, with the witness `time.Time.Format.implOkBroken_witness`;
`time.Time.Format.wp_proofBroken` is a theorem from it.
-/
module

public import Spec.time.Time__FormatBroken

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

/-- `time.Time.Format.specBroken` (`Spec/time/Time__FormatBroken.lean`) of a body `impl` in place of the
method table entry (applied to the receiver, as `MethodUnfold` gives it). -/
abbrev time.Time.Format.implSpecBroken (impl : val) : Prop :=
  ∀ (t : time.Time) (l : Loc),
  {{ (globalAddr time.Local ↦□ l : IProp GF) ∗ ⌜t.loc' = Loc.null ∨ t.loc' = l⌝ }}
    (App (App (Val impl) (Val #t)) (Val #(go!"20060102.150405.999999")))
  {{ (s : GoString), RET #s; ⌜timeStampOk s⌝ }}

include sem in
/-- **Trust-boundary axiom**: see the file header.

(etcd-grove#94 pinP, 2026-12-16) Stated of the `opaque` body `time.Time.Format.impl` (Perennial's
`TrustedCode/time.lean`, goose `trusted`), to which `time`'s `Assumptions` pin the method table entry
(`Time.TypeAssumptions.Format_unfold`); until then the axiom `time.Time.Format.wp_proofBroken` over the
entry itself, which an instance could bind to another body. -/
axiom time.Time.Format.implOkBroken [_root_.Perennial.time.Assumptions] :
  time.Time.Format.implSpecBroken (GF := GF) (hG := hG) _root_.Perennial.time.Time.Format.impl

/-- **A model of `time.Time.Format.impl`**: the body that returns the empty string (no `/`, no NUL) has
`time.Time.Format.implSpecBroken`, in every semantics instance, so interpreting the `opaque` as it turns
`time.Time.Format.implOkBroken` into this theorem. The same model as `time.Time.Format.implOk_witness`
(`Time__Format.lean`): one model of the one `opaque` meets both axioms. -/
theorem time.Time.Format.implOkBroken_witness :
    time.Time.Format.implSpecBroken (GF := GF) (hG := hG)
      (λ: "t", λ: "layout", #(go!"") : val) := by
  intro t l
  wp_start
  try wp_auto
  iapply HΦ
  ipureintro
  simp [timeStampOk]

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- `time.Time.Format.specBroken` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem time.Time.Format.wp_proofBroken : time.Time.Format.specBroken (GF := GF) (hG := hG) := by
  intro t l
  wp_start as ⟨#Hl, %Hloc⟩
  wp_apply (time.Time.Format.implOkBroken t l) $$ [$Hl]
  · ipureintro; exact Hloc
  iexact HΦ

end link

end EtcdGrove
end Perennial
