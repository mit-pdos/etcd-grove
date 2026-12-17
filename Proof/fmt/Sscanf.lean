/-
The trust boundary: `fmt.Sscanf` (Perennial translates `fmt` names-only and has no model of its
scanner), for `Sscanf(s, "%d", &n)` with an `int` `n`.

(etcd-grove#94 pinP, 2026-12-16) The axiom is `fmt.Sscanf.implOk`, of Perennial's `opaque` body `fmt.Sscanf.impl`,
and `fmt.Sscanf.wp_proof` is a theorem from it. Witness (etcd-grove#94 pinP2, 2026-12-16):
`fmt.Sscanf.implOk_witness` and `fmt.SscanfWalName.implOk_witness` prove both axioms' statements of one
closed body, `fmt.Sscanf.model` (`Proof/fmt/SscanfModel.lean`, dispatching on the format string and
parsing as go1.26.11's `fmt/scan.go` does), resting on Lean's axioms only
(`notes/axiom-review/pinP2-lower.md`).
-/
module

public import Spec.fmt.Sscanf
public import Proof.fmt.SscanfModel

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

/-- `fmt.Sscanf.spec` (`Spec/fmt/Sscanf.lean`) of a body `impl` in place of the table entry. -/
abbrev fmt.Sscanf.implSpec (impl : val) : Prop :=
  ∀ (s : GoString) (sl : GoSlice) (dq : DFrac) (p : Loc) (n0 : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗
      sl ↦*{dq} [interface.mkOk (go.GoType.PointerType go.int) #p] ∗ p ↦ n0 }}
    (App (App (App (Val impl) (Val #s)) (Val #(go!"%d")))
      (Val #sl))
  {{ (cnt : w64) (err : GoInterface), RET (PairV #cnt #err);
      sl ↦*{dq} [interface.mkOk (go.GoType.PointerType go.int) #p] ∗ ∃ n : w64, p ↦ n ∗
      ((⌜err = GoInterface.nil⌝ ∗ ⌜∀ z, fmt.scanInt s = some z → sint.Z n = z⌝) ∨
        ⌜err ≠ GoInterface.nil ∧ n = n0⌝) }}

include sem in
/-- **The trust boundary**: Go's `fmt.Sscanf(s, "%d", &n)` into an `int` (`fmt`'s scanner is not
translated: it reaches `reflect`) stores the parsed value on success (`fmt.scanInt`, where
defined) and leaves `n` unchanged on an error. Checked against Go 1.27 on `" 5"`, `"+5"`,
`"-0007"`, `"5abc"`, `"0000000000000005"`, `"-9223372036854775808"` (parsed), `""`, `"+-5"`,
`"9223372036854775808"` (errors, `n` unchanged). 

(etcd-grove#94 pinP, 2026-12-16) Stated of the `opaque` body `fmt.Sscanf.impl` (Perennial's
`TrustedCode/fmt.lean`, goose `trusted`), to which `fmt`'s `Assumptions` pin the table entry
(`Sscanf_unfold`); until then the axiom `fmt.Sscanf.wp_proof` over the entry itself, which an instance could
bind to another body. -/
axiom fmt.Sscanf.implOk [_root_.Perennial.fmt.Assumptions] :
  fmt.Sscanf.implSpec (GF := GF) (hG := hG) _root_.Perennial.fmt.Sscanf.impl

/-- **A model of `fmt.Sscanf.impl`**: the closed body `fmt.Sscanf.model` (`Proof/fmt/SscanfModel.lean`)
has `fmt.Sscanf.implSpec`, in every semantics instance, so interpreting the `opaque` as it turns
`fmt.Sscanf.implOk` into this theorem; the same body witnesses `fmt.SscanfWalName.implOk`
(etcd-grove#94 pinP2). -/
theorem fmt.Sscanf.implOk_witness :
    fmt.Sscanf.implSpec (GF := GF) (hG := hG) fmt.Sscanf.model := by
  intro s sl dq p n0
  unfold fmt.Sscanf.model
  wp_start as ⟨Hsl, Hp⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  simp only [List.length_cons, List.length_nil] at Hlen
  rw [fmt.ite_t (by word)]
  wp_apply wp_load_slice_index sl (sint.Z (W64 0)) _ dq _ (by decide) $$ [$Hsl] as Hsl
  · ipureintro; rfl
  wp_apply fmt.wp_parseInt
  iintro %ok %v %Hok
  cases ok
  · wp_auto
    iapply HΦ
    iframe
    iright
    ipureintro
    exact ⟨nofun, rfl⟩
  · wp_auto
    iapply HΦ
    iframe
    ileft
    isplit
    · ipureintro; rfl
    · ipureintro
      intro z hz
      simp only [ite_true] at Hok
      rw [Hok] at hz
      exact Option.some.inj hz

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.fmt.Assumptions]

/-- `fmt.Sscanf.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem fmt.Sscanf.wp_proof : fmt.Sscanf.spec (GF := GF) (hG := hG) := by
  unfold fmt.Sscanf.spec
  simp only [func_unfold]
  exact fmt.Sscanf.implOk

end link

end EtcdGrove
end Perennial
