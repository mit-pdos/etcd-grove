/-
The trust boundary: `fmt.Sscanf` (Perennial translates `fmt` names-only and has no model of its
scanner), for `Sscanf(s, "%d", &n)` with an `int` `n`.

(etcd-grove#94 pinP, 2026-12-16) The axiom is `fmt.Sscanf.implOk`, of Perennial's `opaque` body `fmt.Sscanf.impl`,
and `fmt.Sscanf.wp_proof` is a theorem from it. No witness: one model of the one `opaque` must meet both `fmt.Sscanf.implOk` (`"%d"`) and
`fmt.SscanfWalName.implOk` (`"%016x-%016x.wal"`), and the latter's post fixes the stored values where
`fmt.scanWalName` is `.ok`, so the model must parse (hexadecimal runs, the literal bytes, Go's space
rule): a shared model of `fmt`'s scanner (`fmt.scanInt`, `fmt.scanWalName`) is needed (option (a),
`notes/axiom-review/pinP-e1.md`).
-/
module

public import Spec.fmt.Sscanf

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
