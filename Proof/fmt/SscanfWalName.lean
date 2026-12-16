/-
The trust boundary: `fmt.Sscanf` of the WAL's segment names (names-only in Perennial; see
`Spec/fmt/SscanfWalName.lean`). **Pending the user's review** (WAL leaf specs, 2026-11-13).

(etcd-grove#94 pinP, 2026-12-16) The axiom is `fmt.SscanfWalName.implOk`, of Perennial's `opaque` body `fmt.Sscanf.impl`,
and `fmt.SscanfWalName.wp_proof` is a theorem from it. No witness: one model of the one `opaque` must meet both `fmt.Sscanf.implOk` (`"%d"`) and
`fmt.SscanfWalName.implOk` (`"%016x-%016x.wal"`), and the latter's post fixes the stored values where
`fmt.scanWalName` is `.ok`, so the model must parse (hexadecimal runs, the literal bytes, Go's space
rule): a shared model of `fmt`'s scanner (`fmt.scanInt`, `fmt.scanWalName`) is needed (option (a),
`notes/axiom-review/pinP-e1.md`).
-/
module

public import Spec.fmt.SscanfWalName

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

/-- `fmt.SscanfWalName.spec` (`Spec/fmt/SscanfWalName.lean`) of a body `impl` in place of the table entry. -/
abbrev fmt.SscanfWalName.implSpec (impl : val) : Prop :=
  ∀ (str : GoString) (sl : GoSlice) (dq : DFrac) (p q : Loc) (a0 b0 : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗
      sl ↦*{dq} [interface.mkOk (go.GoType.PointerType go.uint64) #p,
        interface.mkOk (go.GoType.PointerType go.uint64) #q] ∗ p ↦ a0 ∗ q ↦ b0 }}
    (App (App (App (Val impl) (Val #str))
      (Val #(go!"%016x-%016x.wal"))) (Val #sl))
  {{ (cnt : w64) (err : GoInterface), RET (PairV #cnt #err);
      sl ↦*{dq} [interface.mkOk (go.GoType.PointerType go.uint64) #p,
        interface.mkOk (go.GoType.PointerType go.uint64) #q] ∗
      ∃ a b : w64, p ↦ a ∗ q ↦ b ∗
      ⌜(∀ x y, fmt.scanWalName str = .ok x y → err = GoInterface.nil ∧ a = x ∧ b = y) ∧
        (fmt.scanWalName str = .err → err ≠ GoInterface.nil)⌝ }}

include sem in
/-- **Trust boundary**: Go's `fmt.Sscanf(str, "%016x-%016x.wal", &seq, &index)` (the spec's file header).

(etcd-grove#94 pinP, 2026-12-16) Stated of the `opaque` body `fmt.Sscanf.impl` (Perennial's
`TrustedCode/fmt.lean`, goose `trusted`), to which `fmt`'s `Assumptions` pin the table entry
(`Sscanf_unfold`); until then the axiom `fmt.SscanfWalName.wp_proof` over the entry itself, which an instance could
bind to another body. -/
axiom fmt.SscanfWalName.implOk [_root_.Perennial.fmt.Assumptions] :
  fmt.SscanfWalName.implSpec (GF := GF) (hG := hG) _root_.Perennial.fmt.Sscanf.impl

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.fmt.Assumptions]

/-- `fmt.SscanfWalName.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem fmt.SscanfWalName.wp_proof : fmt.SscanfWalName.spec (GF := GF) (hG := hG) := by
  unfold fmt.SscanfWalName.spec
  simp only [func_unfold]
  exact fmt.SscanfWalName.implOk

end link

end EtcdGrove
end Perennial
