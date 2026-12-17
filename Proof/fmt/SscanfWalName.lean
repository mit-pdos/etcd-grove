/-
The trust boundary: `fmt.Sscanf` of the WAL's segment names (names-only in Perennial; see
`Spec/fmt/SscanfWalName.lean`). **Pending the user's review** (WAL leaf specs, 2026-11-13).

(etcd-grove#94 pinP, 2026-12-16) The axiom is `fmt.SscanfWalName.implOk`, of Perennial's `opaque` body `fmt.Sscanf.impl`,
and `fmt.SscanfWalName.wp_proof` is a theorem from it. Witness (etcd-grove#94 pinP2, 2026-12-16):
`fmt.Sscanf.implOk_witness` and `fmt.SscanfWalName.implOk_witness` prove both axioms' statements of one
closed body, `fmt.Sscanf.model` (`Proof/fmt/SscanfModel.lean`, dispatching on the format string and
parsing as go1.26.11's `fmt/scan.go` does), resting on Lean's axioms only
(`notes/axiom-review/pinP2-lower.md`).
-/
module

public import Spec.fmt.SscanfWalName
public import Proof.fmt.SscanfModel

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

/-- **A model of `fmt.Sscanf.impl`**: the closed body `fmt.Sscanf.model` (`Proof/fmt/SscanfModel.lean`),
the one that witnesses `fmt.Sscanf.implOk` (`Proof/fmt/Sscanf.lean`), has `fmt.SscanfWalName.implSpec`, in
every semantics instance, so interpreting the `opaque` as it turns `fmt.SscanfWalName.implOk` into this
theorem (etcd-grove#94 pinP2). -/
theorem fmt.SscanfWalName.implOk_witness :
    fmt.SscanfWalName.implSpec (GF := GF) (hG := hG) fmt.Sscanf.model := by
  intro str sl dq p q a0 b0
  unfold fmt.Sscanf.model
  wp_start as ⟨Hsl, Hp, Hq⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  simp only [List.length_cons, List.length_nil] at Hlen
  rw [fmt.ite_t (by word)]
  wp_apply wp_load_slice_index sl (sint.Z (W64 0)) _ dq _ (by decide) $$ [$Hsl] as Hsl
  · ipureintro; rfl
  simp only [interface.mkOk, eq_self, ite_true]
  wp_auto
  rw [fmt.ite_t (by word)]
  wp_apply wp_load_slice_index sl (sint.Z (W64 1)) _ dq _ (by decide) $$ [$Hsl] as Hsl
  · ipureintro; rfl
  wp_apply fmt.wp_wal
  iintro %ok %x %y %Hok
  cases ok
  · wp_auto
    iapply HΦ
    iframe
    ipureintro
    simp only [Bool.false_eq_true, ite_false] at Hok
    refine ⟨fun x' y' h => ?_, fun _ => nofun⟩
    rw [fmt.scanWalName_core str (by rw [h]; nofun), Hok] at h
    exact nomatch h
  · wp_auto
    iapply HΦ
    iframe
    ipureintro
    simp only [ite_true] at Hok
    refine ⟨fun x' y' h => ?_, fun h => ?_⟩
    · rw [fmt.scanWalName_core str (by rw [h]; nofun), Hok] at h
      cases h
      exact ⟨rfl, rfl, rfl⟩
    · rw [fmt.scanWalName_core str (by rw [h]; nofun), Hok] at h
      exact nomatch h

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
