/-
The trust boundary: `zap.Stack` (names only). (zap-z2, 2026-11-23) Not provable over Perennial's trusted
`runtime.callers` (`ca6df841b`), which may fill its buffer on every call: `stacktrace.Capture(skip, Full)`
then doubles its buffer until `make` fails (at the latest when the length overflows), where Go's
finite stack stops it
(`notes/perennial-changes.md`, "`runtime.callers` may fill its buffer every time").

(etcd-grove#94 N8, 2026-12-15) The table entry is pinned by the package's `Assumptions` to an `opaque`
body (`TrustedCode/`, goose `trusted`): the axiom is `zap.Stack.implOk`, of that body, with the model witness
`zap.Stack.implOk_witness`, and `zap.Stack.wp_proof` is a theorem from it.
-/
module

public import Spec.go_uber_org.zap.Stack

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `zap.Stack.spec` (`Spec/go_uber_org/zap/Stack.lean`) of a body `impl` in place of the table entry. -/
abbrev zap.Stack.implSpec (impl : val) : Prop :=
  ∀ (k : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap }}
    (App (Val impl) (Val #k))
  {{ (f : zap.zapcore.Field), RET #f; True }}

include sem in
/-- **Trust boundary**: `zap.Stack.spec` of the `opaque` body `go_uber_org.zap.Stack.impl` (`TrustedCode/`, goose
`trusted`; etcd-grove#94 N8, 2026-12-15), to which the package's `Assumptions` pin the table entry. Until
then the axiom `zap.Stack.wp_proof` over the entry itself, which an instance could bind to another body. -/
axiom zap.Stack.implOk [_root_.Perennial.go_uber_org.zap.Assumptions] : zap.Stack.implSpec (GF := GF) (hG := hG) _root_.Perennial.go_uber_org.zap.Stack.impl

/-- **A model of `go_uber_org.zap.Stack.impl`**: the body that returns the zero `Field` has `zap.Stack.implSpec`, in every
semantics instance, so interpreting the `opaque` as it turns `zap.Stack.implOk` into this theorem. -/
theorem zap.Stack.implOk_witness :
    zap.Stack.implSpec (GF := GF) (hG := hG)
      (λ: "k", #(zeroValDef : go_uber_org.zap.zapcore.Field) : val) := by
  intro k
  wp_start
  iapply HΦ
  itrivial

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_uber_org.zap.Assumptions]

/-- `zap.Stack.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem zap.Stack.wp_proof : zap.Stack.spec (GF := GF) (hG := hG) := by
  unfold zap.Stack.spec
  simp only [func_unfold]
  exact zap.Stack.implOk

end link

end EtcdGrove
end Perennial
