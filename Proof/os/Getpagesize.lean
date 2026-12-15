/-
The trust boundary of `os.Getpagesize` (see its spec).

(etcd-grove#94 N8, 2026-12-15) The table entry is pinned by the package's `Assumptions` to an `opaque`
body (`TrustedCode/`, goose `trusted`): the axiom is `os.Getpagesize.implOk`, of that body, with the model witness
`os.Getpagesize.implOk_witness`, and `os.Getpagesize.wp_proof` is a theorem from it.
-/
module

public import Spec.os.Getpagesize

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

/-- `os.Getpagesize.spec` (`Spec/os/Getpagesize.lean`) of a body `impl` in place of the table entry. -/
abbrev os.Getpagesize.implSpec (impl : val) : Prop :=
  {{ (True : IProp GF) }}
    (App (Val impl) (Val #()))
  {{ RET #(W64 4096); True }}

include sem in
/-- The trust boundary (see the spec's file header).

(etcd-grove#94 N8, 2026-12-15) Stated of the `opaque` body `os.Getpagesize.impl` (`TrustedCode/`, goose
`trusted`), to which the package's `Assumptions` pin the table entry; until then the axiom
`os.Getpagesize.wp_proof` over the entry itself, which an instance could bind to another body. -/
axiom os.Getpagesize.implOk [_root_.Perennial.os.Assumptions] : os.Getpagesize.implSpec (GF := GF) (hG := hG) _root_.Perennial.os.Getpagesize.impl

/-- **A model of `os.Getpagesize.impl`**: the body that returns 4096 has `os.Getpagesize.implSpec`, in every
semantics instance, so interpreting the `opaque` as it turns `os.Getpagesize.implOk` into this theorem. -/
theorem os.Getpagesize.implOk_witness :
    os.Getpagesize.implSpec (GF := GF) (hG := hG)
      (λ: <>, #(W64 4096) : val) := by
  wp_start
  iapply HΦ
  itrivial

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : os.Assumptions]

/-- `os.Getpagesize.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem os.Getpagesize.wp_proof : os.Getpagesize.spec (GF := GF) (hG := hG) := by
  unfold os.Getpagesize.spec
  simp only [func_unfold]
  exact os.Getpagesize.implOk

end link

end EtcdGrove
end Perennial
