/-
The trust boundary: `httputil.GracefulClose` (`go.etcd.io/etcd/pkg/v3/httputil` is names-only).

(etcd-grove#94 N8, 2026-12-15) The table entry is pinned by the package's `Assumptions` to an `opaque`
body (`TrustedCode/`, goose `trusted`): the axiom is `httputil.GracefulClose.implOk`, of that body, with the model witness
`httputil.GracefulClose.implOk_witness`, and `httputil.GracefulClose.wp_proof` is a theorem from it.
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.httputil.GracefulClose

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

/-- `httputil.GracefulClose.spec` (`Spec/go_etcd_io/etcd/pkg/v3/httputil/GracefulClose.lean`) of a body `impl` in place of the table entry. -/
abbrev httputil.GracefulClose.implSpec (impl : val) : Prop :=
  ∀ (resp : Loc) (st : w64) (rd : GoInterface) (Hd : List (GoString × GoString) → Prop),
  {{ http.respAt (GF := GF) resp st rd Hd ∗ http.respReadAny rd }}
    (App (Val impl) (Val #resp))
  {{ RET #(); True }}

include sem in
/-- **Trust boundary** (rafthttp stage 5e-3): etcd's `GracefulClose` (`pkg/httputil/httputil.go`)
is `io.Copy(io.Discard, resp.Body)` (reads to the end, any error ignored) then `resp.Body.Close()`
(an error ignored): a response body's reads and close, which the HTTP boundary allows of its
reader (`respRead_spec`, `RespClose_spec`); (2026-10-24, stage 7d) of a body read without a
guarantee (`respReadAny`), whose reads return any bytes.

(etcd-grove#94 N8, 2026-12-15) Stated of the `opaque` body `go_etcd_io.etcd.pkg.v3.httputil.GracefulClose.impl` (`TrustedCode/`, goose
`trusted`), to which the package's `Assumptions` pin the table entry; until then the axiom
`httputil.GracefulClose.wp_proof` over the entry itself, which an instance could bind to another body. -/
axiom httputil.GracefulClose.implOk [_root_.Perennial.go_etcd_io.etcd.pkg.v3.httputil.Assumptions] : httputil.GracefulClose.implSpec (GF := GF) (hG := hG) _root_.Perennial.go_etcd_io.etcd.pkg.v3.httputil.GracefulClose.impl

/-- **A model of `go_etcd_io.etcd.pkg.v3.httputil.GracefulClose.impl`**: the body that returns has `httputil.GracefulClose.implSpec`, in every
semantics instance, so interpreting the `opaque` as it turns `httputil.GracefulClose.implOk` into this theorem. -/
theorem httputil.GracefulClose.implOk_witness :
    httputil.GracefulClose.implSpec (GF := GF) (hG := hG)
      (λ: "resp", #() : val) := by
  intro resp st rd Hd
  wp_start
  iapply HΦ
  itrivial

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.httputil.Assumptions]

/-- `httputil.GracefulClose.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem httputil.GracefulClose.wp_proof : httputil.GracefulClose.spec (GF := GF) (hG := hG) := by
  unfold httputil.GracefulClose.spec
  simp only [func_unfold]
  exact httputil.GracefulClose.implOk

end link

end EtcdGrove
end Perennial
