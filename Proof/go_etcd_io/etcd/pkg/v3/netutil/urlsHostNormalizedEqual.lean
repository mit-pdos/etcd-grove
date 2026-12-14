/-
The proof of `netutil.urlsHostNormalizedEqual(u, u)` (`pkg/netutil/host_normalize.go:24-28`), over `normalizeHost`'s
spec. Lean-first (m1-adv, 2026-12-11).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.netutil.urlsHostNormalizedEqual
public import Spec.go_etcd_io.etcd.pkg.v3.netutil.normalizeHost

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.netutil.Assumptions]

theorem netutil.urlsHostNormalizedEqual.wp_proof
    (hNorm : netutil.normalizeHost.spec (GF := GF) (hG := hG)) :
    netutil.urlsHostNormalizedEqual.spec (GF := GF) (hG := hG) := by
  intro u hu
  wp_start as -
  wp_auto
  wp_apply (hNorm u.Host' hu)
  wp_apply (hNorm u.Host' hu)
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
