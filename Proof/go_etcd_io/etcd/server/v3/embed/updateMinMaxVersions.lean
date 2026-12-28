/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/updateMinMaxVersions.lean`: two calls of `tlsutil.GetTLSVersion`, neither failing. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.updateMinMaxVersions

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
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.updateMinMaxVersions.wp_proof
    (hVer : tlsutil.GetTLSVersion.spec (GF := GF) (hG := hG)) :
    embed.updateMinMaxVersions.spec (GF := GF) (hG := hG) := by
  intro info t mn mx vn vx hn hx
  wp_start as Ht
  wp_auto
  wp_apply hVer mn $$ Hpkg as %n1 %e1 %h1
  rw [hn] at h1
  obtain ⟨rfl, rfl⟩ := h1
  wp_auto
  wp_apply hVer mx $$ Hpkg as %n2 %e2 %h2
  rw [hx] at h2
  obtain ⟨rfl, rfl⟩ := h2
  wp_auto
  iapply HΦ
  iexact Ht

end proof

end EtcdGrove
end Perennial
