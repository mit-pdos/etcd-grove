/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/HandleMetrics.lean`, over `promhttp.Handler`'s spec and `ServeMux.Handle`'s.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleMetrics
public import Spec.github_com.prometheus.client_golang.prometheus.promhttp.Handler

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
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

theorem etcdhttp.HandleMetrics.wp_proof (hH : http.Handle_spec (GF := GF)) (hP : promhttp.Handler.spec (GF := GF) (hG := hG)) :
    etcdhttp.HandleMetrics.law (GF := GF) (hG := hG) := by
  intro mux regs hnot
  wp_start as ⟨Hr, Hm⟩
  wp_auto
  wp_apply hP $$ [$Hr] as %h %hh
  try wp_auto
  wp_apply (hH mux regs go!"/metrics" h) $$ [Hm] as Hm
  · iframe Hm
    ipureintro
    exact ⟨by unfold http.litPathPat; decide, hh, hnot⟩
  try wp_auto
  iapply HΦ
  iexists h
  iframe Hm
  ipureintro
  exact hh

end proof

end EtcdGrove
end Perennial
