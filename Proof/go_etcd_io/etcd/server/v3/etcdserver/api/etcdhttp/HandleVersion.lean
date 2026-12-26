/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/HandleVersion.lean`, for a run whose `httpmuxgo121` GODEBUG setting is not `"1"` (`http.HandleFunc_spec`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.versionHandlerReg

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

theorem etcdhttp.HandleVersion.wp_proof (hHF : http.HandleFunc_spec (GF := GF)) (hgo : net.http.godebugHttpmuxgo121 ≠ go!"1")
    (hVH : etcdhttp.versionHandler.specReg (GF := GF) (hG := hG)) : etcdhttp.HandleVersion.law (GF := GF) (hG := hG) := by
  intro mux server regs hnot
  wp_start as ⟨-, Hm⟩
  wp_auto
  wp_apply hVH as %f %hf
  try wp_auto
  wp_apply (hHF hgo mux regs go!"/version" f) $$ [Hm] as Hm
  · iframe Hm
    ipureintro
    exact ⟨by unfold http.litPathPat; decide, hf, hnot⟩
  try wp_auto
  iapply HΦ
  iexists _
  iframe Hm
  ipureintro
  exact http.handlerRegOk_func f hf

end proof

end EtcdGrove
end Perennial
