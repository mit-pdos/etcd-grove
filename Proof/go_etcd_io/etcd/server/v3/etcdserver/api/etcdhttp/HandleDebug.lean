/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/HandleDebug.lean`, for a run whose `httpmuxgo121` GODEBUG setting is not `"1"` (`http.HandleFunc_spec`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleDebug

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

/-- `serveVars` is not a nil function. -/
theorem etcdhttp.serveVars_ne_nil : functions go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.serveVars [] ≠ func.nil := by
  intro h
  have hu := FuncUnfold.func_unfold (f := go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.serveVars) (type_args := [])
  rw [h, go.intoVal_unfold GoFunc] at hu
  simp [func.nil, go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.serveVars.impl] at hu

theorem etcdhttp.HandleDebug.wp_proof (hHF : http.HandleFunc_spec (GF := GF)) (hgo : net.http.godebugHttpmuxgo121 ≠ go!"1") :
    etcdhttp.HandleDebug.law (GF := GF) (hG := hG) := by
  intro mux regs hnot
  wp_start as ⟨-, Hm⟩
  wp_auto
  wp_apply (hHF hgo mux regs go!"/debug/vars" _) $$ [Hm] as Hm
  · iframe Hm
    ipureintro
    exact ⟨by unfold http.litPathPat; decide, etcdhttp.serveVars_ne_nil, hnot⟩
  try wp_auto
  iapply HΦ
  iexists _
  iframe Hm
  ipureintro
  exact http.handlerRegOk_func _ etcdhttp.serveVars_ne_nil

end proof

end EtcdGrove
end Perennial
