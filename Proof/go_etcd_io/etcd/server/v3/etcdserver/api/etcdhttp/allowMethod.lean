/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/allowMethod.lean`.
Lean-first (no Rocq counterpart); #85 (2026-12-04).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.allowMethod

@[expose] public section

set_option linter.unusedSectionVars false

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

theorem etcdhttp.allowMethod.wp_proof
    (hRespHeader : http.RespHeader_spec (GF := GF))
    (hHeaderSet : http.HeaderSet_spec (GF := GF))
    (hError : ∀ H : http.HttpNet GF, http.Error_spec H) :
    etcdhttp.allowMethod.spec (GF := GF) (hG := hG) := by
  intro H a wi r R γk rd hs m Hproto
  wp_start as ⟨#HR, Hw, Hhd⟩
  ihave #Phttp : isPkgInit (PROP := IProp GF) pkg_id.net.http $$ []
  · iPkgInit
  iunfold http.reqAt at HR
  icases HR with ⟨#HMeth, -, -, -, -, -⟩
  wp_auto
  wp_if_destruct
  · -- `m == r.Method`
    iapply HΦ
    ileft
    iframe
    ipureintro
    exact ⟨rfl, by simp_all⟩
  · -- `w.Header().Set("Allow", m)`, `http.Error(w, "Method Not Allowed", 405)`
    have hne : R.meth ≠ m := fun h => by simp_all
    obtain ⟨Hresp, Hrhdr, Hok⟩ := Hproto hne
    wp_apply hRespHeader _ wi hs rfl $$ [$Hhd] as %hm ⟨Hhm, Hhcl⟩
    wp_apply hHeaderSet hm hs $$ [$Hhm] as Hhm
    ihave Hhd := Hhcl $$ Hhm
    wp_apply hError H _ a R γk $$ [$Hw Hhd] as Hw
    · isplitr
      · imodintro; iapply Hresp
      isplitr
      · ipureintro; decide
      simp only [http.hdrsReady]
      iexists _; iframe
      ipureintro
      exact ⟨Hrhdr, Hok⟩
    try wp_auto
    iapply HΦ
    iright
    iframe
    ipureintro
    exact ⟨rfl, hne⟩

end proof

end EtcdGrove
end Perennial
