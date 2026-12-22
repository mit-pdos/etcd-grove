/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/getSerializableFlag.lean`. Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.getSerializableFlag
public import Spec.net.url.URL__Query
public import Spec.net.url.Values__Get

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

theorem etcdhttp.getSerializableFlag.wp_proof
    (hQuery : net.url.URL.Query.spec (GF := GF) (hG := hG))
    (hGet : net.url.Values.Get.spec (GF := GF) (hG := hG)) :
    etcdhttp.getSerializableFlag.spec (GF := GF) (hG := hG) := by
  intro _ _ _ r R rd
  wp_start as #HR
  iunfold http.reqAt at HR
  icases HR with ⟨-, ⟨%u, #HU, -, #HQ⟩, -⟩
  ihave #Purl : isPkgInit (PROP := IProp GF) pkg_id.net.url $$ []
  · iPkgInit
  wp_auto
  wp_apply (hQuery u DFrac.discard) $$ [] as %mp ⟨-, Hmp⟩
  · iframe #
  wp_apply (hGet mp (DFrac.own 1) _ go!"serializable" (by simp)) $$ Hmp as -
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
