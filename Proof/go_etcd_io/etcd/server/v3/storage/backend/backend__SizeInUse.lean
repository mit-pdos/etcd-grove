/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/backend__SizeInUse.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__SizeInUse
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.GuardedSpecs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

theorem backend.backend.SizeInUse.wp_proofG : backend.backend.SizeInUse.specG (GF := GF) (hG := hG) := by
  intro G γ P W Pk Pr b
  wp_start as #Hb
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  ihave #Hm := metricsInv_of_isBackendG G γ P W Pk b Pr $$ Hb
  wp_auto
  wp_apply_core sync.atomic.wp_LoadInt64 _ (DFrac.own 1) $$ [] [HΦ «$res0»]
  · iexact Hat
  unfold metricsInv
  iinv Hm with >Hi Hclose
  icases Hi with ⟨%a, %c, %d, %e, Ha, Hc, Hd, He⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists c
  iframe Hc
  iintro Hc
  imod Hmask with -
  imod Hclose $$ [Ha Hc Hd He] with -
  · inext; iexists a, c, d, e; iframe
  imodintro
  wp_auto
  iapply HΦ
  itrivial

theorem backend.backend.SizeInUse.wp_proof : backend.backend.SizeInUse.spec (GF := GF) (hG := hG) := by
  intro γ P W Pk Pr b
  iintro %Φ ⟨#Hpkg, #Hb⟩ HΦ
  iapply (backend.backend.SizeInUse.wp_proofG (fun _ => iprop(True)) γ P W Pk Pr b) $$ [] HΦ
  iframe Hpkg
  iapply isBackendG_of_true $$ Hb

end proof

end EtcdGrove
end Perennial
