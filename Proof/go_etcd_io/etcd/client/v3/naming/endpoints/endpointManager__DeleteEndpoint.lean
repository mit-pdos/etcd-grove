/-
Proof of `Spec/go_etcd_io/etcd/client/v3/naming/endpoints/endpointManager__DeleteEndpoint.lean` (#102 item 7, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.endpointManager__DeleteEndpoint
public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.NewDeleteUpdateOpts
public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.endpointManager__Update

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace naming

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.client.v3.naming go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.naming.endpoints.Assumptions]

theorem endpointManager.DeleteEndpoint.wp_proof (wp_New : NewDeleteUpdateOpts.spec (GF := GF) (hG := hG))
    (wp_Update : endpointManager.Update.spec (GF := GF) (hG := hG)) :
    endpointManager.DeleteEndpoint.spec (GF := GF) (hG := hG) := by
  intro m cl api target γ dup ci cd key osl gs ops Q hok
  wp_start as ⟨Hlt, #Hm, #Hcli, #Hctx, #Hce, #Hopts, HAU⟩
  wp_auto
  wp_apply (wp_New key osl gs) as %l #Hl
  · iframe #
  (try wp_auto)
  wp_apply wp_slice_literal (l := [l])
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  ipersist Hsl
  (try wp_auto)
  wp_apply (wp_Update m cl api target γ dup ci cd _ [⟨W8 1, key, [], gs⟩] ops Q hok) $$ [Hlt HAU]
    as %err ⟨Hlt, Hout⟩
  · iframe #
    iframe Hlt HAU
    iunfold upsAt
    iexists [l]
    iframe Hsl
    iapply BigSepL2.bigSepL2_cons
    iframe Hl
    iapply BigSepL2.bigSepL2_nil
    itrivial
  (try wp_auto)
  iapply HΦ
  iframe Hlt Hout

end proof

end naming
end EtcdGrove
end Perennial
