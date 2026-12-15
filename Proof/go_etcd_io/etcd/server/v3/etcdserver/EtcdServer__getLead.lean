/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__getLead.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__getLead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeadCall

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem EtcdServer.getLead.wp_proofAt : EtcdServer.getLead.specAt (GF := GF) (hG := hG) := by
  intro cl s id
  wp_start as #Hl
  ihave #Hatomic : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  iunfold leadCell at Hl
  wp_auto
  wp_apply_core sync.atomic.Uint64.wp_Load (srvLeadAddr s) (DFrac.own 1) $$ [] [HΦ «$res0»]
  · iexact Hatomic
  iinv Hl with Hi Hclose
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  inext
  icases Hi with ⟨%v0, Hv, #Hseen⟩
  iexists v0
  iframe Hv
  iintro Hv
  imod Hmask with -
  imod Hclose $$ [Hv] with -
  · inext; iexists v0; iframe Hv Hseen
  imodintro
  wp_auto
  iapply HΦ
  iexact Hseen

theorem EtcdServer.getLead.wp_proof : EtcdServer.getLead.spec (GF := GF) (hG := hG) := by
  intro s
  iintro %Φ ⟨#Hp, #Hl⟩ HΦ
  iunfold srvLeadInv at Hl
  icases Hl with ⟨%cl, %id, #Hcell⟩
  iapply EtcdServer.getLead.wp_proofAt cl s id $$ [] [HΦ]
  · iframe Hp Hcell
  inext; iintro %v -
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
