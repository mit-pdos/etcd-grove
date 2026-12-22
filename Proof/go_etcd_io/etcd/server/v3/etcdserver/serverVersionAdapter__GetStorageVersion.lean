/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/serverVersionAdapter__GetStorageVersion.lean`, over the
embedded server's `StorageVersion`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.serverVersionAdapter__GetStorageVersion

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

theorem serverVersionAdapter.GetStorageVersion.wp_proof
    (hSV : EtcdServer.StorageVersion.spec (GF := GF) (hG := hG)) :
    serverVersionAdapter.GetStorageVersion.spec (GF := GF) (hG := hG) := by
  intro va s lg γbe γlv r
  wp_start as ⟨#Hva, #Hlg, #Hz, Hrd, Hlv, Htok⟩
  wp_auto
  -- the promoted `StorageVersion`: `(*va.EtcdServer).StorageVersion()`
  wp_method_call
  wp_call
  (try wp_auto)
  wp_apply hSV s lg γbe γlv r $$ [$Hrd $Hlv $Htok] as %v Hpost
  · iframe #
  (try wp_auto)
  iapply HΦ
  iexact Hpost

theorem serverVersionAdapter.GetStorageVersion.wp_proofLend
    (hSV : EtcdServer.StorageVersion.specLend (GF := GF) (hG := hG)) :
    serverVersionAdapter.GetStorageVersion.specLend (GF := GF) (hG := hG) := by
  intro va s lg γbe γlv Tok
  wp_start as ⟨#Hva, #Hlg, #Hz, #Hl, Hrd, HT⟩
  wp_auto
  wp_method_call
  wp_call
  (try wp_auto)
  wp_apply hSV s lg γbe γlv Tok $$ [$Hrd $HT] as %v Hpost
  · iframe #
  (try wp_auto)
  iapply HΦ
  iexact Hpost

end proof

end EtcdGrove
end Perennial
