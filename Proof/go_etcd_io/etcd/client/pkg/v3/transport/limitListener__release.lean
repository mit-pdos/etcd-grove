/-
The proof of `(*limitListener).release`.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.limitListener__release

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.client.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]
variable [π : NetProtoGS]

theorem transport.limitListener.release.wp_proof :
    transport.limitListener.release.spec (GF := GF) (hG := hG) := by
  intro ln ii
  wp_start as #Hl
  iunfold transport.isLimitListener at Hl
  icases Hl with ⟨%sem, #HL, #Hsem, #Hbag⟩
  iunfold transport.limitSem at Hbag
  icases Hbag with ⟨%γ, #Hbag⟩
  wp_auto
  wp_apply wp_bag_receive γ sem (fun _ : Unit => iprop(True)) $$ [] as %v -
  · iframe Hbag
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
