/- `dgReq` (#102 item 10): `aaReq` over the closure's one `Downgrade`. Lean-first (no Rocq counterpart). -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunDowngrade
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaReq
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

set_option maxHeartbeats 1600000 in
theorem dgReq.wp_proof
    (R : Loc → GoString → IProp GF) [∀ m ep, Persistent (R m ep)]
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (wp_aaReq : aaReq.spec (GF := GF) (hG := hG))
    (wp_Downgrade : maintDowngradeCall R) :
    dgReq.spec (maintClient R) := by
  intro cl ep action ver
  wp_start as ⟨Hlt, #Hcl, %Hq⟩
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  wp_auto
  ipersist cli
  ipersist action
  ipersist version
  wp_apply (wp_aaReq _ iprop(True)
      (fun err => iprop(⌜err = GoInterface.nil → srvDgOk ⟨action, ver, []⟩⌝)) hAs) $$ [$Hlt]
    as %ok ⟨Hlt, %err, %Hok, %Hnil⟩
  · iframe #
    isplitl []
    · itrivial
    iintro !> %ctx %cd %Φ !> ⟨Hlt, -, #Hctx, #Hce, -⟩ HΦ
    wp_auto
    iunfold maintClient at Hcl
    icases Hcl with ⟨%m, #Hm, #Hrm⟩
    wp_method_call
    (try wp_auto)
    wp_apply wp_Downgrade m ep ctx cd action ver $$ [$Hlt $Pcli $Hrm $Hctx $Hce] as %resp %e ⟨Hlt, %He⟩
    · ipureintro; exact Hq
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    ipureintro; exact He
  (try wp_auto)
  iapply HΦ
  iframe Hlt
  ipureintro
  exact fun h => Hok (Hnil.1 h)

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
