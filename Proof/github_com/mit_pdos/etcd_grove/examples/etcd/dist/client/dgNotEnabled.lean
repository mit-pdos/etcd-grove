/- `dgNotEnabled` (#102 item 10): Status at the member's `statusNoDowngrade`. Lean-first (no Rocq counterpart). -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunDowngrade
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeInfo__GetEnabled
public import Perennial.Spec.context.Background
public import Spec.context.WithTimeoutBackground
public import Spec.context.ErrAny
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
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
theorem dgNotEnabled.wp_proof
    (R : Loc → GoString → IProp GF) [∀ m ep, Persistent (R m ep)]
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_Status : maintStatusCall R (fun _ a => iprop(⌜statusNoDowngrade a⌝)))
    (wp_GetEnabled : DowngradeInfo.GetEnabled.spec (GF := GF) (hG := hG)) :
    dgNotEnabled.spec (maintClient R) := by
  intro cl ep
  wp_start as ⟨Hlt, #Hcl⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_Background
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %ctx' %cd' %cancel' ⟨#Hcancel', #Hctx', #Hce', -⟩
  (try wp_auto)
  iunfold maintClient at Hcl
  icases Hcl with ⟨%m, #Hm, #Hrm⟩
  wp_method_call
  (try wp_auto)
  wp_apply wp_Status m ep ctx' cd' $$ [$Hlt $Pcli $Hrm $Hctx' $Hce'] as %resp %e ⟨Hlt, Hres⟩
  (try wp_auto)
  wp_apply Hcancel'
  icases Hres with (⟨%He, %sm, #Hrecv, %Hnd⟩ | %Hfail)
  rotate_left
  · cases e with
    | nil => exact absurd rfl Hfail
    | ok ei => ?_
    (try wp_auto)
    iapply HΦ
    iframe Hlt
  subst e
  (try wp_auto)
  iunfold maintStatusRecv at Hrecv
  icases Hrecv with ⟨-, %ph, %pd, -, -, -, -, #Hpd, #Hdg⟩
  (try wp_auto)
  wp_apply wp_GetEnabled pd sm.downgradeInfo $$ []
  · iframe #
  have hf : (sm.downgradeInfo.map DowngradeInfoC.enabled).getD false = false := by
    cases h : sm.downgradeInfo with
    | none => rfl
    | some d => exact Hnd d h
  rw [hf]
  (try wp_auto)
  iapply HΦ
  iframe Hlt

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
