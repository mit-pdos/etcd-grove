/- Queue observations and the barrier race use one networked client. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck.BarrierLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck.QueueLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipecheck

open Iris Iris.BI Iris.ProofMode Net client concurrency recipes etcd_dist etcd_dist_client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck (Check)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.cache.v3.Assumptions]

theorem Check.wp_proof [π : NetProtoGS]
    (cl : Loc) (eps : List GoString) (t : GName) (V : WEnv GF)
    (Γ : DistView) (hauth : Γ.auth = false) (γ : KMNames) (hγ : γ.kv = Γ.kv)
    (hW : γ.W = recipeLog) (hne : eps ≠ []) (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck ∗
      levelTok 0 ∗ isNewClient cl eps (tableWEnv Γ eps t V) ∗ clientNoProxy cl ∗
      membersAt (Gg := hG.goose_globalGS) eps Γ ∗ auth.modeTag t auth.AuthMode.off ∗
      kmInv γ ∗ kmReachedAt γ (W64 1) ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx }}
    (App (App (Val (@! Check)) (Val #(GoInterface.ok ctx))) (Val #cl))
  {{ (ok : Bool), RET #ok; levelTok 0 }} := by
  letI : EtcdModel GF := etcdModelOfKV γ
  wp_start as ⟨Hlt, #Hcl, #Hnp, #Hms, #Ht, #Hinv, #H1, #Hctx, #Hmd⟩
  wp_auto
  wp_apply checkQueue.wp_proof cl eps t V Γ hauth γ hγ hW hne ctx cs
    $$ [$Hpkg $Hlt $Hcl $Hnp $Hms $Ht $Hinv $H1 $Hctx $Hmd] as %ok Hlt
  cases ok
  · wp_auto; iapply HΦ; iexact Hlt
  wp_auto
  wp_apply checkBarrier.wp_proof cl eps t V Γ hauth γ hγ hW hne ctx cs
    $$ [$Hpkg $Hlt $Hcl $Hnp $Hms $Ht $Hinv $H1 $Hctx $Hmd] as %ok Hlt
  try wp_auto
  iapply HΦ; iexact Hlt

end Perennial.EtcdGrove.recipecheck
