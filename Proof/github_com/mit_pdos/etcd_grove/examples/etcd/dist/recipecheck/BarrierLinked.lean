/- The waiter and releaser use the same barrier. The pre-fork point
   read gives the waiter a revision floor regardless of scheduling. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck.WaitLinked
public import Perennial.Golang.Theory.Chan.Idioms.Bag

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipecheck

open Iris Iris.BI Iris.ProofMode Net client concurrency recipes etcd_dist etcd_dist_client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck (checkBarrier)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.cache.v3.Assumptions]

theorem checkBarrier.wp_proof [π : NetProtoGS]
    (cl : Loc) (eps : List GoString) (t : GName) (V : WEnv GF)
    (Γ : DistView) (hauth : Γ.auth = false) (γ : KMNames) (hγ : γ.kv = Γ.kv)
    (hW : γ.W = recipeLog) (hne : eps ≠ []) (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck ∗
      levelTok 0 ∗ isNewClient cl eps (tableWEnv Γ eps t V) ∗ clientNoProxy cl ∗
      membersAt (Gg := hG.goose_globalGS) eps Γ ∗ auth.modeTag t auth.AuthMode.off ∗
      kmInv γ ∗ kmReachedAt γ (W64 1) ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx }}
    (App (App (Val (@! checkBarrier)) (Val #(GoInterface.ok ctx))) (Val #cl))
  {{ (ok : Bool), RET #ok; levelTok 0 }} := by
  letI : EtcdModel GF := etcdModelOfKV γ
  wp_start as ⟨Hlt, #Hcl, #Hnp, #Hms, #Ht, #Hinv, #H1, #Hctx, #Hmd⟩
  ihave #Pr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes $$ []
  · iPkgInit
  ihave #Hlo : etcdReached (GF := GF) (W64 1) $$ []
  · unfold etcdReached
    iright
    iexists W64 1
    isplitr
    · ipureintro; exact Int.le_refl _
    imodintro
    rw [etcdModelOfKV_etcdReachedAt]
    iexact H1
  ihave ⟨%kv, #Hkv, #Hq⟩ := barrierPointClient_of_new cl eps (tableWEnv Γ eps t V)
    Γ hauth γ hγ go!"recipes/barrier" (by decide) $$ [$Pr $Hcl $Hnp $Hms $Hinv]
  wp_auto
  wp_apply wp_NewBarrier_network cl eps t V Γ hauth γ hγ hW go!"recipes/barrier" (by decide) hne
    $$ [$Pr $Hcl $Hnp $Hms $Ht $Hinv $H1] as %bar #Hb
  · ipureintro; decide
  wp_apply Barrier.Hold.wp_proofQueue bar cl go!"recipes/barrier" (W64 1)
    $$ [$Pr $Hlt $Hb $Hlo] as %err ⟨Hlt, -⟩
  cases err
  · wp_auto
    iapply HΦ; iexact Hlt
  wp_auto
  wp_apply wp_Get_before_wait kv ctx cs go!"recipes/barrier" (W64 1) (by decide) (by decide)
    $$ [$Hlt $Hctx $Hmd $Hq $Hlo] as %resp %err ⟨Hlt, Hres⟩
  icases Hres with (%Hne | ⟨%He, %r, %sl, #Hrev, #Hr, #Hsl, %Hv⟩)
  · cases err with
    | nil => exact absurd rfl Hne
    | ok _ => wp_auto; iapply HΦ; iexact Hlt
  subst err
  iunfold getRespRev at Hrev
  icases Hrev with ⟨%hdr, #Hhdr, -, #Hrf⟩
  wp_auto
  obtain ⟨hr, -, hlen | hlen⟩ := Hv
  · rw [hlen]
    wp_auto
    iapply HΦ; iexact Hlt
  rw [hlen]
  wp_auto
  wp_apply chan.wp_make2 (V := Bool) (W64 1) as %ch %γch ⟨#Hch, %_, Hoc⟩
  · ipureintro; decide
  imod start_bag (V := Bool) (fun _ => iprop(True)) _ ch γch trivial $$ Hch Hoc with #Hbag
  ipersist ctx
  ipersist cli
  ipersist b
  ipersist rev
  ipersist done
  wp_apply wp_fork_level0 $$ []
  · iintro Hworker
    wp_auto
    wp_apply checkWait.wp_proof γ cl bar kv ctx cs r hr
      $$ [$Hpkg $Hworker $Hctx $Hmd $Hkv $Hq $Hb $Hr] as %ok Hworker
    wp_apply wp_bag_send (P := fun _ : Bool => iprop(True)) $$ [$Hbag]
    · itrivial
  wp_apply Barrier.Release.wp_proofQueue bar cl go!"recipes/barrier" r
    $$ [$Pr $Hlt $Hb $Hr] as %err ⟨Hlt, -⟩
  cases err
  · wp_auto
    iapply HΦ; iexact Hlt
  wp_auto
  wp_apply wp_bag_receive (t := go.bool) γch ch (fun _ : Bool => iprop(True)) $$ [$Hbag] as %ok -
  iapply HΦ; iexact Hlt

end Perennial.EtcdGrove.recipecheck
