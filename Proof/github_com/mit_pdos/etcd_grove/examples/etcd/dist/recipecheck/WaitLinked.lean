/- A successful Wait excludes the generation observed before the race.
   A new Hold between Wait and the point read is allowed. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.BarrierGenerationLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.BarrierNetworkLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipecheck

open Iris Iris.BI Iris.ProofMode client concurrency recipes
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck (checkWait)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [HasExt reflectExt]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck.Assumptions]

theorem checkWait.wp_proof (γ : KMNames) (cl b : Loc) (kv ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (before : w64) (hbefore : 0 ≤ sint.Z before) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck ∗
      levelTok 0 ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗
      clientKVAddr cl ↦□ GoInterface.ok kv ∗ isQueueKV (EM := etcdModelOfKV γ) kv go!"recipes/barrier" ∗
      isBarrierQueue (EM := etcdModelOfKV γ) b cl go!"recipes/barrier" ∗
      etcdReached (EM := etcdModelOfKV γ) before }}
    (App (App (App (App (Val (@! checkWait)) (Val #(GoInterface.ok ctx))) (Val #cl)) (Val #b)) (Val #before))
  {{ (ok : Bool), RET #ok; levelTok 0 }} := by
  letI : EtcdModel GF := etcdModelOfKV γ
  wp_start as ⟨Hlt, #Hctx, #Hmd, #Hkv, #Hq, #Hb, #Hbefore⟩
  ihave #Pr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes $$ []
  · iPkgInit
  wp_auto
  wp_apply Barrier.Wait.wp_proofQueue b cl go!"recipes/barrier" before
    $$ [$Pr $Hlt $Hb $Hbefore] as %err ⟨Hlt, Hwait⟩
  · ipureintro; exact hbefore
  icases Hwait with (⟨%He, %r, #Hr, Ha, %Hle⟩ | %Hne)
  rotate_left
  · cases err with
    | nil => exact absurd rfl Hne
    | ok _ => wp_auto; iapply HΦ; iexact Hlt
  subst err
  wp_auto
  wp_apply wp_Get_after_wait kv ctx cs go!"recipes/barrier" before r (by decide) Hle
    $$ [$Hlt $Hctx $Hmd $Hq $Hr $Ha] as %resp %err ⟨Hlt, Hres⟩
  icases Hres with (%Hne | ⟨%He, Hgen⟩)
  · cases err with
    | nil => exact absurd rfl Hne
    | ok _ => wp_auto; iapply HΦ; iexact Hlt
  subst err
  iunfold barrierGeneration at Hgen
  icases Hgen with ⟨%s, #Hs, Hdata⟩
  wp_auto
  icases Hdata with (%Hnil | ⟨%p, %created, #Hps, #Hcr, %Hv⟩)
  · rw [Hnil]
    wp_auto
    iapply HΦ; iexact Hlt
  obtain ⟨Hlen, Hnew⟩ := Hv
  rw [Hlen]
  wp_auto
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z s.len from by rw [Hlen]; decide)]
  wp_apply wp_load_slice_index s (sint.Z (W64 0)) [p] DFrac.discard p (by decide) $$ [Hps] as -
  · iframe Hps; ipureintro; rfl
  rw [decide_eq_false (Int.not_le.mpr Hnew)]
  wp_auto
  iapply HΦ; iexact Hlt

end Perennial.EtcdGrove.recipecheck
