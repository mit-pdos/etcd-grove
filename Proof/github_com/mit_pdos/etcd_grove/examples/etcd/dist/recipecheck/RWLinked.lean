/- The reader shares its observed revision with the writer. Its own
   unlock permission stays with the parent through the fork. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck.WriterLinked
public import Perennial.Golang.Theory.Chan.Idioms.Bag

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipecheck

open Iris Iris.BI Iris.ProofMode Net client concurrency recipes etcd_dist etcd_dist_client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck (CheckRW)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.cache.v3.Assumptions]

theorem CheckRW.wp_proof [π : NetProtoGS]
    (cl : Loc) (eps : List GoString) (t : GName) (V : WEnv GF)
    (Γ : DistView) (hauth : Γ.auth = false) (γ : KMNames) (hγ : γ.kv = Γ.kv)
    (hW : γ.W = recipeLog) (hne : eps ≠ []) (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF))
    (hl : Γ.kv.lm = .revocable) (a : Loc) (σa : SessionNames) (ida : w64)
    (b : Loc) (σb : SessionNames) (idb : w64) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck ∗
      levelTok 0 ∗ isNewClient cl eps (tableWEnv Γ eps t V) ∗ clientNoProxy cl ∗
      membersAt (Gg := hG.goose_globalGS) eps Γ ∗ auth.modeTag t auth.AuthMode.off ∗
      kmInv γ ∗ kmReachedAt γ (W64 1) ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗
      isSession (EM := etcdModelOfKV γ) a σa cl ida ∗ isSession (EM := etcdModelOfKV γ) b σb cl idb }}
    (App (App (App (App (Val (@! CheckRW)) (Val #(GoInterface.ok ctx))) (Val #cl)) (Val #a)) (Val #b))
  {{ (ok : Bool), RET #ok; levelTok 0 }} := by
  letI : EtcdModel GF := etcdModelOfKV γ
  wp_start as ⟨Hlt, #Hcl, #Hnp, #Hms, #Ht, #Hinv, #H1, #Hctx, #Hmd, #Hsa, #Hsb⟩
  ihave #Pr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes $$ []
  · iPkgInit
  ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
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
  ihave ⟨%api, #Hfield, #HK, #Hok, #He⟩ := rwReadClient_of_new cl eps (tableWEnv Γ eps t V)
    Γ hauth γ hγ ctx cs $$ [$Hpkg $Hcl $Hnp $Hms $Hctx $Hmd]
  wp_auto
  wp_apply rwmutex_network cl eps t V Γ hauth γ hγ hW (hγ ▸ hl) hne a σa ida go!"recipes/rw" (by decide)
    $$ [$Pr $Hcl $Hnp $Hms $Ht $Hinv $H1 $Hsa] as %m ⟨Hkey, #Hmeth⟩
  iunfold rwNetMethods at Hmeth
  icases Hmeth with ⟨#Hlock, #Hunlock, -⟩
  wp_apply Hlock $$ %none %(W64 1) [$Hlt $Hkey $Hlo] as %err ⟨Hlt, Hres⟩
  cases err
  · wp_auto
    iapply HΦ; iexact Hlt
  iunfold rwNetResult at Hres
  icases Hres with (⟨-, %ek, %st, %A, Hkey, -, #HA, -⟩ | ⟨%Hne, -⟩)
  rotate_left
  · exact False.elim (Hne rfl)
  wp_auto
  wp_apply (EtcdGrove.WithPrefix.wp_proof EtcdGrove.getPrefix.wp_proof) as %f #Hf
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %al ⟨Hal, -⟩
  ipersist Hal
  ihave #Hopts := optsAt_single (GF := GF) _ f withPrefixM $$ [Hal Hf]
  · iframe #
  (try wp_auto)
  wp_apply wp_Get_prefix api γ go!"recipes/rw/read/" (by decide) ctx cs _ A
    $$ [$Pc $Hlt $HK $Hinv $Hok $He $Hopts $HA] as %resp %err ⟨Hlt, -, Hread⟩
  · ipureintro; decide
  cases err
  · wp_auto
    wp_apply Hunlock $$ %ek %st %A [$Hlt $Hkey $HA] as %_ ⟨Hlt, -⟩
    iapply HΦ; iexact Hlt
  icases Hread with (%Hne | ⟨-, Hprefix⟩)
  · exact False.elim (Hne rfl)
  iunfold prefixRead at Hprefix
  icases Hprefix with ⟨%R, %_, %sl, %_, #Hrev, #HR, -, #Hsl, -⟩
  iunfold getRespRev at Hrev
  icases Hrev with ⟨%hdr, #Hhdr, -, #Hrf⟩
  wp_auto
  wp_if_destruct
  · wp_apply Hunlock $$ %ek %st %A [$Hlt $Hkey $HA] as %_ ⟨Hlt, -⟩
    iapply HΦ; iexact Hlt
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
    wp_apply checkWriter.wp_proof cl eps t V Γ hauth γ hγ hW hne ctx cs hl b σb idb R
      $$ [$Hpkg $Hworker $Hcl $Hnp $Hms $Ht $Hinv $H1 $Hctx $Hmd $Hsb $HR] as %ok Hworker
    wp_apply wp_bag_send (P := fun _ : Bool => iprop(True)) $$ [$Hbag]
    · itrivial
  wp_apply Hunlock $$ %ek %st %A [$Hlt $Hkey $HA] as %uerr ⟨Hlt, -⟩
  cases uerr
  · wp_auto
    iapply HΦ; iexact Hlt
  wp_auto
  wp_apply wp_bag_receive (t := go.bool) γch ch (fun _ : Bool => iprop(True)) $$ [$Hbag] as %ok -
  iapply HΦ; iexact Hlt

end Perennial.EtcdGrove.recipecheck
