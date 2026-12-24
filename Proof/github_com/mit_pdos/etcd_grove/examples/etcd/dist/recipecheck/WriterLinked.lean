/- Writer Lock must clear earlier readers. Later readers can already
   be queued when we inspect the prefix. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck.AllNewerLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RWMutexGenerationLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RWSessionNetworkLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KVCallsDist
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.PrefixClearLinked
public import Proof.context.Link

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipecheck

open Iris Iris.BI Iris.ProofMode Net client concurrency recipes etcd_dist etcd_dist_client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck (checkWriter)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [HasExt idIssueExt] [HasExt netExt]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- Both prefix reads go to the same KV model as the mutex methods. -/
theorem rwReadClient_of_new [π : NetProtoGS] (cl : Loc) (eps : List GoString) (V : WEnv GF)
    (Γ : DistView) (hauth : Γ.auth = false) (γ : KMNames) (hγ : γ.kv = Γ.kv)
    (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck ∗
      isNewClient cl eps V ∗ clientNoProxy cl ∗ membersAt (Gg := hG.goose_globalGS) eps Γ ∗
      context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ⊢
      ∃ api : Loc, clientKVAddr cl ↦□ GoInterface.ok (kvIfaceOf api) ∗
        isKv api γ.kv false ∗ ctxOk ctx cs ∗ ctxErrClient ctx cs := by
  have hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty :=
    Or.inr (by go_type_set)
  iintro ⟨#Hpkg, #Hcl, #Hnp, #Hms, #Hctx, #Hmd⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hall := client.ctxErrClientAllW_of context.wp_ErrAny hAs $$ Pctx
  iunfold client.ctxErrClientAllW at Hall
  ihave #He := Hall $$ %ctx %cs Hctx
  ihave #Hok := ctxOk_of_isContext ctx cs $$ [$Hctx $Hmd]
  ihave ⟨%api, #Hapi⟩ := kvClient_of_new cl eps V Γ $$ [$Hcl $Hnp $Hms]
  ihave #HK := isKv_of_kvClientAt cl api eps V Γ hauth $$ Hapi
  iunfold kvClientAt at Hapi
  icases Hapi with ⟨-, -, #Hfield, -⟩
  iexists api
  rw [hγ]
  iframe HK Hok He
  iexact Hfield

variable [HasExt reflectExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck.Assumptions]
variable [go_etcd_io.etcd.cache.v3.Assumptions]

theorem checkWriter.wp_proof [π : NetProtoGS]
    (cl : Loc) (eps : List GoString) (t : GName) (V : WEnv GF)
    (Γ : DistView) (hauth : Γ.auth = false) (γ : KMNames) (hγ : γ.kv = Γ.kv)
    (hW : γ.W = recipeLog) (hne : eps ≠ []) (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF))
    (hl : Γ.kv.lm = .revocable) (b : Loc) (σb : SessionNames) (idb before : w64) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck ∗
      levelTok 0 ∗ isNewClient cl eps (tableWEnv Γ eps t V) ∗ clientNoProxy cl ∗
      membersAt (Gg := hG.goose_globalGS) eps Γ ∗ auth.modeTag t auth.AuthMode.off ∗
      kmInv γ ∗ kmReachedAt γ (W64 1) ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗
      isSession (EM := etcdModelOfKV γ) b σb cl idb ∗ etcdReached (EM := etcdModelOfKV γ) before }}
    (App (App (App (App (Val (@! checkWriter)) (Val #(GoInterface.ok ctx))) (Val #cl)) (Val #b)) (Val #before))
  {{ (ok : Bool), RET #ok; levelTok 0 }} := by
  letI : EtcdModel GF := etcdModelOfKV γ
  wp_start as ⟨Hlt, #Hcl, #Hnp, #Hms, #Ht, #Hinv, #H1, #Hctx, #Hmd, #Hsb, #Hbefore⟩
  ihave #Pr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes $$ []
  · iPkgInit
  ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave ⟨%api, #Hfield, #HK, #Hok, #He⟩ := rwReadClient_of_new cl eps (tableWEnv Γ eps t V)
    Γ hauth γ hγ ctx cs $$ [$Hpkg $Hcl $Hnp $Hms $Hctx $Hmd]
  wp_auto
  wp_apply rwmutex_network cl eps t V Γ hauth γ hγ hW (hγ ▸ hl) hne b σb idb go!"recipes/rw" (by decide)
    $$ [$Pr $Hcl $Hnp $Hms $Ht $Hinv $H1 $Hsb] as %m ⟨Hkey, #Hmeth⟩
  iunfold rwNetMethods at Hmeth
  icases Hmeth with ⟨-, -, #Hlock, #Hunlock⟩
  wp_apply Hlock $$ %none %before [$Hlt $Hkey $Hbefore] as %err ⟨Hlt, Hres⟩
  cases err
  · wp_auto
    iapply HΦ; iexact Hlt
  iunfold rwNetResult at Hres
  icases Hres with (⟨-, %ek, %st, %B, Hkey, #Hcr, #HB, #Hheld, %Hfloor⟩ | ⟨%Hne, -⟩)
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
  wp_apply wp_Get_prefix api γ go!"recipes/rw/read/" (by decide) ctx cs _ B
    $$ [$Pc $Hlt $HK $Hinv $Hok $He $Hopts $HB] as %resp %err ⟨Hlt, -, Hread⟩
  · ipureintro; decide
  cases err
  · wp_auto
    wp_apply Hunlock $$ %ek %st %B [$Hlt $Hkey $HB] as %uerr ⟨Hlt, -⟩
    cases uerr <;> wp_auto <;> iapply HΦ <;> iexact Hlt
  icases Hread with (%Hne | ⟨-, Hprefix⟩)
  · exact False.elim (Hne rfl)
  ihave Hread : prefixRead (readerPrefix (go!"recipes/rw" ++ go!"/")) B resp $$ [Hprefix]
  · iExactEq Hprefix; rfl
  iapply fupd_wp
  imod reader_mod_gt_floor_of_prefix γ hW (go!"recipes/rw" ++ go!"/") st.key idb before st.rev B resp
    Hfloor.1 $$ [$Hinv $Hcr $Hheld $Hread] with ⟨%sl, %vs, %s, #Hsl, #Hps, #Hvals, %Hnew⟩
  imodintro
  wp_auto
  wp_apply allNewer.wp_proof sl vs s before Hnew.1 Hnew.2 $$ [$Hpkg $Hlt $Hps $Hvals] as Hlt
  wp_apply Hunlock $$ %ek %st %B [$Hlt $Hkey $HB] as %uerr ⟨Hlt, -⟩
  cases uerr <;> wp_auto <;> iapply HΦ <;> iexact Hlt

end Perennial.EtcdGrove.recipecheck
