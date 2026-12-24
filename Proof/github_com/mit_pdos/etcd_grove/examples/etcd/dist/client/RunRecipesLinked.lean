/- Both sessions close against the same history as the queue and reader/writer operations. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunLocksLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RecipeLease
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck.CheckLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck.RWLinked
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunRecipes
public import Proof.go_etcd_io.raft.v3.FrameH

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net concurrency etcd_dist etcd_dist.view
open EtcdGrove.client go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

local instance (f : GoFunc) (g : SessionOpts → SessionOpts) :
    Persistent (sessionOptSpec (GF := GF) f g) := by
  unfold sessionOptSpec; infer_instance

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk]
variable [HasExt Fs.fsExt] [HasExt idIssueExt] [HasExt netExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [pkg : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [cn : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

open recipes

set_option hygiene false in
local macro "finishRecipesClient" : tactic => `(tactic| (
  wp_apply Hcancel
  (try wp_auto)
  wp_apply client.v3.Client.wp_Close as %ce -
  · iframe #
  (try wp_auto)
  iapply HΦ; iframe Hlt
))

set_option hygiene false in
local macro "finishRecipesSessions" : tactic => `(tactic| (
  wp_apply (hClose cl b σb idb W) $$ [$(frameH `Hlt) $(frameH `Hsb)] as %bec Hlt
  · iframe #
  (try wp_auto)
  wp_apply (hClose cl a σa ida W) $$ [$(frameH `Hlt) $(frameH `Hsa)] as %aec Hlt
  · iframe #
  (try wp_auto)
  finishRecipesClient
))

set_option maxHeartbeats 4200000 in
theorem RunRecipes.wp_proofSessions [π : NetProtoGS] (Γ : DistView) (γ : KMNames)
    (eps : GoSlice) (addrs : List GoString) (V : WEnv GF)
    (Htb : threadBound GF ≤ 2 ^ 30) (hpl : plainEndpoints addrs) (hne : addrs ≠ [])
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (hauth : Γ.auth = false) (hlm : Γ.kv.lm = .revocable)
    (hinj : ∀ a b : w64, Γ.ls a = Γ.ls b → a = b) (hγ : γ.kv = Γ.kv)
    (hW : γ.W = recipeLog)
    (hClose : locksClose (GF := GF) (hG := hG) Γ γ addrs) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ eps ↦*□ addrs ∗ membersAt (Gg := hG.goose_globalGS) addrs Γ ∗
      kvLeaseRight Γ.kv ∗ kmInv γ ∗ kmReachedAt γ (W64 1) }}
      (App (Val (@! client.RunRecipes)) (Val #eps))
    {{ (r : client.Result), RET #r; levelTok 0 }} := by
  letI : EtcdModel GF := etcdModelOfKV γ
  have wp_new : newClient.spec (GF := GF) (hG := hG) :=
    newClient.wp_proof zap.NewNop.wp_proof EtcdGrove.etcdstart.wp_NewClients
  wp_start as ⟨Hlt, #Heps, #Hms, #HKR, #Hinv, #H1⟩
  ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pn : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency $$ []
  · iPkgInit
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Prpc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  ihave #Pio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  imod (auth.modeTag_alloc (GF := GF) auth.AuthMode.off) with ⟨%tg, #Htg⟩
  let W := tableWEnv Γ addrs tg V
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply (wp_new eps addrs W Htb hpl) $$ [$Hlt $Heps] as %cl %cerr ⟨Hlt, Hcl⟩
  icases Hcl with (⟨%Hcerr, #Hnc, -, #Hnp, -⟩ | %Hcfail)
  rotate_left
  · obtain ⟨Hcerr, -⟩ := Hcfail
    cases cerr with
    | nil => exact absurd rfl Hcerr
    | ok ei => ?_
    (try wp_auto)
    wp_apply ended.wp_proof as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst Hcerr
  ihave #Hcore := isNewClient_close cl addrs W $$ Hnc
  ihave ⟨%cx, #Hstart⟩ := sessionStartClient_of_new cl addrs W Γ hauth hlm hinj hAs
    $$ [$Pc $Pio $Pctx $Hnc $Hnp $Hms $HKR]
  (try wp_auto)
  wp_apply context.wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg context.WithTimeoutBackground.wp_proof context.wp_ErrAny hAs _)
    $$ [] as %ci %cd %cancel ⟨#Hcancel, -, #Hce, #Hctx, #Hmd⟩
  (try wp_auto)
  wp_apply concurrency.wp_WithContext $$ [$Pn] as %f1 #Hf1
  (try wp_auto)
  wp_apply concurrency.wp_WithTTL $$ [$Pn] as %f2 #Hf2
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoFunc) [f1, f2]
  isplitr
  · ipureintro; rfl
  iintro %slp ⟨Hsl, -⟩
  ipersist Hsl
  ihave #Hopts := locksPairOptions _ f1 f2 _ _ $$ [$Hsl $Hf1 $Hf2]
  (try wp_auto)
  wp_apply wp_newSession_kv γ cl cx _ [withContextM (GoInterface.ok ci), withTTLM (W64 2)] ci cd
    $$ [$Pn $Hlt $Hstart $Hctx $Hmd] as %a %aerr ⟨Hlt, Ha⟩
  · isplitr
    · iExactEq Hopts; rfl
    ipureintro; rfl
  icases Ha with (%Ha | ⟨%Ha, %σa, %ida, #Hsa, -⟩)
  · obtain ⟨-, Hae⟩ := Ha
    cases aerr with
    | nil => exact absurd rfl Hae
    | ok ei => ?_
    (try wp_auto)
    wp_apply ended.wp_proof as %r -
    (try wp_auto)
    finishRecipesClient
  obtain ⟨rfl, -⟩ := Ha
  (try wp_auto)
  wp_apply concurrency.wp_WithContext $$ [$Pn] as %f3 #Hf3
  (try wp_auto)
  wp_apply concurrency.wp_WithTTL $$ [$Pn] as %f4 #Hf4
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoFunc) [f3, f4]
  isplitr
  · ipureintro; rfl
  iintro %slq ⟨Hsq, -⟩
  ipersist Hsq
  ihave #Hopts2 := locksPairOptions _ f3 f4 _ _ $$ [$Hsq $Hf3 $Hf4]
  (try wp_auto)
  wp_apply wp_newSession_kv γ cl cx _ [withContextM (GoInterface.ok ci), withTTLM (W64 2)] ci cd
    $$ [$Pn $Hlt $Hstart $Hctx $Hmd] as %b %berr ⟨Hlt, Hb⟩
  · isplitr
    · iExactEq Hopts2; rfl
    ipureintro; rfl
  icases Hb with (%Hb | ⟨%Hb, %σb, %idb, #Hsb, -⟩)
  · obtain ⟨-, Hbe⟩ := Hb
    cases berr with
    | nil => exact absurd rfl Hbe
    | ok ei => ?_
    (try wp_auto)
    wp_apply ended.wp_proof as %r -
    (try wp_auto)
    wp_apply (hClose cl a σa ida W) $$ [$Hlt $Hsa] as %aec Hlt
    · iframe #
    (try wp_auto)
    finishRecipesClient
  obtain ⟨rfl, -⟩ := Hb
  (try wp_auto)
  wp_apply (Session.wp_Lease a σa cl ida) $$ [$Pn $Hsa]
  (try wp_auto)
  wp_apply (Session.wp_Lease b σb cl idb) $$ [$Pn $Hsb]
  (try wp_auto)
  wp_if_destruct
  · (try wp_auto)
    wp_apply ended.wp_proof as %r -
    (try wp_auto)
    finishRecipesSessions
  (try wp_auto)


  ihave #Pcheck : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck $$ []
  · iPkgInit
  wp_apply (EtcdGrove.recipecheck.Check.wp_proof cl addrs tg V Γ hauth γ hγ hW hne ci cd)
    $$ [$Pcheck $Hlt $Hnc $Hnp $Hms $Htg $Hinv $H1 $Hctx $Hmd] as %ok Hlt
  cases ok
  · wp_auto
    wp_apply ended.wp_proof as %r -
    (try wp_auto)
    finishRecipesSessions
  wp_auto
  wp_apply (EtcdGrove.recipecheck.CheckRW.wp_proof cl addrs tg V Γ hauth γ hγ hW hne ci cd
    hlm a σa ida b σb idb)
    $$ [$Pcheck $Hlt $Hnc $Hnp $Hms $Htg $Hinv $H1 $Hctx $Hmd $Hsa $Hsb] as %ok Hlt
  cases ok
  all_goals
    (try wp_auto)
    first | wp_apply ended.wp_proof as %r - | wp_apply checked.wp_proof as %r -
    (try wp_auto)
    finishRecipesSessions

/-- Consume the unique KV half once, then derive both lease and transaction
rights from the same invariant. No other writer can access these keys. -/
theorem wp_RunRecipes :
    RunRecipes.spec (GF := GF) (hG := hG) := by
  intro π eps addrs hV htb hpl hAs
  iintro %Φ ⟨#Hp, Hlt, #Heps, Hsh⟩ HΦ
  iunfold locksShare at Hsh
  icases Hsh with ⟨%Γ, %σ, %γs, %Hview, #Hms, #Hh, Hkv⟩
  obtain ⟨ha, hl, hi, hc, hσ⟩ := Hview
  imod (kmInv_alloc_half Γ.kv γs σ recipeLog (by rw [hc]; exact recipeLog_init) hσ)
    $$ [$Hh $Hkv] with ⟨%γ, %Hγ, #Hinv, #Hlb⟩
  ihave #Hright : kvLeaseRight (GF := GF) Γ.kv $$ []
  · rw [← Hγ.1]
    iapply recipeLeaseRight γ Hγ.2 $$ Hinv
  ihave #H1 : kmReachedAt (GF := GF) γ (W64 1) $$ []
  · unfold kmReachedAt
    iexists σ.changes
    iframe Hlb
    ipureintro; rw [hc]; decide
  iapply RunRecipes.wp_proofSessions Γ γ eps addrs (Classical.choice hV) htb hpl hpl.1 hAs
    ha hl hi Hγ.1 Hγ.2
    (wp_locksClose Γ γ addrs ha hl Hγ.1
      (by rw [Hγ.2]; exact recipeLog_revoke) hAs) $$ [Hlt] HΦ
  iframe Hlt
  iframe #

end Perennial.EtcdGrove.etcd_dist_client
