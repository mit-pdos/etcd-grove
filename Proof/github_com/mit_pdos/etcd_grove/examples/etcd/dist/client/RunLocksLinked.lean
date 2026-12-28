/- The two competing sessions of RunLocks. Both sessions revoke their leases at close. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunLocks
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.LocksLease
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.releasecheck.CheckLinked

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ContendLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ContenderGetLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.SessionStartLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.SessionCloseLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.checked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ended
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Link
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Proof.context.WithTimeoutBackground
public import Proof.go_uber_org.zap.NewNop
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

theorem locksPairOptions (sl : GoSlice) (f₁ f₂ : GoFunc) (g₁ g₂ : SessionOpts → SessionOpts) :
    sl ↦*□ [f₁, f₂] ∗ sessionOptSpec f₁ g₁ ∗ sessionOptSpec f₂ g₂ ⊢
      sessOptsAt (GF := GF) sl [g₁, g₂] := by
  iintro ⟨#Hsl, #Hf1, #Hf2⟩
  iunfold sessOptsAt
  iexists [f₁, f₂]
  iframe Hsl
  isplitr
  · ipureintro; rfl
  imodintro
  iintro %i %f %g %Hfi %Hgi
  rcases i with _ | _ | i
  · simp at Hfi Hgi; subst Hfi; subst Hgi; iexact Hf1
  · simp at Hfi Hgi; subst Hfi; subst Hgi; iexact Hf2
  · simp at Hfi

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk]
variable [HasExt Fs.fsExt] [HasExt idIssueExt] [HasExt netExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [pkg : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [cn : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

/-- Deferred Close uses the client and the same history invariant as the contest. -/
abbrev locksClose [π : NetProtoGS] (Γ : DistView) (γ : KMNames) (eps : List GoString) : Prop :=
  ∀ (cl s : Loc) (σ : SessionNames) (id : w64) (V : WEnv GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency ∗
    levelTok 0 ∗ isSession (EM := etcdModelOfKV γ) s σ cl id ∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isPkgInit (PROP := IProp GF) pkg_id.context ∗
    isNewClient cl eps V ∗ clientNoProxy cl ∗ membersAt (Gg := hG.goose_globalGS) eps Γ ∗
    kmInv γ }}
    (App (Val (s @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.concurrency.Session.ty @!! go!"Close")) (Val #()))
  {{ (err : GoInterface), RET #err; levelTok 0 }}

set_option hygiene false in
local macro "finishLocksClient" : tactic => `(tactic| (
  wp_apply Hcancel
  (try wp_auto)
  wp_apply client.v3.Client.wp_Close as %ce -
  · iframe #
  (try wp_auto)
  iapply HΦ; iframe Hlt
))

set_option hygiene false in
local macro "finishLocksSessions" : tactic => `(tactic| (
  wp_apply (hClose cl b σb idb W) $$ [$(frameH `Hlt) $(frameH `Hsb)] as %bec Hlt
  · iframe #
  (try wp_auto)
  wp_apply (hClose cl a σa ida W) $$ [$(frameH `Hlt) $(frameH `Hsa)] as %aec Hlt
  · iframe #
  (try wp_auto)
  finishLocksClient
))

set_option maxHeartbeats 4200000 in
/-- Conditional safety of the translated RunLocks body. The equal-ID branch
returns before allocating the two contests. In the distinct-ID branch both
sessions race on each prefix. Each successful handoff checks both fences
before releasing its own claim. If both sessions succeed, the first lease
also drives the lock and election RPC checks before deferred cleanup. -/
theorem RunLocks.wp_proofSessions [π : NetProtoGS] (Γ : DistView) (γ : KMNames)
    (eps : GoSlice) (addrs : List GoString) (V : WEnv GF)
    (Htb : threadBound GF ≤ 2 ^ 30) (hpl : plainEndpoints addrs) (hne : addrs ≠ [])
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (hauth : Γ.auth = false) (hlm : Γ.kv.lm = .revocable)
    (hinj : ∀ a b : w64, Γ.ls a = Γ.ls b → a = b) (hγ : γ.kv = Γ.kv)
    (P : GoString → Prop) (hW : γ.W = onePutLog P)
    (hM : ∀ k, lockPrefix <+: k → P k) (hE : ∀ k, electionPrefix <+: k → P k)
    (hClose : locksClose (GF := GF) (hG := hG) Γ γ addrs) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ eps ↦*□ addrs ∗ membersAt (Gg := hG.goose_globalGS) addrs Γ ∗
      kvLeaseRight Γ.kv ∗ kmInv γ ∗ kmReachedAt γ (W64 1) }}
      (App (Val (@! client.RunLocks)) (Val #eps))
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
    finishLocksClient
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
    finishLocksClient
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
    finishLocksSessions
  (try wp_auto)

  -- Each participant gets one turn at each fence. The mutex protects the
  -- first report regardless of which session gets there first.
  let ids := fun b : Bool => if b then idb else ida
  have hd : ids false ≠ ids true := Hif
  have hl : γ.kv.lm = .revocable := hγ ▸ hlm
  ihave ⟨%api, #Hkc⟩ := kvClient_of_new cl addrs W Γ $$ [$Hnc $Hnp $Hms]
  ihave #Hkv : isKv (GF := GF) api γ.kv false $$ []
  · rw [hγ]
    iapply isKv_of_kvClientAt cl api addrs W Γ hauth $$ Hkc
  ihave #Hmc := locksClient_of_new hAs cl addrs tg V Γ hauth γ hγ P hW hl lockPrefix
    (by decide) hne $$ [$Pc $Ppb $Pctx $Prpc $Hnc $Hnp $Hms $Htg $Hinv $H1]
  ihave #Hec := locksClient_of_new hAs cl addrs tg V Γ hauth γ hγ P hW hl electionPrefix
    (by decide) hne $$ [$Pc $Ppb $Pctx $Prpc $Hnc $Hnp $Hms $Htg $Hinv $H1]
  imod isFencePair_alloc ids lockPrefix «$r0_ptr» ⊤ $$ «$r0» with ⟨%mn, #Hlm, Hma, Hmb⟩
  imod isFencePair_alloc ids electionPrefix «$r1_ptr» ⊤ $$ «$r1» with ⟨%en, #Hle, Hea, Heb⟩
  wp_apply chan.wp_make1 (V := Bool) as %ch %γch ⟨#Hch, %_, Hoc⟩
  let elt : Int → Bool → IProp GF := fun _ _ => iprop(True)
  imod start_spsc ch elt (fun _ => iprop(False)) γch $$ Hch [Hoc]
    with ⟨%sp, #Hsp, Hprod, Hcons⟩
  · ileft; iexact Hoc
  (try wp_auto)
  ipersist ctx
  ipersist a
  ipersist locks
  ipersist leaders
  ipersist done
  -- The child takes the first session and its two turns. The parent
  -- keeps the second pair of turns and receives the child’s result.
  wp_apply wp_fork_level0 $$ [Hma Hea Hprod]
  · iintro Hworker
    (try wp_auto)
    wp_apply (wp_contend cl api a «$r0_ptr» «$r1_ptr» addrs W Γ ci cd γ σa P
      mn en ids false go!"a" hW hM hE hd (by decide)) $$ [$Hworker $Hma $Hea] as %ok Hworker
    · iframe #
      iExactEq Hsa; rfl
    (try wp_auto)
    wp_apply wp_spsc_send sp ch elt (fun _ => iprop(False)) [] ok $$ [$Hprod] as -
    · iframe #
    (try wp_auto)
    iframe Hworker
  (try wp_auto)
  wp_apply (wp_contend cl api b «$r0_ptr» «$r1_ptr» addrs W Γ ci cd γ σb P
    mn en ids true go!"b" hW hM hE hd (by decide)) $$ [$Hlt $Hmb $Heb] as %okb Hlt
  · iframe #
    iExactEq Hsb; rfl
  (try wp_auto)
  wp_apply wp_spsc_receive sp ch elt (fun _ => iprop(False)) []
    $$ [$Hsp $Hcons] as %oka %recv -
  (try wp_auto)
  cases oka <;> cases okb
  all_goals (try wp_auto)
  rotate_left 3
  · wp_apply (Session.wp_Lease a σa cl ida) $$ [$Pn $Hsa]
    (try wp_auto)
    ihave #Pcheck : isPkgInit (PROP := IProp GF)
        pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.releasecheck $$ []
    · iPkgInit
    wp_apply (EtcdGrove.releasecheck.Check.wp_proof cl addrs tg V Γ γ hγ hauth hlm hinj
      (ContenderWrites.of_fence γ P hW) (v3lock.unlockPreserves_of_fence γ P hW) hne ida ci cd)
      $$ [$Pcheck $Hlt $Hnc $Hnp $Hms $Htg $HKR $Hinv $H1 $Hctx $Hmd] as %ok Hlt
    cases ok
    all_goals
      (try wp_auto)
      first | wp_apply ended.wp_proof as %r - | wp_apply checked.wp_proof as %r -
      (try wp_auto)
      finishLocksSessions
  all_goals
    wp_apply ended.wp_proof as %r -
    (try wp_auto)
    finishLocksSessions

/-- Keys covered by the ownership proof for the two contests. -/
def contestKey (k : GoString) : Prop := lockPrefix <+: k ∨ electionPrefix <+: k

/-- Each explicit revoke gets its own authorization from the contenders'
invariant, even if expiration has raced with Close. -/
theorem wp_locksClose [π : NetProtoGS] (Γ : DistView) (γ : KMNames) (addrs : List GoString)
    (ha : Γ.auth = false) (hl : Γ.kv.lm = .revocable)
    (hk : γ.kv = Γ.kv)
    (hrev : ∀ id (σ : KVState), γ.W σ.changes → γ.W (kvOpStep (.leaseRevoke id) σ).changes)
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) :
    locksClose (GF := GF) (hG := hG) Γ γ addrs := by
  intro cl s σ id V
  letI : EtcdModel GF := etcdModelOfKV γ
  iintro %Φ ⟨#Pn, Hlt, #Hs, #Pc, #Pctx, #Hcl, #Hnp, #Hm, #Hinv⟩ HΦ
  ihave #Hrev := sessionRevokeClient_of_new cl addrs V Γ γ id (hrev id) hk
    (revokeTable_of_revocable Γ ha hl) hAs $$ [$Pc $Pctx $Hcl $Hnp $Hm $Hinv]
  iapply Session.Close.wp_proofRevoke Session.Orphan.wp_proof s σ cl id $$ [Hlt]
  · iframe Pn Hlt Hs Hrev
  inext
  iintro %err ⟨Hlt, -⟩
  iapply HΦ
  iexact Hlt

/-- Consume the unique KV half once, then derive both lease and transaction
rights from the same invariant. No other writer can access these keys. -/
theorem wp_RunLocks :
    RunLocks.spec (GF := GF) (hG := hG) := by
  intro π eps addrs hV htb hpl hAs
  iintro %Φ ⟨#Hp, Hlt, #Heps, Hsh⟩ HΦ
  iunfold locksShare at Hsh
  icases Hsh with ⟨%Γ, %σ, %γs, %Hview, #Hms, #Hh, Hkv⟩
  obtain ⟨ha, hl, hi, hc, hσ⟩ := Hview
  imod (kmInv_alloc_half Γ.kv γs σ (onePutLog contestKey) (by rw [hc]; exact onePutLog_init contestKey) hσ)
    $$ [$Hh $Hkv] with ⟨%γ, %Hγ, #Hinv, #Hlb⟩
  ihave #Hright : kvLeaseRight (GF := GF) Γ.kv $$ []
  · rw [← Hγ.1]
    iapply locksLeaseRight γ contestKey Hγ.2 $$ Hinv
  ihave #H1 : kmReachedAt (GF := GF) γ (W64 1) $$ []
  · unfold kmReachedAt
    iexists σ.changes
    iframe Hlb
    ipureintro; rw [hc]; decide
  iapply RunLocks.wp_proofSessions Γ γ eps addrs (Classical.choice hV) htb hpl hpl.1 hAs
    ha hl hi Hγ.1 contestKey Hγ.2 (fun _ => Or.inl) (fun _ => Or.inr)
    (wp_locksClose Γ γ addrs ha hl Hγ.1
      (by rw [Hγ.2]; exact fun id => onePutLog_step contestKey (.leaseRevoke id) trivial) hAs) $$ [Hlt] HΦ
  iframe Hlt
  iframe #

end Perennial.EtcdGrove.etcd_dist_client
