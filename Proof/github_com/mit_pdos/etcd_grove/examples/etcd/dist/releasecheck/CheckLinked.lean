/- Check takes the creation revision from a point read. The Lock header
   can advance while waiting, so it cannot identify the creation to retire. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.releasecheck.ElectionLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.releasecheck.RetiredLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.LockNetworkLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.UnlockNetworkLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.BeforeReleaseLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CampaignResignLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.NewLockServer

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.releasecheck

open Iris Iris.BI Iris.ProofMode Net client concurrency etcd_dist etcd_dist_client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.releasecheck

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.releasecheck.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.cache.v3.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

theorem Check.wp_proof [π : NetProtoGS]
    (c : Loc) (eps : List GoString) (t : GName) (V : WEnv GF)
    (Γ : DistView) (γ : KMNames) (hγ : γ.kv = Γ.kv)
    (hauth : Γ.auth = false) (hlm : Γ.kv.lm = .revocable)
    (hls : ∀ a b : w64, Γ.ls a = Γ.ls b → a = b)
    (hkeep : ContenderWrites γ) (hdel : ∀ k, v3lock.unlockPreserves γ k)
    (hne : eps ≠ []) (lease : w64) (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.releasecheck ∗
      levelTok 0 ∗ isNewClient c eps (tableWEnv Γ eps t V) ∗ clientNoProxy c ∗
      membersAt (Gg := hG.goose_globalGS) eps Γ ∗ auth.modeTag t auth.AuthMode.off ∗
      kvLeaseRight Γ.kv ∗ kmInv γ ∗ kmReachedAt γ (W64 1) ∗
      context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx }}
    (App (App (App (Val (@! Check)) (Val #(GoInterface.ok ctx))) (Val #c)) (Val #lease))
  {{ (ok : Bool), RET #ok; levelTok 0 }} := by
  letI : EtcdModel GF := etcdModelOfKV γ
  wp_start as ⟨Hlt, #Hcl, #Hnp, #Hm, #Ht, #HKR, #Hinv, #H1, #Hctx, #Hmd⟩
  ihave #Pl : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock $$ []
  · iPkgInit
  wp_auto
  wp_apply v3lock.NewLockServer.wp_proof c $$ [$Pl] as %sv #Hsv
  wp_apply wp_string_to_bytes go!"locks/api/mutex" as %nsl ⟨Hnsl, -⟩
  ipersist Hnsl
  generalize «$a1_ptr» = req at *
  iStructNamed «$a1»
  ipersist Name
  ipersist Lease
  wp_apply v3lock.LockServer.wp_LockNetwork sv c req eps t V Γ γ hγ hauth hlm hls
    hkeep hne nsl go!"locks/api/mutex" lease ctx cs (3 * 2 ^ 19)
    $$ [$Pl $Hlt $Hsv $Hcl $Hnp $Hm $Ht $HKR $Hinv $H1 $Name $Hnsl $Lease $Hctx $Hmd]
    as %resp %err ⟨Hlt, Hlock⟩
  · ipureintro; exact ⟨v3rpc.etcdMaxRequestBytesOk_default, by unfold v3rpc.grpcRecvBytesOk; decide⟩
  iunfold v3lock.lockReply at Hlock
  icases Hlock with (⟨%He, %key, %id, %rev, %R, %hdr, %ksl, %v, Hresp, %Hfields, Hksl, -,
    #HR, -, -, %Hfacts⟩ | %Hne)
  rotate_left
  · obtain ⟨er, rfl⟩ : ∃ er, err = GoInterface.ok er := by
      cases err with
      | nil => exact absurd rfl Hne.2
      | ok er => exact ⟨er, rfl⟩
    wp_auto
    iapply HΦ
    iframe Hlt
  subst err
  obtain ⟨-, hk⟩ := Hfields
  subst ksl
  obtain ⟨-, -, hp, heq, hlen, -⟩ := Hfacts
  iStructNamed Hresp
  ipersist Key
  ipersist Hksl
  ihave ⟨%kv, #Hkv, #Hget⟩ :=
    releasePointClient_of_new c eps (tableWEnv Γ eps t V) Γ hauth γ hγ (go!"locks/api/mutex" ++ go!"/") (by simp)
    $$ [$Hpkg $Hcl $Hnp $Hm $Hinv]
  wp_auto
  wp_apply wp_bytes_to_string v.Key' key DFrac.discard $$ [$Hksl] as -
  wp_apply wp_Get_before_unlock γ kv ctx cs _ key R hp hlen
    $$ [$Hlt $Hctx $Hmd $Hget $HR] as %before %gerr ⟨Hlt, Hres⟩
  icases Hres with (%Hne | ⟨%He, Hb⟩)
  · obtain ⟨er, rfl⟩ : ∃ er, gerr = GoInterface.ok er := by
      cases gerr with
      | nil => exact absurd rfl Hne
      | ok er => exact ⟨er, rfl⟩
    wp_auto
    iapply HΦ
    iframe Hlt
  subst gerr
  iunfold beforeUnlockReply at Hb
  icases Hb with ⟨%sl, #Hsl, Hdata⟩
  wp_auto
  icases Hdata with (%Hnil | ⟨%p, %created, %Hv, #Hps, #Hcreated, #Hlo⟩)
  · rw [Hnil]
    wp_auto
    iapply HΦ; iframe Hlt
  obtain ⟨Hlen, Hpos⟩ := Hv
  rw [Hlen]
  wp_auto
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len from by rw [Hlen]; decide)]
  wp_apply wp_load_slice_index sl (sint.Z (W64 0)) [p] DFrac.discard p (by decide) $$ [Hps] as -
  · iframe Hps; ipureintro; rfl
  generalize «$a1_ptr» = req2 at *
  iStructNamedSuffix «$a1» "U"
  ipersist KeyU
  have hsize : v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize (3 * 2 ^ 19)) key := by
    rw [heq]
    exact (sessionKey_recv go!"locks/api/mutex" id _ (by decide)).2
  wp_apply v3lock.LockServer.wp_UnlockNetwork sv c req2 v.Key' key ctx cs (3 * 2 ^ 19)
    eps (tableWEnv Γ eps t V) Γ hauth γ hγ (hdel key) created Hpos
    $$ [$Pl $Hlt $Hsv $Hcl $Hnp $Hm $Hinv $Hlo $KeyU $Hksl $Hctx $Hmd]
    as %uresp %uerr ⟨Hlt, Hres⟩
  · ipureintro; exact ⟨v3rpc.etcdMaxRequestBytesOk_default, hsize⟩
  icases Hres with (⟨%He, %uh, %uv, %m, -, -, -, Ha⟩ | %Hne)
  rotate_left
  · obtain ⟨er, rfl⟩ : ∃ er, uerr = GoInterface.ok er := by
      cases uerr with
      | nil => exact absurd rfl Hne.2
      | ok er => exact ⟨er, rfl⟩
    wp_auto
    iapply HΦ
    iframe Hlt
  subst uerr
  ihave ⟨%Hle, #Hr, Hno⟩ := unlock_retired γ (go!"locks/api/mutex" ++ go!"/") key created m $$ Ha
  wp_auto
  wp_apply checkRetired.wp_proof γ c kv ctx cs v.Key' _ key created m.revision hp hlen Hle
    $$ [$Hpkg $Hlt $Hctx $Hmd $Hksl $Hkv $Hget $Hr $Hno] as %ok Hlt
  cases ok
  · wp_auto; iapply HΦ; iframe Hlt
  wp_auto
  wp_apply checkElection.wp_proof c eps t V Γ γ hγ hauth hlm hls hkeep hne lease ctx cs
    $$ [$Hpkg $Hlt $Hcl $Hnp $Hm $Ht $HKR $Hinv $H1 $Hctx $Hmd]
    as %ok Hlt
  iapply HΦ
  iframe Hlt

end Perennial.EtcdGrove.releasecheck
