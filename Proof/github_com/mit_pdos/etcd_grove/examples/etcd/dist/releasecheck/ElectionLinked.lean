/- Use one networked client for the whole election. The key to check is
   the campaign's own creation, even if Leader saw a later term. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.releasecheck.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.releasecheck.RetiredLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.releasecheck.ProclaimLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CampaignNetworkLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CampaignResignLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ResumeNetworkLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.LeaderNetworkLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.NewElectionServer

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.releasecheck

open Iris Iris.BI Iris.ProofMode Net client concurrency etcd_dist etcd_dist_client v3election
open go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.releasecheck (checkElection)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.releasecheck.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.cache.v3.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

set_option maxHeartbeats 3200000 in
theorem checkElection.wp_proof [π : NetProtoGS]
    (c : Loc) (eps : List GoString) (t : GName) (V : WEnv GF)
    (Γ : DistView) (γ : KMNames) (hγ : γ.kv = Γ.kv)
    (hauth : Γ.auth = false) (hlm : Γ.kv.lm = .revocable)
    (hls : ∀ a b : w64, Γ.ls a = Γ.ls b → a = b)
    (hkeep : ContenderWrites γ) (hne : eps ≠ [])
    (lease : w64) (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.releasecheck ∗
      levelTok 0 ∗ isNewClient c eps (tableWEnv Γ eps t V) ∗
      clientNoProxy c ∗ membersAt (Gg := hG.goose_globalGS) eps Γ ∗ auth.modeTag t auth.AuthMode.off ∗
      kvLeaseRight Γ.kv ∗ kmInv γ ∗ kmReachedAt γ (W64 1) ∗
      context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx }}
    (App (App (App (Val (@! checkElection)) (Val #(GoInterface.ok ctx))) (Val #c)) (Val #lease))
  {{ (ok : Bool), RET #ok; levelTok 0 }} := by
  letI : EtcdModel GF := etcdModelOfKV γ
  wp_start as ⟨Hlt, #Hcl, #Hnp, #Hm, #Ht, #Hright, #Hinv, #H1, #Hctx, #Hmd⟩
  ihave #Pe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election $$ []
  · iPkgInit
  wp_auto
  wp_apply NewElectionServer.wp_proof c as %sv #Hsv
  wp_apply wp_string_to_bytes go!"locks/api/election" as %nsl ⟨Hname, -⟩
  ipersist Hname
  wp_apply wp_string_to_bytes go!"first" as %fsl ⟨Hfirst, -⟩
  ipersist Hfirst
  have hcfg := v3rpc.etcdMaxRequestBytesOk_default
  have hname : (go!"locks/api/election").length + 18 ≤ v3rpc.etcdMaxRecvMsgSize (3 * 2 ^ 19) := by decide
  generalize «$a1_ptr» = req at *
  iStructNamed «$a1»
  ipersist Name
  ipersist Lease
  ipersist Value
  wp_apply (ElectionServer.wp_Campaign_network sv c req eps t V Γ γ hγ hauth hlm hls hkeep hne
    nsl fsl go!"locks/api/election" go!"first" lease ctx cs (3 * 2 ^ 19)) $$ [Hlt] as %won %er ⟨Hlt, Hwon⟩
  · iframe # ∗
    ipureintro
    exact ⟨hcfg, by unfold v3rpc.grpcRecvBytesOk; decide⟩
  cases er
  · wp_auto
    iapply HΦ; iexact Hlt
  iapply fupd_wp
  imod campaignReply_leader nsl go!"locks/api/election" go!"first" lease won (3 * 2 ^ 19) hname
    $$ [$Hname $Hwon] with ⟨%lk, %key, %rev, %id, %R, #Hfield, #Hlk, #HR, %Hrev⟩
  imodintro
  obtain ⟨-, hle, -, -, hp, hnameok, hkeyok⟩ := Hrev
  wp_auto
  wp_apply wp_string_to_bytes go!"second" as %ssl ⟨Hsecond, -⟩
  ipersist Hsecond
  have hneName : go!"locks/api/election" ≠ [] := by decide
  iclear Name Lease Value
  generalize «$a1_ptr» = preq at *
  iStructNamed «$a1»
  ipersist Leader
  ipersist Value
  wp_apply (ElectionServer.wp_Proclaim_network sv c preq lk eps (tableWEnv Γ eps t V) Γ γ
    hγ hauth hlm hls hkeep ssl go!"locks/api/election" key go!"second" rev id ctx cs (3 * 2 ^ 19))
    $$ [Hlt] as %presp %perr ⟨Hlt, Hpr⟩
  · iframe # ∗
    isplitr
    · ipureintro; exact hcfg
    isplitr
    · iright
      ipureintro; exact ⟨hneName, hnameok, hkeyok⟩
    ipureintro; unfold v3rpc.grpcRecvBytesOk; decide
  cases perr
  · wp_auto
    iapply HΦ; iexact Hlt
  iunfold proclaimReply at Hpr
  icases Hpr with (⟨-, -, %He⟩ | ⟨-, %ph, %pv, Hpresp, %Hph, Hpr⟩ | %He)
  · exact False.elim (He rfl)
  rotate_left
  · exact False.elim (He.2 rfl)
  icases Hpr with (%Hout | ⟨%pr, %pid, #Hhdr, -, Hwrite, -⟩)
  · exact absurd hp Hout
  subst ph
  iunfold hdrRevAt at Hhdr
  icases Hhdr with ⟨-, #Hpr⟩
  wp_auto
  generalize «$a1_ptr» = lreq at *
  iStructNamed «$a1»
  ipersist Name
  wp_apply (ElectionServer.wp_Leader_network sv c lreq eps (tableWEnv Γ eps t V) Γ γ
    hγ hauth hlm hls nsl go!"locks/api/election" ctx cs (3 * 2 ^ 19))
    $$ [Hlt] as %lresp %lerr ⟨Hlt, Hlr⟩
  · iframe # ∗
    ipureintro; exact ⟨hcfg, hnameok⟩
  cases lerr
  · wp_auto
    iapply HΦ; iexact Hlt
  icases Hlr with (⟨-, %_, %kp, %L, %v, %lv, Hlresp, %Hkp, -, -, #Hval, Hread⟩ | %He)
  rotate_left
  · exact False.elim (He.2 rfl)
  obtain ⟨-, rfl⟩ := Hkp
  iunfold kvValAt at Hval
  icases Hval with ⟨%k, %val, #Hk, #Hkey, -, #Hmod, -, #Hv, #Hvalue, -⟩
  ihave #Hleader := Hlk
  iunfold leaderKeyAt at Hleader
  icases Hleader with ⟨%_, %ksl, -, -, #Hkf, #Hks, #Hrf, -⟩
  wp_auto
  -- The two guards discard changed leaders and later writes. On the
  -- continuing path they identify the key and the Proclaim revision.
  wp_apply wp_bytes_to_string k v.key DFrac.discard $$ [$Hkey] as -
  wp_apply wp_bytes_to_string ksl key DFrac.discard $$ [$Hks] as -
  wp_if_destruct
  rotate_left
  · iapply HΦ; iexact Hlt
  wp_if_destruct
  rotate_left
  · iapply HΦ; iexact Hlt
  ihave %HV := proclaimed_value γ go!"locks/api/election" v.key rev go!"second" pid v.modRev v L rfl rfl
    $$ [$Hwrite $Hread]
  wp_apply wp_bytes_to_string val v.value DFrac.discard $$ [$Hvalue] as -
  rw [HV]
  wp_auto
  iclear Leader
  generalize «$a1_ptr» = rreq at *
  iStructNamed «$a1»
  ipersist Leader
  wp_apply (ElectionServer.wp_Resign_network sv c rreq lk eps (tableWEnv Γ eps t V) Γ γ
    hγ hauth hlm hls hkeep go!"locks/api/election" v.key rev id R ctx cs (3 * 2 ^ 19))
    $$ [Hlt] as %rr %rerr ⟨Hlt, Hres⟩
  · iframe # ∗
    isplitr
    · ipureintro; exact hcfg
    iright
    ipureintro; exact ⟨hneName, hnameok, hkeyok⟩
  cases rerr
  · wp_auto
    iapply HΦ; iexact Hlt
  ihave ⟨%r, %hrel, #Hr, Hno⟩ :=
    resignReply_retired lk go!"locks/api/election" v.key rev R rr hp hle $$ Hres
  wp_auto
  ihave ⟨%kv, #Hkv, #Hq⟩ := releasePointClient_of_new c eps (tableWEnv Γ eps t V)
    Γ hauth γ hγ go!"locks/api/election" hneName $$ [$Hpkg $Hcl $Hnp $Hm $Hinv]
  have hk : v.key.length ≤ 2 ^ 28 :=
    Nat.le_trans (Nat.le_of_lt (v3rpc.grpcRecvBytesOk.lt hcfg hkeyok)) (by decide)
  wp_apply (checkRetired.wp_proof γ c kv ctx cs ksl go!"locks/api/election" v.key rev r hp hk hrel)
    $$ [Hlt Hno] as %ok Hlt
  · iframe # ∗
  iapply HΦ; iexact Hlt

end Perennial.EtcdGrove.releasecheck
