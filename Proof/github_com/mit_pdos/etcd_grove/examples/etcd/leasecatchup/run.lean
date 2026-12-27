/-
Run the cluster with revocable leases and distinct member grant prefixes.
Use the grant floor as the lower bound when checking the final
member's listing. A missing g1 triggers the check on the first member.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.leasecatchup.run
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.leasecatchup.config
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.leasecatchup.grant
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.leasecatchup.leases
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.leasecatchup.listed
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.cluster3.StartCluster
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.cluster3.PeerStep
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NewClients
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.leasecatchup.catchupMissing
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClockMirror
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_leasecatchup

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.leasecatchup.Assumptions]

/-- Extract the listing registration used by the revocable catch-up client. -/
theorem bridge_listing (γn : NetNames GF) (s : Loc) (id : w64) (ρ : ReqNames) (E : apply.AEnv GF)
    (cid mid : w64) (R : v3rpc.WSrv GF) (b c : GoString) (γ : SrvRaft) :
    cluster3.memberAt γn s id ρ E cid mid R b c γ .revocable ⊢
      isGrpcRpc b go!"/etcdserverpb.Lease/LeaseLeases" (etcdLeaseLeasesSpecLive (mvcc.api.mvccLeases E.γ)) := by
  iintro #Hm
  iunfold cluster3.memberAt at Hm
  icases Hm with ⟨#Hb, -⟩
  iunfold cluster3.memberRegs at Hb
  icases Hb with ⟨#Hs, -⟩
  isimp only [cluster3.servedRegs, etcdstart.etcdLeaseGrantPastAt] at Hs
  icases Hs with ⟨-, -, -, #HL⟩
  iframe #

/-- The local grant handler also accepts the client's prefix. -/
theorem bridge_grant (γn : NetNames GF) (s : Loc) (id : w64) (ρ : ReqNames) (E : apply.AEnv GF)
    (cid mid : w64) (R : v3rpc.WSrv GF) (b c : GoString) (γ : SrvRaft) :
    cluster3.memberAt γn s id ρ E cid mid R b c γ .revocable ⊢
      isGrpcRpc b go!"/etcdserverpb.Lease/LeaseGrant" (catchupGrant E ρ) := by
  iintro #Hm
  iunfold cluster3.memberAt at Hm
  icases Hm with ⟨#Hb, -⟩
  iunfold cluster3.memberRegs at Hb
  icases Hb with ⟨#Hs, -⟩
  isimp only [cluster3.servedRegs, etcdstart.etcdLeaseGrantPastAt] at Hs
  icases Hs with ⟨-, #HG, -⟩
  iExactEq HG; rfl

/-- A loop counter below its bound `b` (`b < 2 ^ 62`) stays in `[0, b]` once incremented. -/
theorem incr_le (j : w64) (b : Nat) (h0 : 0 ≤ sint.Z j) (h1 : sint.Z j < (b : Int))
    (hb : b < 2 ^ 62) : 0 ≤ sint.Z (j + W64 1) ∧ sint.Z (j + W64 1) ≤ (b : Int) := by
  constructor <;> word

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
/-- See the file header. -/
theorem run.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (wp_config : config.spec (GF := GF) (hG := hG))
    (wp_StartCluster : cluster3.StartCluster.spec (GF := GF) (hG := hG))
    (wp_NewClients : etcdstart.NewClients.spec (GF := GF) (hG := hG))
    (wp_grant : grant.spec (GF := GF) (hG := hG))
    (wp_leases : leases.spec (GF := GF) (hG := hG))
    (wp_listed : listed.spec (GF := GF) (hG := hG))
    (wp_missing : catchupMissing.spec (GF := GF) (hG := hG))
    (hrev : srvRevokeOpen (GF := GF) (hG := hG))
    (wp_PeerStep : cluster3.PeerStep.spec (GF := GF) (hG := hG)) :
    run.spec (GF := GF) (hG := hG) := by
  intro N id₁ id₂ id₃ ps ctxs boot lg
  wp_start as ⟨Hstart, Htok, #Hprem, %Hbf, #Hzlg, %Hp₂, %Hp₃, %Hp₄, %Hp₅⟩
  icases cluster3.startRes_over _ $$ Hstart with ⟨#Hover, Hstart⟩
  -- (#102) nobody stores to grpc's `EnableTracing` any more: the start is over, by the start bundle
  ihave #Pgrpc : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc $$ []
  · iPkgInit
  imod (tracingOff_of_startOver ⊤ CoPset.subseteq_top) $$ Pgrpc Hover with #Htracing
  ihave %Hlg := zapLoggerOk_ne_null lg $$ Hzlg
  obtain ⟨Htb, HLv, Hrb48, HrbN, HwbN⟩ := Hp₂
  obtain ⟨Hbuq, Hrf, Hdbo, Hmux⟩ := Hp₃
  obtain ⟨HlP, Hapart⟩ := Hp₄
  obtain ⟨Hms, hAs⟩ := Hp₅
  ihave #Pc3 : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.cluster3 $$ []
  · iPkgInit
  ihave #Pes : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart $$ []
  · iPkgInit
  (try wp_auto)
  -- `cfg := config()`
  wp_apply wp_config
  (try wp_auto)
  imod (leasetiming.clockTieXc_allocH (GF := GF) .revocable ⊤) with ⟨%clk, #Htie⟩
  ihave #Htie' : iprop(∃ clk : GName, ⌜lease.Mode.revocable = .revocable⌝ -∗ leasetiming.clockTieXc clk) $$ []
  · iexists clk; iexact Htie
  wp_apply (wp_StartCluster clusterCfg N id₁ id₂ id₃ ps ctxs boot lg .revocable clusterCfg_ok Hbf
      Htb HLv Hrb48 HrbN HwbN Hbuq Hrf Hdbo Hmux Hms
      (lease.runCfg_revocable (srvRevokeLevels_of_srvLevels HLv) hrev) (fun _ => Hapart)
      (fun _ => HlP))
    $$ [Hstart Htok] as %srvs %brs %ok Hup
  · iframe; iframe #
  icases Hup with (%Hok | ⟨%Hok, Htok, Hup⟩)
  · subst Hok
    (try wp_auto)
    iapply HΦ; itrivial
  subst Hok
  (try wp_auto)
  iunfold cluster3.clusterUp at Hup
  icases Hup with ⟨%γ, %γn, %ρ₁, %ρ₂, %ρ₃, %E₁, %E₂, %E₃, %cid₁, %cid₂, %cid₃, %mid₁, %mid₂,
    %mid₃, %R₁, %R₂, %R₃, %s₁, %s₂, %s₃, %br₁, %br₂, %br₃, Hcl⟩
  iunfold cluster3.clusterAt at Hcl
  icases Hcl with ⟨#Hsrvs, #Hbrs, #Hm₁, -, #Hm₃, Hctl₁, Hctl₂, Hctl₃, -, -, -, Hetcd, %Hks⟩
  -- members 1 and 3: the grant and the listing at their lessors' histories, at their bridges
  ihave #HG₁b := bridge_grant _ _ _ _ _ _ _ _ _ _ _ $$ Hm₁
  ihave #HG₃b := bridge_grant _ _ _ _ _ _ _ _ _ _ _ $$ Hm₃
  ihave #HL₁b := bridge_listing _ _ _ _ _ _ _ _ _ _ _ $$ Hm₁
  ihave #HL₃b := bridge_listing _ _ _ _ _ _ _ _ _ _ _ $$ Hm₃
  -- (#90, step 3) the auth-off grants' caller hands in its lease right (`kvLeaseRight`) at members 1's and 3's
  -- KV names: the start's KV half (`etcdKV`) in the clients' invariant, whose updates give it
  imod (kvHalfInv_alloc ρ₁.rd.kv _ ⊤) $$ Hetcd with #Hci
  ihave #HKR₁ : kvLeaseRight ρ₁.kv $$ []
  · simp only [ReqNames.kv]
    iapply kvLeaseRight_of_inv; iexact Hci
  ihave #HKR₃ : kvLeaseRight ρ₃.kv $$ []
  · simp only [ReqNames.kv]
    iapply kvLeaseRight_of_inv
    rw [kvHalfInv_st Hks.2.1.1]
    iexact Hci
  icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, -⟩
  -- `c3, err := etcdstart.NewClients([]string{cfg.Bridge3}, lg)`
  wp_apply wp_slice_literal (V := GoString) (l := [clusterCfg.Bridge3'])
  try (isplitr; (ipureintro; rfl))
  iintro %eps3 ⟨Heps3, -⟩
  simp only [go.arrayLiteralSize, List.foldl]
  (try wp_auto)
  imod ownSlice_persist _ _ _ $$ Heps3 with #Heps3
  wp_apply (wp_NewClients _ [clusterCfg.Bridge3'] lg
      (EtcdGrove.client.srvWEnv R₃ (etcdstart.srvWOf R₃.E ρ₃.rd false) ρ₃.rd clusterCfg.Bridge3' [] null null [] null default) (by omega)
      (plainEndpoints_singleton _ clusterCfg_ok.bp3)) $$ [$Hlt] as %c3 %cerr ⟨Hlt, Hc3⟩
  · iframe #
  icases Hc3 with (⟨%Hc3err, #Hnc3, -⟩ | %Hc3fail)
  rotate_left
  · obtain ⟨Hc3err, -⟩ := Hc3fail
    cases cerr with
    | nil => exact absurd rfl Hc3err
    | ok ei => ?_
    wp_auto
    iapply HΦ; itrivial
  subst Hc3err
  wp_auto
  -- `c1, err := etcdstart.NewClients([]string{cfg.Bridge1}, lg)`
  wp_apply wp_slice_literal (V := GoString) (l := [clusterCfg.Bridge1'])
  try (isplitr; (ipureintro; rfl))
  iintro %eps1 ⟨Heps1, -⟩
  simp only [go.arrayLiteralSize, List.foldl]
  (try wp_auto)
  imod ownSlice_persist _ _ _ $$ Heps1 with #Heps1
  wp_apply (wp_NewClients _ [clusterCfg.Bridge1'] lg
      (EtcdGrove.client.srvWEnv R₁ (etcdstart.srvWOf R₁.E ρ₁.rd false) ρ₁.rd clusterCfg.Bridge1' [] null null [] null default) (by omega)
      (plainEndpoints_singleton _ clusterCfg_ok.bp1)) $$ [$Hlt] as %c1 %cerr ⟨Hlt, Hc1⟩
  · iframe #
  icases Hc1 with (⟨%Hc1err, #Hnc1, -⟩ | %Hc1fail)
  rotate_left
  · obtain ⟨Hc1err, -⟩ := Hc1fail
    cases cerr with
    | nil => exact absurd rfl Hc1err
    | ok ei => ?_
    wp_auto
    iapply HΦ; itrivial
  subst Hc1err
  wp_auto
  -- 1. Grant through member 3 with an empty input prefix.
  wp_apply (wp_grant c3 grantTTL [clusterCfg.Bridge3'] _ (catchupGrant E₃ ρ₃)
      (fun m => etcd_dist.grantPast (mvcc.api.mvccLeases E₃.γ) ρ₃.kv [] m.id))
      $$ [$Hlt] as %g1 %gerr ⟨Hlt, Hg1⟩
  · iframe #
    isplitl; rotate_left; · ipureintro; exact hAs
    imodintro; inext
    iunfold catchupGrant
    iright
    iunfold etcd_dist.leaseGrantBarrierV
    iframe HKR₃
    isplitr
    · ipureintro; rfl
    iexists []
    isplitr
    · ileft; ipureintro; rfl
    iintro %m H; iexact H
  icases Hg1 with (⟨%Hgerr, %mg, #Hgid, HQg⟩ | %Hgfail)
  rotate_left
  · cases gerr with
    | nil => exact absurd rfl Hgfail
    | ok ei => ?_
    wp_auto
    iapply HΦ; itrivial
  subst Hgerr
  icases etcd_dist_client.grantPast_first _ _ mg.id $$ HQg with ⟨%i₀, #Hlb, #Hfirst⟩
  wp_auto
  -- 2. member 3 cut off the two others
  ihave Hmem : ([∗list] s ∈ [s₁, s₂, s₃], ∃ id : w64, etcdstart.srvPeerCtl γn s id)
    $$ [Hctl₁ Hctl₂ Hctl₃]
  · iapply (BigSepL.bigSepL_cons
      (Φ := fun _ s => iprop(∃ id : w64, etcdstart.srvPeerCtl (GF := GF) γn s id))).2
    isplitl [Hctl₁]
    · iexists id₁; iexact Hctl₁
    iapply (BigSepL.bigSepL_cons
      (Φ := fun _ s => iprop(∃ id : w64, etcdstart.srvPeerCtl (GF := GF) γn s id))).2
    isplitl [Hctl₂]
    · iexists id₂; iexact Hctl₂
    iapply (BigSepL.bigSepL_cons
      (Φ := fun _ s => iprop(∃ id : w64, etcdstart.srvPeerCtl (GF := GF) γn s id))).2
    isplitl [Hctl₃]
    · iexists id₃; iexact Hctl₃
    iapply BigSepL.bigSepL_nil.2
    itrivial
  wp_apply (wp_PeerStep inferInstance γn srvs [s₁, s₂, s₃] _ _ _) $$ [Hmem] as Hmem
  · iframe #; iframe Hmem
  (try wp_auto)
  wp_apply (wp_PeerStep inferInstance γn srvs [s₁, s₂, s₃] _ _ _) $$ [Hmem] as Hmem
  · iframe #; iframe Hmem
  (try wp_auto)
  -- The extra lease has the minimum lifetime. Its response is ignored.
  wp_apply (wp_grant c1 (W64 1) [clusterCfg.Bridge1'] _
      (catchupGrant E₁ ρ₁)
      (fun _ => iprop(True))) $$ [$Hlt] as %pr %perr ⟨Hlt, -⟩
  · iframe #
    isplitl; rotate_left; · ipureintro; exact hAs
    imodintro; inext
    iunfold catchupGrant
    ileft
    iunfold leaseRightPre
    isplitl []
    · iexact HKR₁
    iunfold etcdLeaseGrantSpecLive, etcdLeaseGrantSpecLiveW, etcdLeaseGrantSpecGRW, etcdLeaseGrantSpecGW
    isplitr
    · ipureintro; rfl
    iintro %m - - -
    itrivial
  (try wp_auto)
  -- 3. the fillers, through member 1: only the last one's id is kept
  ihave HF : (∃ (j lv : w64) (gb : Bool), "i" ∷ i_ptr ↦ j ∗ "last" ∷ last_ptr ↦ lv ∗
      "granted" ∷ granted_ptr ↦ gb ∗ "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ 20⌝ : IProp GF)
      $$ [i last granted]
  · iexists W64 0, _, false
    simp only [named]
    iframe
    ipureintro; constructor <;> decide
  wp_for HF
  wp_if_destruct
  · -- a filler
    have Hlt : sint.Z j < (20 : Nat) := by
      have h : sint.Z j < sint.Z (W64 20) := by simpa using Hif
      exact h
    wp_apply (wp_grant c1 grantTTL [clusterCfg.Bridge1'] _
        (catchupGrant E₁ ρ₁)
        (fun _ => iprop(True))) $$ [$Hlt] as %f %ferr ⟨Hlt, Hf⟩
    · iframe #
      isplitl; rotate_left; · ipureintro; exact hAs
      imodintro; inext
      iunfold catchupGrant
      ileft
      iunfold leaseRightPre
      isplitl []
      · iexact HKR₁
      iunfold etcdLeaseGrantSpecLive, etcdLeaseGrantSpecLiveW, etcdLeaseGrantSpecGRW, etcdLeaseGrantSpecGW
      isplitr
      · ipureintro; rfl
      iintro %m - - -
      itrivial
    icases Hf with (⟨%Hferr, %mf, #Hfid, -⟩ | %Hffail)
    · subst Hferr
      (try wp_auto)
      wp_for_post
      iframe
      iexists j + W64 1, mf.id, true
      simp only [named]
      iframe
      ipureintro; exact incr_le j 20 Hj.1 Hlt (by decide)
    · cases ferr with
      | nil => exact absurd rfl Hffail
      | ok ei => ?_
      (try wp_auto)
      wp_for_post
      iframe
      iexists j + W64 1, lv, gb
      simp only [named]
      iframe
      ipureintro; exact incr_le j 20 Hj.1 Hlt (by decide)
  -- 4. the links mended
  (try wp_auto)
  -- no filler granted: no check
  cases gb
  · (try wp_auto)
    iapply HΦ; itrivial
  (try wp_auto)
  wp_apply (wp_PeerStep inferInstance γn srvs [s₁, s₂, s₃] _ _ _) $$ [Hmem] as Hmem
  · iframe #; iframe Hmem
  (try wp_auto)
  wp_apply (wp_PeerStep inferInstance γn srvs [s₁, s₂, s₃] _ _ _) $$ [Hmem] as Hmem
  · iframe #; iframe Hmem
  (try wp_auto)
  -- 5. Poll from the first grant’s listing floor.
  ihave HP : (∃ q : w64, "p" ∷ p_ptr ↦ q ∗ "%Hq" ∷ ⌜0 ≤ sint.Z q ∧ sint.Z q ≤ 60⌝ : IProp GF)
      $$ [p]
  · iexists W64 0
    simp only [named]
    iframe
    ipureintro; constructor <;> decide
  wp_for HP
  wp_if_destruct
  · have Hlt : sint.Z q < (60 : Nat) := by
      have h : sint.Z q < sint.Z (W64 60) := by simpa using Hif
      exact h
    wp_apply (wp_leases c3 [clusterCfg.Bridge3'] _ (etcdLeaseLeasesSpecLive (mvcc.api.mvccLeases E₃.γ))
        (fun m => iprop(∃ j : Nat, ⌜i₀ ≤ j⌝ ∗ lease.leaseIdsAt (mvcc.api.mvccLeases E₃.γ) j m.ids)))
        $$ [$Hlt] as %ls %lerr ⟨Hlt, Hls⟩
    · iframe #
      isplitl; rotate_left; · ipureintro; exact hAs
      imodintro; inext
      iunfold etcdLeaseLeasesSpecLive, etcdLeaseLeasesSpecLiveW
      iexists i₀
      iframe Hlb
      iintro %m H; iexact H
    icases Hls with (⟨%Hlerr, %ml, %sl, #Hlsl, #Hsl, %j, %Hij, #Hids⟩ | %Hlfail)
    · subst Hlerr
      (try wp_auto)
      wp_apply (wp_listed ls sl ml.ids lv) $$ []
      · iframe #
      wp_if_destruct
      · -- 6. Check g1 after the last filler appears.
        (try wp_auto)
        wp_apply (wp_listed ls sl ml.ids mg.id) $$ []
        · iframe #
        by_cases hin : mg.id ∈ ml.ids
        · rw [decide_eq_true hin]
          (try wp_auto)
          wp_for_post
          iapply HΦ; itrivial
        rw [decide_eq_false hin]
        imod Hfirst $$ %j %ml.ids %Hij Hids with (%hlive | ⟨%P, #Hlog, %hp⟩)
        · exact absurd hlive hin
        have hs : kvSame ρ₃.kv ρ₁.kv := Hks.2.1
        have hlease : kvLeases ρ₃.kv P = kvLeases ρ₁.kv P := by
          unfold kvLeases kvFold
          rw [hs.2.1, hs.2.2.1, hs.2.2.2.1]
        have hgone : mg.id ∉ (kvLeases ρ₁.kv P).ids := by rw [← hlease]; exact hp.2
        ihave #Hlog₁ : monoListLbOwn ρ₁.kv.rlog P $$ []
        · rw [← hs.2.2.2.2.1]; iexact Hlog
        (try wp_auto)
        wp_apply (wp_missing c1 _ ρ₁ E₁ mg.id P hAs hp.1 hgone) $$ [$Hlt] as %confirmed Hlt
        · iframe #
        cases confirmed <;> wp_auto <;> wp_for_post <;> iapply HΦ <;> itrivial
      · (try wp_auto)
        wp_apply time.wp_Sleep
        (try wp_auto)
        wp_for_post
        iframe
        iexists q + W64 1
        simp only [named]
        iframe
        ipureintro; exact incr_le q 60 Hq.1 Hlt (by decide)
    · cases lerr with
      | nil => exact absurd rfl Hlfail
      | ok ei => ?_
      (try wp_auto)
      wp_apply time.wp_Sleep
      (try wp_auto)
      wp_for_post
      iframe
      iexists q + W64 1
      simp only [named]
      iframe
      ipureintro; exact incr_le q 60 Hq.1 Hlt (by decide)
  · (try wp_auto)
    iapply HΦ; itrivial

end proof

end etcd_leasecatchup
end EtcdGrove
end Perennial
