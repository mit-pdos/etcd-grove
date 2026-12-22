/-
Proof of `RunAuthAdmin.spec` (the dist authAdmin workload, `examples/etcd/dist/client/authadmin.go`; #101 item 6):
the orchestrator's view of the auth history turned into the workload's session (`aaSess_alloc`, `AuthAdminDefs.lean`)
and its KV share into the KV state's invariant (`aaKV_alloc`); each administration request through `aaReq` (or
`aaGrant`, `aaGrantUser`) over its `Auth_<M>_dist.specO` with the session's once-fired update; every request's success advances the session
(`aaPend_done`), every error ends the workload; the probes (`aaUse`, from the session after each grant,
`aaOpen_of_fits_w`, `aaOpen_of_fits_anon`; `aaRevoked`, from the session after
each revocation, `aaShut_of_fits_w`, `aaShut_of_fits_anon`; `aaPwRefused`, from the session after the password
change, the two passwords not colliding under bcrypt, `hnc`); and the auth queries (#102 item 5): `aaAnswers` through
`q`, root's second client, at the sessions 7, 8, 10, 12, 16, 17, 18, 19 (the expected states' views, `aaV_k`), and
`aaNotAdmin` for `w` at 10 and for the client with no credentials at 19 (`aaUntold_of_fits`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunAuthAdmin
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaReq
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaGrant
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaGrantUser
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaUse
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaRevoked
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaPwRefused
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaAnswers
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaNotAdmin
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newUserClient
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ended
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthUserAddDistO
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthUserGrantRoleDistO
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthAuthEnableDistO
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthAuthDisableDistO
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthRoleRevokePermissionDistO
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthUserRevokeRoleDistO
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthRoleDeleteDistO
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthUserChangePasswordDistO
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthUserDeleteDistO
public import Spec.strconv.Itoa
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthLeaseRunLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthAdminDefs
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist etcd_dist.view etcd_dist.authd

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [esrv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

set_option maxHeartbeats 12800000 in
set_option maxRecDepth 10000 in
/-- See the file header. -/
theorem RunAuthAdmin.wp_proof
    (wp_aaReq : aaReq.spec (GF := GF) (hG := hG))
    (wp_aaGrant : aaGrant.spec (GF := GF) (hG := hG))
    (wp_aaGrantUser : aaGrantUser.spec (GF := GF) (hG := hG))
    (wp_aaUse : aaUse.spec (GF := GF) (hG := hG))
    (wp_aaRevoked : aaRevoked.spec (GF := GF) (hG := hG))
    (wp_aaPwRefused : aaPwRefused.spec (GF := GF) (hG := hG))
    (wp_aaAnswers : aaAnswers.spec (GF := GF) (hG := hG))
    (wp_aaNotAdmin : aaNotAdmin.spec (GF := GF) (hG := hG))
    (hnc : bcrypt.NoCollision go!"w-pw1" go!"w-pw2")
    (wp_newClient : newClient.spec (GF := GF) (hG := hG))
    (wp_newUserClient : newUserClient.spec (GF := GF) (hG := hG))
    (wp_ended : ended.spec (GF := GF) (hG := hG))
    (wp_Itoa : EtcdGrove.strconv.Itoa.spec (GF := GF) (hG := hG))
    (wp_UserAdd : Auth_UserAdd_dist.specO (GF := GF) (hG := hG))
    (wp_UGR : Auth_UserGrantRole_dist.specO (GF := GF) (hG := hG))
    (wp_AuthEnable : Auth_AuthEnable_dist.specO (GF := GF) (hG := hG))
    (wp_AuthDisable : Auth_AuthDisable_dist.specO (GF := GF) (hG := hG))
    (wp_RRP : Auth_RoleRevokePermission_dist.specO (GF := GF) (hG := hG))
    (wp_URR : Auth_UserRevokeRole_dist.specO (GF := GF) (hG := hG))
    (wp_RoleDelete : Auth_RoleDelete_dist.specO (GF := GF) (hG := hG))
    (wp_ChangePw : Auth_UserChangePassword_dist.specO (GF := GF) (hG := hG))
    (wp_UserDelete : Auth_UserDelete_dist.specO (GF := GF) (hG := hG)) :
    RunAuthAdmin.spec (GF := GF) (hG := hG) := by
  intro π _ _ _ Γ eps addrs ready γR σ0 hV Htb hAs hne hauth hγR hau hσ0
  wp_start as ⟨Hlt, #Heps, #Hms, #Hready, #HkvI, #HL0, HkV, Hview⟩
  ihave %Hlen := ownSlice_len $$ Heps
  have hpos : 0 < addrs.length := List.length_pos_iff.2 hne
  ihave %Hok := addrOk_of_leaseMembers Γ addrs $$ Hms
  ihave #Hmem := membersAt_of_leaseMembers Γ addrs hauth $$ Hms
  imod (aaKV_alloc Γ σ0) $$ HkV with #HaKV
  imod (aaSess_alloc Γ γR) $$ HkvI HL0 Hview with ⟨%γp, %γf, Hs⟩
  ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  -- `a0, a1, a2 := eps[0], eps[1%k], eps[2%k]`
  have hkl : uint.nat eps.len = addrs.length := by word
  have hk63 : addrs.length < 2 ^ 63 := by word
  have hmodZ := fun c hc => mod_len_sintD eps.len addrs.length c hkl hpos hk63 hc
  obtain ⟨a0, hx0⟩ : ∃ x, addrs[0]? = some x := ⟨_, List.getElem?_eq_getElem hpos⟩
  obtain ⟨a1, hx1⟩ : ∃ x, addrs[1 % addrs.length]? = some x :=
    ⟨_, List.getElem?_eq_getElem (Nat.mod_lt _ hpos)⟩
  obtain ⟨a2, hx2⟩ : ∃ x, addrs[2 % addrs.length]? = some x :=
    ⟨_, List.getElem?_eq_getElem (Nat.mod_lt _ hpos)⟩
  have hepsZ : sint.Z eps.len = (addrs.length : Int) := by word
  have hu : sint.Z (W64 1 % eps.len) = ((1 % addrs.length : Nat) : Int) := hmodZ 1 (by omega)
  have hv : sint.Z (W64 2 % eps.len) = ((2 % addrs.length : Nat) : Int) := hmodZ 2 (by omega)
  have Hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z eps.len := by constructor <;> word
  have Hb1 : 0 ≤ sint.Z (W64 1 % eps.len) ∧ sint.Z (W64 1 % eps.len) < sint.Z eps.len := by
    rw [hu, hepsZ]; have := Nat.mod_lt 1 hpos; omega
  have Hb2 : 0 ≤ sint.Z (W64 2 % eps.len) ∧ sint.Z (W64 2 % eps.len) < sint.Z eps.len := by
    rw [hv, hepsZ]; have := Nat.mod_lt 2 hpos; omega
  have hk0 : ¬ (uint.Z eps.len = 0) := by word
  have hpe : ∀ a ∈ addrs, plainEndpoint a := fun a ha => etcd_dist.addrOk_plainEndpoint (Hok a ha)
  (try wp_auto)
  (try simp only [Hb0, _root_.and_self, ↓reduceIte])
  wp_apply wp_load_slice_index eps (sint.Z (W64 0)) _ _ a0 Hb0.1 $$ [Heps] as -
  · iframe #; ipureintro; exact hx0
  (try wp_auto)
  have hk0' : ¬ (sint.Z eps.len = 0) := by word
  have hsr1 : BitVec.srem (W64 1) eps.len = W64 1 % eps.len := srem_eq_umodD _ _ (by decide) (by word)
  have hsr2 : BitVec.srem (W64 2) eps.len = W64 2 % eps.len := srem_eq_umodD _ _ (by decide) (by word)
  simp only [hk0', ↓reduceIte]
  rw [hsr1]
  (try wp_auto)
  simp only [Hb1, _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index eps (sint.Z (W64 1 % eps.len)) _ _ a1 Hb1.1 $$ [Heps] as -
  · iframe #; ipureintro; rw [hu, Int.toNat_natCast]; exact hx1
  (try wp_auto)
  simp only [hk0', ↓reduceIte]
  rw [hsr2]
  (try wp_auto)
  simp only [Hb2, _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index eps (sint.Z (W64 2 % eps.len)) _ _ a2 Hb2.1 $$ [Heps] as -
  · iframe #; ipureintro; rw [hv, Int.toNat_natCast]; exact hx2
  (try wp_auto)
  have hx0m : a0 ∈ addrs := List.mem_of_getElem? hx0
  have hx1m : a1 ∈ addrs := List.mem_of_getElem? hx1
  have hx2m : a2 ∈ addrs := List.mem_of_getElem? hx2
  ihave #Hlm0 := BigSepL.bigSepL_lookup hx0 $$ Hms
  ihave #Hlm1 := BigSepL.bigSepL_lookup hx1 $$ Hms
  ihave #Hlm2 := BigSepL.bigSepL_lookup hx2 $$ Hms
  ihave ⟨%mid0, #Hat0⟩ := leaseMember_member Γ a0 hauth $$ Hlm0
  ihave ⟨%mid1, #Hat1⟩ := leaseMember_member Γ a1 hauth $$ Hlm1
  ihave ⟨%mid2, #Hat2⟩ := leaseMember_member Γ a2 hauth $$ Hlm2
  ihave #Hm0 := membersAt_one (Gg := hG.goose_globalGS) a0 Γ mid0 $$ Hat0
  ihave #Hm1 := membersAt_one (Gg := hG.goose_globalGS) a1 Γ mid1 $$ Hat1
  ihave #Hm2 := membersAt_one (Gg := hG.goose_globalGS) a2 Γ mid2 $$ Hat2
  let V : WEnv GF := Classical.choice hV
  -- `cli, err := newClient([]string{a0})`: the set-up's anonymous client
  wp_apply wp_slice_literal (V := GoString) (l := [a0])
  isplitr
  · ipureintro; rfl
  iintro %lit0 ⟨Hlit0, -⟩
  imod ownSlice_persist _ _ _ $$ Hlit0 with #Hlit0
  (try wp_auto)
  wp_apply (wp_newClient _ [a0] V Htb (plainEndpoints_singleton _ (hpe a0 hx0m))) $$ [$Hlt]
    as %cl %cerr ⟨Hlt, Hcl⟩
  · iframe #
  icases Hcl with (⟨%Hcerr, #Hnc0, #Htk0, #Hnp0, #Hcfg0⟩ | %Hcfail)
  rotate_left
  · obtain ⟨Hcerr, -⟩ := Hcfail
    cases cerr with
    | nil => exact absurd rfl Hcerr
    | ok ei => ?_
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst Hcerr
  ihave ⟨%cfg0, #Hu0, %-⟩ := anonCli_of_new cl a0 V Γ $$ [Hnc0 Htk0 Hnp0 Hcfg0]
  · iframe #
  ihave ⟨%ap0, #Hac0⟩ := authClientAt_of_userCli cl a0 V cfg0 Γ $$ [Hu0 Hm0]
  · iframe #
  ihave #Hac0' := Hac0
  iunfold authClientAt at Hac0'
  icases Hac0' with ⟨-, -, -, -, #Hauf0, -, -⟩
  (try wp_auto)
  ipersist cli
  -- request 0
  icases (aaSess_lb2 Γ γR γp γf 0 []) $$ Hs with ⟨Hs, #HLs0⟩
  icases (aaSess_call Γ γR γp γf 0 [] (fun hm => iprop(⌜userOk (principalOf cfg0) hm.username⌝))) $$ Hs with ⟨Hau, Hpd⟩
  wp_apply (wp_aaReq _ (aaUpd Γ γR 0 (fun hm => iprop(⌜userOk (principalOf cfg0) hm.username⌝)))
      (fun err => iprop((⌜err = GoInterface.nil⌝ ∗ ∃ um : apply.UserAddModel, ⌜um.name = go!"root" ∧ um.noPassword = false ∧ um.pwSure⌝ ∗
        adminRepliedDL [a0] Γ γR (principalOf cfg0) (irrUserAdd um) (aaQ Γ) []) ∨ ⌜err ≠ GoInterface.nil⌝)) hAs)
      $$ [$Hlt $Hau] as %ok ⟨Hlt, %err, HΨ, %Hok⟩
  · iframe #
    iintro !> %ctx %cd %Φ !> ⟨Hlt, Hau, #Hctx, #Hce, #Hout⟩ HΦ
    wp_auto
    wp_apply (wp_UserAdd cl ap0 [a0] V Γ cfg0 γR ctx cd none go!"root" go!"root-pw" (aaQ Γ) [] hauth hγR (outTokOk_none _))
        $$ [$Hlt Hau] as %resp %e ⟨Hlt, Hr⟩
    · iframe #
      isplitr
      · ipureintro; decide
      iintro %um %hum
      iapply (aaUpd_at Γ γR 0 _ (irrUserAdd um) ⟨um, rfl, hum.1, hum.2⟩) $$ Hau
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    icases Hr with (⟨%He, Hr⟩ | %He)
    · ileft; iframe Hr; ipureintro; exact He
    · iright; ipureintro; exact He.1
  icases HΨ with (⟨%He, Hr⟩ | %He)
  rotate_left
  · have hok : ok = false := by
      cases ok
      · rfl
      · exact absurd (Hok.1 rfl) He
    subst hok
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst He
  have hok : ok = true := by
    cases ok
    · exact absurd rfl (Hok.2 rfl)
    · rfl
  subst hok
  icases Hr with ⟨%um, %hum, Hr⟩
  imod (aaPend_done [a0] Γ γR γp γf 0 [] (principalOf cfg0) (irrUserAdd um)
    ⟨um, rfl, hum.1, hum.2.1⟩) $$ Hpd Hr with ⟨%L1, Hs⟩
  (try wp_auto)
  -- request 1
  icases (aaSess_lb2 Γ γR γp γf 1 L1) $$ Hs with ⟨Hs, #HLs1⟩
  icases (aaSess_call Γ γR γp γf 1 L1 (fun hm => iprop(⌜userOk (principalOf cfg0) hm.username⌝))) $$ Hs with ⟨Hau, Hpd⟩
  wp_apply (wp_aaReq _ (aaUpd Γ γR 1 (fun hm => iprop(⌜userOk (principalOf cfg0) hm.username⌝)))
      (fun err => iprop((⌜err = GoInterface.nil⌝ ∗ adminRepliedDL [a0] Γ γR (principalOf cfg0) (irrUserGrantRole go!"root" go!"root") (aaQ Γ) L1) ∨ ⌜err ≠ GoInterface.nil⌝)) hAs)
      $$ [$Hlt $Hau] as %ok ⟨Hlt, %err, HΨ, %Hok⟩
  · iframe #
    iintro !> %ctx %cd %Φ !> ⟨Hlt, Hau, #Hctx, #Hce, #Hout⟩ HΦ
    wp_auto
    wp_apply (wp_UGR cl ap0 [a0] V Γ cfg0 γR ctx cd none go!"root" go!"root" (aaQ Γ) L1 hauth hγR (outTokOk_none _))
        $$ [$Hlt Hau] as %resp %e ⟨Hlt, Hr⟩
    · iframe #
      isplitr
      · ipureintro; decide
      iapply (aaUpd_at Γ γR 1 _ _ (by rfl)) $$ Hau
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    icases Hr with (⟨%He, Hr⟩ | %He)
    · ileft; iframe Hr; ipureintro; exact He
    · iright; ipureintro; exact He.1
  icases HΨ with (⟨%He, Hr⟩ | %He)
  rotate_left
  · have hok : ok = false := by
      cases ok
      · rfl
      · exact absurd (Hok.1 rfl) He
    subst hok
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst He
  have hok : ok = true := by
    cases ok
    · exact absurd rfl (Hok.2 rfl)
    · rfl
  subst hok
  imod (aaPend_done [a0] Γ γR γp γf 1 L1 (principalOf cfg0) _ (by rfl)) $$ Hpd Hr with ⟨%L2, Hs⟩
  (try wp_auto)
  -- request 2
  icases (aaSess_lb2 Γ γR γp γf 2 L2) $$ Hs with ⟨Hs, #HLs2⟩
  icases (aaSess_call Γ γR γp γf 2 L2 (fun hm => iprop(⌜userOk (principalOf cfg0) hm.username⌝))) $$ Hs with ⟨Hau, Hpd⟩
  wp_apply (wp_aaReq _ (aaUpd Γ γR 2 (fun hm => iprop(⌜userOk (principalOf cfg0) hm.username⌝)))
      (fun err => iprop((⌜err = GoInterface.nil⌝ ∗ adminRepliedDL [a0] Γ γR (principalOf cfg0) (irrAuthEnable) (aaQ Γ) L2) ∨ ⌜err ≠ GoInterface.nil⌝)) hAs)
      $$ [$Hlt $Hau] as %ok ⟨Hlt, %err, HΨ, %Hok⟩
  · iframe #
    iintro !> %ctx %cd %Φ !> ⟨Hlt, Hau, #Hctx, #Hce, #Hout⟩ HΦ
    wp_auto
    wp_apply (wp_AuthEnable cl ap0 [a0] V Γ cfg0 γR ctx cd none  (aaQ Γ) L2 hauth hγR (outTokOk_none _))
        $$ [$Hlt Hau] as %resp %e ⟨Hlt, Hr⟩
    · iframe #
      iapply (aaUpd_at Γ γR 2 _ _ (by rfl)) $$ Hau
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    icases Hr with (⟨%He, Hr⟩ | %He)
    · ileft; iframe Hr; ipureintro; exact He
    · iright; ipureintro; exact He.1
  icases HΨ with (⟨%He, Hr⟩ | %He)
  rotate_left
  · have hok : ok = false := by
      cases ok
      · rfl
      · exact absurd (Hok.1 rfl) He
    subst hok
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst He
  have hok : ok = true := by
    cases ok
    · exact absurd rfl (Hok.2 rfl)
    · rfl
  subst hok
  imod (aaPend_done [a0] Γ γR γp γf 2 L2 (principalOf cfg0) _ (by rfl)) $$ Hpd Hr with ⟨%L3, Hs⟩
  (try wp_auto)
  wp_apply (wp_newUserClient a0 go!"root" go!"root-pw" V Γ Htb (hpe a0 hx0m) (by decide) (by decide)
      (by decide) hau hauth) $$ [$Hlt] as %rcl %rcle ⟨Hlt, Hcl⟩
  · iframe #
  icases Hcl with (⟨%Hcerr, %cfgR, #HuR, %-⟩ | %Hcfail)
  rotate_left
  · obtain ⟨Hce', -⟩ := Hcfail
    cases rcle with
    | nil => exact absurd rfl Hce'
    | ok ei => ?_
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst Hcerr
  ihave ⟨%apR, #HacR⟩ := authClientAt_of_userCli rcl a0 V cfgR Γ $$ [HuR Hm0]
  · iframe #
  ihave #HacR' := HacR
  iunfold authClientAt at HacR'
  icases HacR' with ⟨-, -, -, -, #HaufR, -, -⟩
  (try wp_auto)
  ipersist root
  -- `q, err := newUserClient(a1, "root", rootPw)`: root's client that asks the auth queries
  wp_apply (wp_newUserClient a1 go!"root" go!"root-pw" V Γ Htb (hpe a1 hx1m) (by decide) (by decide)
      (by decide) hau hauth) $$ [$Hlt] as %qcl %qcle ⟨Hlt, Hcl⟩
  · iframe #
  icases Hcl with (⟨%Hcerr, %cfgQ, #HuQ, %-⟩ | %Hcfail)
  rotate_left
  · obtain ⟨Hce', -⟩ := Hcfail
    cases qcle with
    | nil => exact absurd rfl Hce'
    | ok ei => ?_
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst Hcerr
  (try wp_auto)
  ihave #Hready' := Hready
  iunfold readySpec at Hready'
  wp_apply Hready'
  (try wp_auto)
  -- aaGrant(root, true): requests 3..
  wp_apply (wp_aaGrant rcl a0 V Γ cfgR γR γp γf true 3 L3 hAs hauth hγR (fun _ => rfl) rfl) $$ [$Hlt Hs]
    as %ok ⟨Hlt, Hg⟩
  · iframe #
    iexact Hs
  icases Hg with (%Hg | ⟨%Hg, Hs⟩) <;> subst Hg
  · (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  imod Hs with ⟨%L5, Hs⟩
  (try wp_auto)
  -- request 5
  icases (aaSess_lb2 Γ γR γp γf 5 L5) $$ Hs with ⟨Hs, #HLs5⟩
  icases (aaSess_call Γ γR γp γf 5 L5 (fun hm => iprop(⌜userOk (principalOf cfgR) hm.username⌝))) $$ Hs with ⟨Hau, Hpd⟩
  wp_apply (wp_aaReq _ (aaUpd Γ γR 5 (fun hm => iprop(⌜userOk (principalOf cfgR) hm.username⌝)))
      (fun err => iprop((⌜err = GoInterface.nil⌝ ∗ ∃ um : apply.UserAddModel, ⌜um.name = go!"w" ∧ um.noPassword = false ∧ um.pwSure⌝ ∗
        adminRepliedDL [a0] Γ γR (principalOf cfgR) (irrUserAdd um) (aaQ Γ) L5) ∨ ⌜err ≠ GoInterface.nil⌝)) hAs)
      $$ [$Hlt $Hau] as %ok ⟨Hlt, %err, HΨ, %Hok⟩
  · iframe #
    iintro !> %ctx %cd %Φ !> ⟨Hlt, Hau, #Hctx, #Hce, #Hout⟩ HΦ
    wp_auto
    wp_apply (wp_UserAdd rcl apR [a0] V Γ cfgR γR ctx cd none go!"w" go!"w-pw1" (aaQ Γ) L5 hauth hγR (outTokOk_none _))
        $$ [$Hlt Hau] as %resp %e ⟨Hlt, Hr⟩
    · iframe #
      isplitr
      · ipureintro; decide
      iintro %um %hum
      iapply (aaUpd_at Γ γR 5 _ (irrUserAdd um) ⟨um, rfl, hum.1, hum.2⟩) $$ Hau
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    icases Hr with (⟨%He, Hr⟩ | %He)
    · ileft; iframe Hr; ipureintro; exact He
    · iright; ipureintro; exact He.1
  icases HΨ with (⟨%He, Hr⟩ | %He)
  rotate_left
  · have hok : ok = false := by
      cases ok
      · rfl
      · exact absurd (Hok.1 rfl) He
    subst hok
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst He
  have hok : ok = true := by
    cases ok
    · exact absurd rfl (Hok.2 rfl)
    · rfl
  subst hok
  icases Hr with ⟨%um, %hum, Hr⟩
  imod (aaPend_done [a0] Γ γR γp γf 5 L5 (principalOf cfgR) (irrUserAdd um)
    ⟨um, rfl, hum.1, hum.2.1⟩) $$ Hpd Hr with ⟨%L6, Hs⟩
  (try wp_auto)
  -- aaGrantUser(root): request 6
  wp_apply (wp_aaGrantUser rcl a0 V Γ cfgR γR γp γf 6 L6 hAs hauth hγR rfl) $$ [$Hlt Hs]
    as %ok ⟨Hlt, Hg⟩
  · iframe #
    iexact Hs
  icases Hg with (%Hg | ⟨%Hg, Hs⟩) <;> subst Hg
  · (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  imod Hs with ⟨%L7, Hs⟩
  (try wp_auto)
  wp_apply (wp_newUserClient a1 go!"w" go!"w-pw1" V Γ Htb (hpe a1 hx1m) (by decide) (by decide)
      (by decide) hau hauth) $$ [$Hlt] as %wcl %wcle ⟨Hlt, Hcl⟩
  · iframe #
  icases Hcl with (⟨%Hcerr, %cfgW, #HuW, %hPW⟩ | %Hcfail)
  rotate_left
  · obtain ⟨Hce', -⟩ := Hcfail
    cases wcle with
    | nil => exact absurd rfl Hce'
    | ok ei => ?_
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst Hcerr
  (try wp_auto)
  wp_apply (wp_aaUse wcl a1 go!"w" go!"w/u2" false V Γ cfgW γR γp γf 7 L7 hAs hauth hγR (by decide)
      (fun st h => by rw [hPW]; exact aaOpen_of_fits_w 7 st h (Or.inl rfl))) $$ [$Hlt Hs] as %n ⟨Hlt, Hs⟩
  · iframe #
    iexact Hs
  (try wp_auto)
  -- the auth queries at 7
  wp_apply (wp_aaAnswers qcl a1 _ ⟨true, true, true, true, true⟩ V Γ cfgQ γR γp γf 7 L7 hAs hauth hγR aaV_7) $$ [$Hlt Hs]
    as %okq ⟨Hlt, Hs⟩
  · iframe #
    iexact Hs
  cases okq
  · (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  (try wp_auto)
  -- request 7
  icases (aaSess_lb2 Γ γR γp γf 7 L7) $$ Hs with ⟨Hs, #HLs7⟩
  icases (aaSess_call Γ γR γp γf 7 L7 (fun hm => iprop(⌜userOk (principalOf cfgR) hm.username⌝))) $$ Hs with ⟨Hau, Hpd⟩
  wp_apply (wp_aaReq _ (aaUpd Γ γR 7 (fun hm => iprop(⌜userOk (principalOf cfgR) hm.username⌝)))
      (fun err => iprop((⌜err = GoInterface.nil⌝ ∗ adminRepliedDL [a0] Γ γR (principalOf cfgR) (irrRoleRevokePermission go!"rw" go!"au/" go!"au0") (aaQ Γ) L7) ∨ ⌜err ≠ GoInterface.nil⌝)) hAs)
      $$ [$Hlt $Hau] as %ok ⟨Hlt, %err, HΨ, %Hok⟩
  · iframe #
    iintro !> %ctx %cd %Φ !> ⟨Hlt, Hau, #Hctx, #Hce, #Hout⟩ HΦ
    wp_auto
    wp_apply (wp_RRP rcl apR [a0] V Γ cfgR γR ctx cd none go!"rw" go!"au/" go!"au0" (aaQ Γ) L7 hauth hγR (outTokOk_none _))
        $$ [$Hlt Hau] as %resp %e ⟨Hlt, Hr⟩
    · iframe #
      isplitr
      · ipureintro; decide
      iapply (aaUpd_at Γ γR 7 _ _ (by rfl)) $$ Hau
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    icases Hr with (⟨%He, Hr⟩ | %He)
    · ileft; iframe Hr; ipureintro; exact He
    · iright; ipureintro; exact He.1
  icases HΨ with (⟨%He, Hr⟩ | %He)
  rotate_left
  · have hok : ok = false := by
      cases ok
      · rfl
      · exact absurd (Hok.1 rfl) He
    subst hok
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst He
  have hok : ok = true := by
    cases ok
    · exact absurd rfl (Hok.2 rfl)
    · rfl
  subst hok
  imod (aaPend_done [a0] Γ γR γp γf 7 L7 (principalOf cfgR) _ (by rfl)) $$ Hpd Hr with ⟨%L8, Hs⟩
  (try wp_auto)
  wp_apply (wp_aaRevoked wcl a1 _ _ go!"w/r2" V Γ cfgW γR γp γf 8 L8 hAs hauth hγR (by decide)
      (fun st h => by rw [hPW]; exact aaShut_of_fits_w 8 st h (Or.inl rfl))) $$ [$Hlt Hs] as ⟨Hlt, Hs⟩
  · iframe #
    iexact Hs
  (try wp_auto)
  -- the auth queries at 8
  wp_apply (wp_aaAnswers qcl a1 _ ⟨true, true, true, false, true⟩ V Γ cfgQ γR γp γf 8 L8 hAs hauth hγR aaV_8) $$ [$Hlt Hs]
    as %okq ⟨Hlt, Hs⟩
  · iframe #
    iexact Hs
  cases okq
  · (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  (try wp_auto)
  -- aaGrant(root, false): requests 8..
  wp_apply (wp_aaGrant rcl a0 V Γ cfgR γR γp γf false 8 L8 hAs hauth hγR (fun h => absurd h (by decide)) rfl) $$ [$Hlt Hs]
    as %ok ⟨Hlt, Hg⟩
  · iframe #
    iexact Hs
  icases Hg with (%Hg | ⟨%Hg, Hs⟩) <;> subst Hg
  · (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  imod Hs with ⟨%L9, Hs⟩
  (try wp_auto)
  wp_apply (wp_aaUse wcl a1 go!"w" go!"w/u3" false V Γ cfgW γR γp γf 9 L9 hAs hauth hγR (by decide)
      (fun st h => by rw [hPW]; exact aaOpen_of_fits_w 9 st h (Or.inr (Or.inl rfl)))) $$ [$Hlt Hs] as %n ⟨Hlt, Hs⟩
  · iframe #
    iexact Hs
  (try wp_auto)
  -- request 9
  icases (aaSess_lb2 Γ γR γp γf 9 L9) $$ Hs with ⟨Hs, #HLs9⟩
  icases (aaSess_call Γ γR γp γf 9 L9 (fun hm => iprop(⌜userOk (principalOf cfgR) hm.username⌝))) $$ Hs with ⟨Hau, Hpd⟩
  wp_apply (wp_aaReq _ (aaUpd Γ γR 9 (fun hm => iprop(⌜userOk (principalOf cfgR) hm.username⌝)))
      (fun err => iprop((⌜err = GoInterface.nil⌝ ∗ adminRepliedDL [a0] Γ γR (principalOf cfgR) (irrUserRevokeRole go!"w" go!"rw") (aaQ Γ) L9) ∨ ⌜err ≠ GoInterface.nil⌝)) hAs)
      $$ [$Hlt $Hau] as %ok ⟨Hlt, %err, HΨ, %Hok⟩
  · iframe #
    iintro !> %ctx %cd %Φ !> ⟨Hlt, Hau, #Hctx, #Hce, #Hout⟩ HΦ
    wp_auto
    wp_apply (wp_URR rcl apR [a0] V Γ cfgR γR ctx cd none go!"w" go!"rw" (aaQ Γ) L9 hauth hγR (outTokOk_none _))
        $$ [$Hlt Hau] as %resp %e ⟨Hlt, Hr⟩
    · iframe #
      isplitr
      · ipureintro; decide
      iapply (aaUpd_at Γ γR 9 _ _ (by rfl)) $$ Hau
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    icases Hr with (⟨%He, Hr⟩ | %He)
    · ileft; iframe Hr; ipureintro; exact He
    · iright; ipureintro; exact He.1
  icases HΨ with (⟨%He, Hr⟩ | %He)
  rotate_left
  · have hok : ok = false := by
      cases ok
      · rfl
      · exact absurd (Hok.1 rfl) He
    subst hok
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst He
  have hok : ok = true := by
    cases ok
    · exact absurd rfl (Hok.2 rfl)
    · rfl
  subst hok
  imod (aaPend_done [a0] Γ γR γp γf 9 L9 (principalOf cfgR) _ (by rfl)) $$ Hpd Hr with ⟨%L10, Hs⟩
  (try wp_auto)
  wp_apply (wp_aaRevoked wcl a1 _ _ go!"w/r3" V Γ cfgW γR γp γf 10 L10 hAs hauth hγR (by decide)
      (fun st h => by rw [hPW]; exact aaShut_of_fits_w 10 st h (Or.inr (Or.inl rfl)))) $$ [$Hlt Hs] as ⟨Hlt, Hs⟩
  · iframe #
    iexact Hs
  (try wp_auto)
  wp_apply (wp_aaNotAdmin wcl a1 _ V Γ cfgW γR γp γf 10 L10 hAs hauth hγR
      (fun st h => aaUntold_of_fits 10 _ st (Or.inl ⟨rfl, hPW⟩) h)) $$ [$Hlt Hs] as ⟨Hlt, Hs⟩
  · iframe #
    iexact Hs
  (try wp_auto)
  -- the auth queries at 10
  wp_apply (wp_aaAnswers qcl a1 _ ⟨true, false, true, true, true⟩ V Γ cfgQ γR γp γf 10 L10 hAs hauth hγR aaV_10) $$ [$Hlt Hs]
    as %okq ⟨Hlt, Hs⟩
  · iframe #
    iexact Hs
  cases okq
  · (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  (try wp_auto)
  -- aaGrantUser(root): request 10
  wp_apply (wp_aaGrantUser rcl a0 V Γ cfgR γR γp γf 10 L10 hAs hauth hγR rfl) $$ [$Hlt Hs]
    as %ok ⟨Hlt, Hg⟩
  · iframe #
    iexact Hs
  icases Hg with (%Hg | ⟨%Hg, Hs⟩) <;> subst Hg
  · (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  imod Hs with ⟨%L11, Hs⟩
  (try wp_auto)
  wp_apply (wp_aaUse wcl a1 go!"w" go!"w/u4" false V Γ cfgW γR γp γf 11 L11 hAs hauth hγR (by decide)
      (fun st h => by rw [hPW]; exact aaOpen_of_fits_w 11 st h (Or.inr (Or.inr (Or.inl rfl))))) $$ [$Hlt Hs] as %n ⟨Hlt, Hs⟩
  · iframe #
    iexact Hs
  (try wp_auto)
  -- request 11
  icases (aaSess_lb2 Γ γR γp γf 11 L11) $$ Hs with ⟨Hs, #HLs11⟩
  icases (aaSess_call Γ γR γp γf 11 L11 (fun hm => iprop(⌜userOk (principalOf cfgR) hm.username⌝))) $$ Hs with ⟨Hau, Hpd⟩
  wp_apply (wp_aaReq _ (aaUpd Γ γR 11 (fun hm => iprop(⌜userOk (principalOf cfgR) hm.username⌝)))
      (fun err => iprop((⌜err = GoInterface.nil⌝ ∗ adminRepliedDL [a0] Γ γR (principalOf cfgR) (irrRoleDelete go!"rw") (aaQ Γ) L11) ∨ ⌜err ≠ GoInterface.nil⌝)) hAs)
      $$ [$Hlt $Hau] as %ok ⟨Hlt, %err, HΨ, %Hok⟩
  · iframe #
    iintro !> %ctx %cd %Φ !> ⟨Hlt, Hau, #Hctx, #Hce, #Hout⟩ HΦ
    wp_auto
    wp_apply (wp_RoleDelete rcl apR [a0] V Γ cfgR γR ctx cd none go!"rw" (aaQ Γ) L11 hauth hγR (outTokOk_none _))
        $$ [$Hlt Hau] as %resp %e ⟨Hlt, Hr⟩
    · iframe #
      isplitr
      · ipureintro; decide
      iapply (aaUpd_at Γ γR 11 _ _ (by rfl)) $$ Hau
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    icases Hr with (⟨%He, Hr⟩ | %He)
    · ileft; iframe Hr; ipureintro; exact He
    · iright; ipureintro; exact He.1
  icases HΨ with (⟨%He, Hr⟩ | %He)
  rotate_left
  · have hok : ok = false := by
      cases ok
      · rfl
      · exact absurd (Hok.1 rfl) He
    subst hok
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst He
  have hok : ok = true := by
    cases ok
    · exact absurd rfl (Hok.2 rfl)
    · rfl
  subst hok
  imod (aaPend_done [a0] Γ γR γp γf 11 L11 (principalOf cfgR) _ (by rfl)) $$ Hpd Hr with ⟨%L12, Hs⟩
  (try wp_auto)
  wp_apply (wp_aaRevoked wcl a1 _ _ go!"w/r4" V Γ cfgW γR γp γf 12 L12 hAs hauth hγR (by decide)
      (fun st h => by rw [hPW]; exact aaShut_of_fits_w 12 st h (Or.inr (Or.inr (Or.inl rfl))))) $$ [$Hlt Hs] as ⟨Hlt, Hs⟩
  · iframe #
    iexact Hs
  (try wp_auto)
  -- the auth queries at 12
  wp_apply (wp_aaAnswers qcl a1 _ ⟨true, false, false, false, true⟩ V Γ cfgQ γR γp γf 12 L12 hAs hauth hγR aaV_12) $$ [$Hlt Hs]
    as %okq ⟨Hlt, Hs⟩
  · iframe #
    iexact Hs
  cases okq
  · (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  (try wp_auto)
  -- aaGrant(root, true): requests 12..
  wp_apply (wp_aaGrant rcl a0 V Γ cfgR γR γp γf true 12 L12 hAs hauth hγR (fun _ => rfl) rfl) $$ [$Hlt Hs]
    as %ok ⟨Hlt, Hg⟩
  · iframe #
    iexact Hs
  icases Hg with (%Hg | ⟨%Hg, Hs⟩) <;> subst Hg
  · (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  imod Hs with ⟨%L14, Hs⟩
  (try wp_auto)
  -- aaGrantUser(root): request 14
  wp_apply (wp_aaGrantUser rcl a0 V Γ cfgR γR γp γf 14 L14 hAs hauth hγR rfl) $$ [$Hlt Hs]
    as %ok ⟨Hlt, Hg⟩
  · iframe #
    iexact Hs
  icases Hg with (%Hg | ⟨%Hg, Hs⟩) <;> subst Hg
  · (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  imod Hs with ⟨%L15, Hs⟩
  (try wp_auto)
  wp_apply (wp_aaUse wcl a1 go!"w" go!"w/u5" false V Γ cfgW γR γp γf 15 L15 hAs hauth hγR (by decide)
      (fun st h => by rw [hPW]; exact aaOpen_of_fits_w 15 st h (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) $$ [$Hlt Hs] as %n ⟨Hlt, Hs⟩
  · iframe #
    iexact Hs
  (try wp_auto)
  -- request 15
  icases (aaSess_lb2 Γ γR γp γf 15 L15) $$ Hs with ⟨Hs, #HLs15⟩
  icases (aaSess_call Γ γR γp γf 15 L15 (fun hm => iprop(⌜userOk (principalOf cfgR) hm.username⌝))) $$ Hs with ⟨Hau, Hpd⟩
  wp_apply (wp_aaReq _ (aaUpd Γ γR 15 (fun hm => iprop(⌜userOk (principalOf cfgR) hm.username⌝)))
      (fun err => iprop((⌜err = GoInterface.nil⌝ ∗ ∃ cm : apply.ChangePasswordModel, ⌜changePwProposed go!"w" go!"w-pw2" [] cm⌝ ∗
        adminRepliedDL [a0] Γ γR (principalOf cfgR) (irrUserChangePassword cm) (aaQ Γ) L15) ∨ ⌜err ≠ GoInterface.nil⌝)) hAs)
      $$ [$Hlt $Hau] as %ok ⟨Hlt, %err, HΨ, %Hok⟩
  · iframe #
    iintro !> %ctx %cd %Φ !> ⟨Hlt, Hau, #Hctx, #Hce, #Hout⟩ HΦ
    wp_auto
    wp_apply (wp_ChangePw rcl apR [a0] V Γ cfgR γR ctx cd none go!"w" go!"w-pw2" (aaQ Γ) L15 hauth hγR (outTokOk_none _))
        $$ [$Hlt Hau] as %resp %e ⟨Hlt, Hr⟩
    · iframe #
      isplitr
      · ipureintro; decide
      iintro %cm %hcm
      iapply (aaUpd_at Γ γR 15 _ (irrUserChangePassword cm)
        ⟨cm, rfl, hcm.1, hcm.2.1, hcm.2.2.2 (by decide)⟩) $$ Hau
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    icases Hr with (⟨%He, Hr⟩ | %He)
    · ileft; iframe Hr; ipureintro; exact He
    · iright; ipureintro; exact He.1
  icases HΨ with (⟨%He, Hr⟩ | %He)
  rotate_left
  · have hok : ok = false := by
      cases ok
      · rfl
      · exact absurd (Hok.1 rfl) He
    subst hok
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst He
  have hok : ok = true := by
    cases ok
    · exact absurd rfl (Hok.2 rfl)
    · rfl
  subst hok
  icases Hr with ⟨%cm, %hcm, Hr⟩
  imod (aaPend_done [a0] Γ γR γp γf 15 L15 (principalOf cfgR) (irrUserChangePassword cm)
    ⟨cm, rfl, hcm.1, hcm.2.1, hcm.2.2.2 (by decide)⟩) $$ Hpd Hr with ⟨%L16, Hs⟩
  (try wp_auto)
  wp_apply (wp_aaPwRefused a1 go!"w-pw1" go!"UserChangePassword" V Γ γR γp γf L16 Htb (hpe a1 hx1m) (by decide)
      (by decide) hau hauth hγR hnc) $$ [$Hlt Hs] as ⟨Hlt, Hs⟩
  · iframe #
    iexact Hs
  (try wp_auto)
  -- the auth queries at 16
  wp_apply (wp_aaAnswers qcl a1 _ ⟨true, true, true, true, true⟩ V Γ cfgQ γR γp γf 16 L16 hAs hauth hγR aaV_16) $$ [$Hlt Hs]
    as %okq ⟨Hlt, Hs⟩
  · iframe #
    iexact Hs
  cases okq
  · (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  (try wp_auto)
  wp_apply (wp_newUserClient a2 go!"w" go!"w-pw2" V Γ Htb (hpe a2 hx2m) (by decide) (by decide)
      (by decide) hau hauth) $$ [$Hlt] as %w2cl %w2cle ⟨Hlt, Hcl⟩
  · iframe #
  icases Hcl with (⟨%Hcerr, %cfgW2, #HuW2, %hPW2⟩ | %Hcfail)
  rotate_left
  · obtain ⟨Hce', -⟩ := Hcfail
    cases w2cle with
    | nil => exact absurd rfl Hce'
    | ok ei => ?_
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst Hcerr
  (try wp_auto)
  wp_apply (wp_aaUse w2cl a2 go!"w2" go!"w/u6" false V Γ cfgW2 γR γp γf 16 L16 hAs hauth hγR (by decide)
      (fun st h => by rw [hPW2]; exact aaOpen_of_fits_w 16 st h (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) $$ [$Hlt Hs] as %n ⟨Hlt, Hs⟩
  · iframe #
    iexact Hs
  (try wp_auto)
  -- request 16
  icases (aaSess_lb2 Γ γR γp γf 16 L16) $$ Hs with ⟨Hs, #HLs16⟩
  icases (aaSess_call Γ γR γp γf 16 L16 (fun hm => iprop(⌜userOk (principalOf cfgR) hm.username⌝))) $$ Hs with ⟨Hau, Hpd⟩
  wp_apply (wp_aaReq _ (aaUpd Γ γR 16 (fun hm => iprop(⌜userOk (principalOf cfgR) hm.username⌝)))
      (fun err => iprop((⌜err = GoInterface.nil⌝ ∗ adminRepliedDL [a0] Γ γR (principalOf cfgR) (irrUserDelete go!"w") (aaQ Γ) L16) ∨ ⌜err ≠ GoInterface.nil⌝)) hAs)
      $$ [$Hlt $Hau] as %ok ⟨Hlt, %err, HΨ, %Hok⟩
  · iframe #
    iintro !> %ctx %cd %Φ !> ⟨Hlt, Hau, #Hctx, #Hce, #Hout⟩ HΦ
    wp_auto
    wp_apply (wp_UserDelete rcl apR [a0] V Γ cfgR γR ctx cd none go!"w" (aaQ Γ) L16 hauth hγR (outTokOk_none _))
        $$ [$Hlt Hau] as %resp %e ⟨Hlt, Hr⟩
    · iframe #
      isplitr
      · ipureintro; decide
      iapply (aaUpd_at Γ γR 16 _ _ (by rfl)) $$ Hau
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    icases Hr with (⟨%He, Hr⟩ | %He)
    · ileft; iframe Hr; ipureintro; exact He
    · iright; ipureintro; exact He.1
  icases HΨ with (⟨%He, Hr⟩ | %He)
  rotate_left
  · have hok : ok = false := by
      cases ok
      · rfl
      · exact absurd (Hok.1 rfl) He
    subst hok
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst He
  have hok : ok = true := by
    cases ok
    · exact absurd rfl (Hok.2 rfl)
    · rfl
  subst hok
  imod (aaPend_done [a0] Γ γR γp γf 16 L16 (principalOf cfgR) _ (by rfl)) $$ Hpd Hr with ⟨%L17, Hs⟩
  (try wp_auto)
  wp_apply (wp_aaRevoked w2cl a2 _ _ go!"w/r6" V Γ cfgW2 γR γp γf 17 L17 hAs hauth hγR (by decide)
      (fun st h => by rw [hPW2]; exact aaShut_of_fits_w 17 st h (Or.inr (Or.inr (Or.inr rfl))))) $$ [$Hlt Hs] as ⟨Hlt, Hs⟩
  · iframe #
    iexact Hs
  (try wp_auto)
  -- the auth queries at 17
  wp_apply (wp_aaAnswers qcl a1 _ ⟨false, false, true, true, true⟩ V Γ cfgQ γR γp γf 17 L17 hAs hauth hγR aaV_17) $$ [$Hlt Hs]
    as %okq ⟨Hlt, Hs⟩
  · iframe #
    iexact Hs
  cases okq
  · (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  (try wp_auto)
  -- request 17
  icases (aaSess_lb2 Γ γR γp γf 17 L17) $$ Hs with ⟨Hs, #HLs17⟩
  icases (aaSess_call Γ γR γp γf 17 L17 (fun hm => iprop(⌜userOk (principalOf cfgR) hm.username⌝))) $$ Hs with ⟨Hau, Hpd⟩
  wp_apply (wp_aaReq _ (aaUpd Γ γR 17 (fun hm => iprop(⌜userOk (principalOf cfgR) hm.username⌝)))
      (fun err => iprop((⌜err = GoInterface.nil⌝ ∗ adminRepliedDL [a0] Γ γR (principalOf cfgR) (irrAuthDisable) (aaQ Γ) L17) ∨ ⌜err ≠ GoInterface.nil⌝)) hAs)
      $$ [$Hlt $Hau] as %ok ⟨Hlt, %err, HΨ, %Hok⟩
  · iframe #
    iintro !> %ctx %cd %Φ !> ⟨Hlt, Hau, #Hctx, #Hce, #Hout⟩ HΦ
    wp_auto
    wp_apply (wp_AuthDisable rcl apR [a0] V Γ cfgR γR ctx cd none  (aaQ Γ) L17 hauth hγR (outTokOk_none _))
        $$ [$Hlt Hau] as %resp %e ⟨Hlt, Hr⟩
    · iframe #
      iapply (aaUpd_at Γ γR 17 _ _ (by rfl)) $$ Hau
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    icases Hr with (⟨%He, Hr⟩ | %He)
    · ileft; iframe Hr; ipureintro; exact He
    · iright; ipureintro; exact He.1
  icases HΨ with (⟨%He, Hr⟩ | %He)
  rotate_left
  · have hok : ok = false := by
      cases ok
      · rfl
      · exact absurd (Hok.1 rfl) He
    subst hok
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst He
  have hok : ok = true := by
    cases ok
    · exact absurd rfl (Hok.2 rfl)
    · rfl
  subst hok
  imod (aaPend_done [a0] Γ γR γp γf 17 L17 (principalOf cfgR) _ (by rfl)) $$ Hpd Hr with ⟨%L18, Hs⟩
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoString) (l := [a1])
  isplitr
  · ipureintro; rfl
  iintro %lit1 ⟨Hlit1, -⟩
  imod ownSlice_persist _ _ _ $$ Hlit1 with #Hlit1
  (try wp_auto)
  wp_apply (wp_newClient _ [a1] V Htb (plainEndpoints_singleton _ (hpe a1 hx1m))) $$ [$Hlt]
    as %acl %acle ⟨Hlt, Hcl⟩
  · iframe #
  icases Hcl with (⟨%Hcerr, #Hnc, #Htk, #Hnp, #Hcfg⟩ | %Hcfail)
  rotate_left
  · obtain ⟨Hce', -⟩ := Hcfail
    cases acle with
    | nil => exact absurd rfl Hce'
    | ok ei => ?_
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst Hcerr
  ihave ⟨%cfgA, #HuA, %hPA⟩ := anonCli_of_new acl a1 V Γ $$ [Hnc Htk Hnp Hcfg]
  · iframe #
  (try wp_auto)
  wp_apply (wp_aaUse acl a1 go!"anon" go!"anon/u7" true V Γ cfgA γR γp γf 18 L18 hAs hauth hγR (by decide)
      (fun st h => aaOpen_of_fits_anon _ st h)) $$ [$Hlt Hs] as %n ⟨Hlt, Hs⟩
  · iframe #
    iexact Hs
  (try wp_auto)
  -- the auth queries at 18
  wp_apply (wp_aaAnswers qcl a1 _ ⟨false, false, true, true, false⟩ V Γ cfgQ γR γp γf 18 L18 hAs hauth hγR aaV_18) $$ [$Hlt Hs]
    as %okq ⟨Hlt, Hs⟩
  · iframe #
    iexact Hs
  cases okq
  · (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  (try wp_auto)
  -- request 18
  icases (aaSess_lb2 Γ γR γp γf 18 L18) $$ Hs with ⟨Hs, #HLs18⟩
  icases (aaSess_call Γ γR γp γf 18 L18 (fun hm => iprop(⌜userOk (principalOf cfgR) hm.username⌝))) $$ Hs with ⟨Hau, Hpd⟩
  wp_apply (wp_aaReq _ (aaUpd Γ γR 18 (fun hm => iprop(⌜userOk (principalOf cfgR) hm.username⌝)))
      (fun err => iprop((⌜err = GoInterface.nil⌝ ∗ adminRepliedDL [a0] Γ γR (principalOf cfgR) (irrAuthEnable) (aaQ Γ) L18) ∨ ⌜err ≠ GoInterface.nil⌝)) hAs)
      $$ [$Hlt $Hau] as %ok ⟨Hlt, %err, HΨ, %Hok⟩
  · iframe #
    iintro !> %ctx %cd %Φ !> ⟨Hlt, Hau, #Hctx, #Hce, #Hout⟩ HΦ
    wp_auto
    wp_apply (wp_AuthEnable rcl apR [a0] V Γ cfgR γR ctx cd none  (aaQ Γ) L18 hauth hγR (outTokOk_none _))
        $$ [$Hlt Hau] as %resp %e ⟨Hlt, Hr⟩
    · iframe #
      iapply (aaUpd_at Γ γR 18 _ _ (by rfl)) $$ Hau
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    icases Hr with (⟨%He, Hr⟩ | %He)
    · ileft; iframe Hr; ipureintro; exact He
    · iright; ipureintro; exact He.1
  icases HΨ with (⟨%He, Hr⟩ | %He)
  rotate_left
  · have hok : ok = false := by
      cases ok
      · rfl
      · exact absurd (Hok.1 rfl) He
    subst hok
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst He
  have hok : ok = true := by
    cases ok
    · exact absurd rfl (Hok.2 rfl)
    · rfl
  subst hok
  imod (aaPend_done [a0] Γ γR γp γf 18 L18 (principalOf cfgR) _ (by rfl)) $$ Hpd Hr with ⟨%L19, Hs⟩
  (try wp_auto)
  wp_apply (wp_aaRevoked acl a1 _ _ go!"anon/r7" V Γ cfgA γR γp γf 19 L19 hAs hauth hγR (by decide)
      (fun st h => by rw [hPA]; exact aaShut_of_fits_anon st h)) $$ [$Hlt Hs] as ⟨Hlt, Hs⟩
  · iframe #
    iexact Hs
  (try wp_auto)
  wp_apply (wp_aaNotAdmin acl a1 _ V Γ cfgA γR γp γf 19 L19 hAs hauth hγR
      (fun st h => aaUntold_of_fits 19 _ st (Or.inr ⟨rfl, hPA⟩) h)) $$ [$Hlt Hs] as ⟨Hlt, Hs⟩
  · iframe #
    iexact Hs
  (try wp_auto)
  -- the auth queries at 19
  wp_apply (wp_aaAnswers qcl a1 _ ⟨false, false, true, true, true⟩ V Γ cfgQ γR γp γf 19 L19 hAs hauth hγR aaV_19) $$ [$Hlt Hs]
    as %okq ⟨Hlt, Hs⟩
  · iframe #
    iexact Hs
  cases okq
  · (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  (try wp_auto)
  wp_apply wp_Itoa as %s %Hs
  (try wp_auto)
  iapply HΦ
  iframe Hlt

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
