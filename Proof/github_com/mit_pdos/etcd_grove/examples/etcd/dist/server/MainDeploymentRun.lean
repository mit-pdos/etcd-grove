/-
`MainDeploymentLogger`'s and `MainDeployment`'s runs, generic in what member `i`'s `MainLogger` call is given (P4-12):
the start's resources an abstract `R`, available once the deployment is well formed, and the `MainLogger` call a
hypothesis at every configuration `cv`. `MainDeploymentLogger.wp_proof` and `MainDeployment.wp_proof` are their
instances at the start's share; the member's crash boot (P4, `crash/MemberCrashBoot.lean`) their instances at a
generation's resources, the call by `MainLogger.wp_proofRunB` at `K = true`. A defs module (no `wp_proof`), so that the
defs-tier crash boot can use them.

**The random choice** (proposal, `p2-realmain`): the member's program draws a number at every boot and runs `MainLogger` or etcd's own main (`EtcdMain`).
A member with a health address always runs `MainLogger` (zeldovich, 2026-12-28: etcd's `main` would serve `/health` only beside `/metrics`, whose
handler is not specified), so `EtcdMain` is called only at a configuration with no health address. The proof is a case split on the number drawn; `R` goes whole to the branch that runs. The package state is kept until the choice (`ownInitLb g σ0`, any
table `g`), because etcd's main still writes package variables; the `MainLogger` branch ends the start itself.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeployment
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeploymentLogger
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLogger
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.ConfigOf
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.WellFormed
public import Spec.go_uber_org.zap.NewNop
public import Proof.runtime.StartCell
public import Perennial.Proof.github_com.goose_lang.primitive.Link

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`MainDeploymentLogger(d, i, lg)`, generic in the two calls it chooses from** (P4-12; the choice, see the file header): the start's resources `R` (given
once `d` is well formed) are handed to the call that runs, `hML` with the start over or `hEM` with the package state, at the member's configuration
with or without a discovery service (`configReprAt`). -/
theorem MainDeploymentLogger.wp_proofRunAt
    (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_ConfigOf : ConfigOf.spec (GF := GF) (hG := hG))
    (R : IProp GF) (g : GoString → IProp GF) (σ0 : GMap GoString Bool)
    (v : deployment.Deployment) (d : Deployment) (i : Nat) (m : Member) (lg : Loc)
    (Hm : d.members[i]? = some m) (Hfips : crypto.fips140.GodebugFips140Off)
    (hML : ∀ cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config, d.WellFormed →
      {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
          zapLoggerOk lg ∗ threadTok ∗ configReprAt cv d i ∗ startOver ∗ R }}
        (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLogger)) (Val #cv))
          (Val #lg))
      {{ RET #(); True }})
    (hEM : ∀ cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config, d.WellFormed → cv.Health' = go!"" →
      {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
          threadTok ∗ configReprAt cv d i ∗ ownInitLb g σ0 ∗ R }}
        (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.EtcdMain)) (Val #cv))
      {{ RET #(); True }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
        zapLoggerOk lg ∗ threadTok ∗ deploymentRepr (GF := GF) v d ∗ ownInitLb g σ0 ∗ (⌜d.WellFormed⌝ -∗ R) }}
      (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeploymentLogger))
        (Val #v)) (Val #(W64 i))) (Val #lg))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hzlg, Htok, #Hrepr, Hown, HR⟩
  ihave #Pdep : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply (wp_WellFormed v d Hfips) $$ [] as %err %Herr
  · iframe #
  cases err with
  | ok ei =>
    -- the check failed: return
    repeat' (first
      | wp_if_destruct
      | wp_auto)
    iapply HΦ; itrivial
  | nil =>
  have Hd : d.WellFormed := Herr rfl
  obtain ⟨-, -, -, hlen, -⟩ := Hd.members
  have hi : i < d.members.length := (List.getElem?_eq_some_iff.1 Hm).1
  have hlen64 : d.members.length ≤ typed.maxMembers := hlen
  have hlen1000 : d.members.length ≤ 1000 := by unfold typed.maxMembers at hlen; exact hlen
  iunfold deploymentRepr at Hrepr
  icases Hrepr with ⟨#Hmem, %Htok', %Hcfg, #Hwl, %ss, #Hnd, #Hns, #Hds, %Hdt⟩
  ihave %Hsl := ownSlice_len $$ Hmem
  have hsl := Hsl.1
  rw [List.length_map] at hsl
  repeat' (first
    | wp_if_destruct
    | wp_auto)
  -- `i < 0` and `i >= len(d.Members)` are false: `i` is a member's index, below `typed.maxMembers`
  · exfalso; word
  · exfalso; word
  -- `c := ConfigOf(d, i)`
  wp_apply (wp_ConfigOf v d i m Hm hlen64) $$ [] as %cv #Hcv
  · iunfold deploymentRepr
    isplitr; · iexact Hmem
    isplitr; · ipureintro; exact Htok'
    isplitr; · ipureintro; exact Hcfg
    isplitr; · iexact Hwl
    iexists ss
    isplitr; · iexact Hnd
    isplitr; · iexact Hns
    isplitr; · iexact Hds
    ipureintro; exact Hdt
  (try wp_auto)
  ihave HR' := HR $$ %Hd
  -- a health address: `MainLogger`; otherwise the draw
  (try wp_auto)
  by_cases hH : cv.Health' = go!""
  · simp only [hH, _root_.decide_true, Bool.not_true]
    (try wp_auto)
    wp_apply github_com.goose_lang.primitive.wp_RandomUint64 as %x _
    (try wp_auto)
    wp_if_destruct
    · -- `MainLogger(c, lg)`: the start is over
      imod (startOver_intro ⊤ g σ0) $$ Hown with #Hover
      wp_apply (hML cv Hd) $$ [Htok HR']
      · iframe; iframe #
      (try wp_auto)
      iapply HΦ; itrivial
    · -- `EtcdMain(c)`, at a configuration with no health address
      wp_apply (hEM cv Hd hH) $$ [Htok HR' Hown]
      · iframe; iframe #
      (try wp_auto)
      iapply HΦ; itrivial
  · simp only [hH, _root_.decide_false, Bool.not_false]
    (try wp_auto)
    -- `MainLogger(c, lg)`: the start is over
    imod (startOver_intro ⊤ g σ0) $$ Hown with #Hover
    wp_apply (hML cv Hd) $$ [Htok HR']
    · iframe; iframe #
    (try wp_auto)
    iapply HΦ; itrivial

/-- `wp_proofRunAt` at a deployment without a discovery service. **`MainDeploymentLogger(d, i, lg)`, generic in the two calls it chooses from** (P4-12; the choice, see the file header): the start's resources `R` (given
once `d` is well formed) are handed to the call that runs, `hML` with the start over or `hEM` with the package state. -/
theorem MainDeploymentLogger.wp_proofRunR
    (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_ConfigOf : ConfigOf.spec (GF := GF) (hG := hG))
    (R : IProp GF) (g : GoString → IProp GF) (σ0 : GMap GoString Bool)
    (v : deployment.Deployment) (d : Deployment) (i : Nat) (m : Member) (lg : Loc)
    (Hm : d.members[i]? = some m) (Hdisc : d.discovery = []) (Hfips : crypto.fips140.GodebugFips140Off)
    (hML : ∀ cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config, d.WellFormed →
      {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
          zapLoggerOk lg ∗ threadTok ∗ configRepr cv d i ∗ startOver ∗ R }}
        (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLogger)) (Val #cv))
          (Val #lg))
      {{ RET #(); True }})
    (hEM : ∀ cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config, d.WellFormed → cv.Health' = go!"" →
      {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
          threadTok ∗ configRepr cv d i ∗ ownInitLb g σ0 ∗ R }}
        (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.EtcdMain)) (Val #cv))
      {{ RET #(); True }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
        zapLoggerOk lg ∗ threadTok ∗ deploymentRepr (GF := GF) v d ∗ ownInitLb g σ0 ∗ (⌜d.WellFormed⌝ -∗ R) }}
      (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeploymentLogger))
        (Val #v)) (Val #(W64 i))) (Val #lg))
    {{ RET #(); True }} := by
  refine MainDeploymentLogger.wp_proofRunAt wp_WellFormed wp_ConfigOf R g σ0 v d i m lg Hm Hfips (fun cv hwf => ?_) (fun cv hwf hH => ?_)
  · wp_start_folded as ⟨#Hz, Htok, #Hcv0, #Hov, HR⟩
    ihave #Hcv := configReprAt_none (GF := GF) Hdisc $$ Hcv0
    wp_apply (hML cv hwf) $$ [Htok HR]
    · iframe; iframe #
    iapply HΦ; itrivial
  · wp_start_folded as ⟨Htok, #Hcv0, Hown, HR⟩
    ihave #Hcv := configReprAt_none (GF := GF) Hdisc $$ Hcv0
    wp_apply (hEM cv hwf hH) $$ [Htok Hown HR]
    · iframe; iframe #
    iapply HΦ; itrivial

/-- **`MainDeployment(d, i)`, generic in the `MainDeploymentLogger` call** (P4-12): as `MainDeployment.wp_proof`,
the package state and the resources `R` handed to the call `hMDL` at `zap.NewNop()`'s logger. -/
theorem MainDeployment.wp_proofRunR
    (wp_NewNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (R : IProp GF) (g : GoString → IProp GF) (σ0 : GMap GoString Bool) (v : deployment.Deployment) (d : Deployment) (i : Nat)
    (hMDL : ∀ lg : Loc,
      {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
          zapLoggerOk lg ∗ threadTok ∗ deploymentRepr (GF := GF) v d ∗ ownInitLb g σ0 ∗ R }}
        (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeploymentLogger))
          (Val #v)) (Val #(W64 i))) (Val #lg))
      {{ RET #(); True }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
        threadTok ∗ deploymentRepr (GF := GF) v d ∗ ownInitLb g σ0 ∗ R }}
      (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeployment)) (Val #v))
        (Val #(W64 i)))
    {{ RET #(); True }} := by
  wp_start as ⟨Htok, #Hrepr, Hown, HR⟩
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_NewNop as %lg #Hlgz
  (try wp_auto)
  wp_apply (hMDL lg) $$ [Htok Hown HR]
  · iframe; iframe #
  (try wp_auto)
  iapply HΦ; itrivial

/-- **The etcd-main branch from the start's share, with no crash.** What `MainDeploymentLogger.spec` needs of `EtcdMain`. **Nobody has proved it**: the crash
form of the branch is the one that is proved (`crash/`), and this one is a named hypothesis of `MainDeploymentLogger.wp_proof` and `member_boot_dist`.
As it stands a proof would also need the right to register promhttp's two metrics (`embed.metricsRights`), which these specs do not carry. -/
abbrev EtcdMain.atShare.law : Prop :=
  ∀ [go_etcd_io.etcd.cache.v3.Assumptions] [π : NetProtoGS] [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)]
    (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (d : Deployment) (i : Nat) (m : Member)
    (ps : List w64) (ctxs : List (List w8)) (boot : List LogEntry) (lm : lease.Mode) (g : GoString → IProp GF) (σ0 : GMap GoString Bool),
  d.WellFormed → d.members[i]? = some m → crypto.fips140.GodebugFips140Off → net.http.godebugHttpmuxgo121 ≠ go!"1" →
  BootCore ps ctxs boot → BootGoD d ps ctxs → lease.runCfg (GF := GF) lm lm → srvLevels (GF := GF) →
  grpcRepliesFit → storage.diskOk → v3rpc.ServerMethodSets →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
      threadTok ∗ configRepr cv d i ∗ ownInitLb g σ0 ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ memberAreasFresh (GF := GF) (memberDataDir m.name) ∗
      ∃ c : ClusterNames, authExpiryCap d.cfg.auth c.γk ∗ memberShareD (G := hG.goose_globalGS) c lm d ps ctxs boot i }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.EtcdMain)) (Val #cv))
  {{ RET #(); True }}

end proof

end server
end etcd_dist
end EtcdGrove
end Perennial

end
