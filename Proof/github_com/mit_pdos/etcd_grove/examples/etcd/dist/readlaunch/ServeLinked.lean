/- Boot the read proxy from the same deployment literal as the KV clients.
   On success the proxy uses the endpoint list returned by Deployment.Endpoints. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.AdequacyClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch.InitLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch.PkgTable
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy.ServeLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial.EtcdGrove.readlaunch
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Net etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch

section serve
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [HasExt idIssueExt] [HasExt netExt] [π : NetProtoGS]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

set_option maxHeartbeats 1600000 in
theorem Serve.wp_proof (v : github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Deployment) (d : Deployment) (proxy : GoString)
    (Γ : DistView) (V : client.WEnv GF) (hauth : Γ.auth = false)
    (ht : 2 ≤ threadBound GF) (hb : threadBound GF ≤ 2 ^ 30) (hfit : grpcRepliesFit)
    (Hfips : crypto.fips140.GodebugFips140Off) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch ∗
       deploymentRepr v d ∗ levelTok 0 ∗
       membersAt (Gg := hG.goose_globalGS) (d.members.map Member.client) Γ ∗
       grpcproxy.proxyAddrAt proxy Γ.kv }}
      (App (App (Val (@! Serve)) (Val #v)) (Val #proxy))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hd, Hlt, Hm, Ha⟩
  ihave #Hmembers := callerMembersAt_of_members _ Γ $$ Hm
  wp_auto
  wp_apply (wp_WellFormed v d Hfips) as %err %Herr
  · iframe #
  cases err with
  | ok i =>
    wp_auto
    iapply HΦ; itrivial
  | nil =>
    wp_auto
    wp_apply (Deployment.wp_Endpoints v d) as %eps Heps
    · iframe #
    iapply fupd_wp
    imod ownSlice_persist _ _ _ $$ Heps with #Heps
    imodintro
    wp_apply (readproxy.Serve.wp_proof proxy eps _ Γ V (members_plain (Herr rfl)) hauth ht hb hfit) $$ [Hlt Ha]
    · iframe # ∗
    iapply HΦ; itrivial

end serve

def serveProg [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]
    (d : Deployment) (proxy : GoString) : Expr :=
  initialize' #() ;;
  App (App (Val (@! Serve)) (deploymentLit d)) (Val #proxy)

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

omit [ExtSemantics clockExt] [ClockSemOk] in
theorem regOk : prometheus.regQsOk regQs :=
  prometheus.regQsOk_of_keys _ _ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
theorem serveBoot [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (Γ : DistView) (d : Deployment) (proxy : GoString)
    (hauth : Γ.auth = false) (hfit : grpcRepliesFit) (Hfips : crypto.fips140.GodebugFips140Off)
    (σ : state) (Hbl : (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] :
    Net.DistBootWpSLT etcdThreads 0 etcdSteps (serveProg d proxy) σ
      iprop(membersAt (Gg := G) (d.members.map Member.client) Γ ∗ grpcproxy.proxyAddrAt (G := G) proxy Γ.kv) := by
  intro hG hGG hL hlo hrb hT
  obtain ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩ := hG
  simp only at hGG hL
  subst hGG hL
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩
  have htb : threadBound etcdDistGF ≤ 2 ^ 30 := by rw [hT]; unfold etcdThreads; omega
  have hmin : 2 ≤ threadBound etcdDistGF := by rw [hT]; unfold etcdThreads; omega
  obtain ⟨V⟩ := etcd_putget_dist.wenv_nonempty (GF := etcdDistGF) mvcc.api.mvccApi_names_nonempty_law_holds
  iintro Hshare Hls Hgs Htok
  icases Net.localStart_fsEnv σ.world $$ Hls with ⟨%hE, -⟩
  icases (threadTok_level0 (GF := etcdDistGF)).1 $$ Htok with ⟨Hlt, -⟩
  imod (prometheus.regKeys_alloc (GF := etcdDistGF) regQs regOk) with ⟨%γreg, Hregs⟩
  letI : prometheus.PromRegGS etcdDistGF := ⟨γreg⟩
  ihave Hns := prometheus.idToks_regsFree (GF := etcdDistGF) regQs $$ Hregs
  ihave Hown := ownInitializing_of_empty (getIsPkgInit (GF := etcdDistGF)) $$ Hgs
  imodintro
  unfold serveProg
  wp_apply (wp_initialize' Hfips ((congrFun hE _).trans Hbl) _ getIsPkgInit_wf) $$ [Hown Hns] as ⟨-, #Hpkg⟩
  · iframe
  wp_bind (deploymentLit d)
  iapply wp_deploymentLit
  iintro %v #Hrepr
  wp_apply (Serve.wp_proof v d proxy Γ V hauth hmin htb hfit Hfips) $$ [Hlt Hshare]
  · iframe # ∗
  all_goals first | done | (ipureintro; rfl) | itrivial

end Perennial.EtcdGrove.readlaunch
