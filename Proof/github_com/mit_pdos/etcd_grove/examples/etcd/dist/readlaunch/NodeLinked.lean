/- Launch a selected KV slot at the address and rotated endpoints of
   the corresponding client in the checked deployment. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch.ServeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy.NodeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DeploymentClass

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial.EtcdGrove.readlaunch
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Net etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch

open github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote (kvAll)
open github_com.mit_pdos.etcd_grove.examples.lib.remote (RemoteGS)

private theorem sublistLength {xs : List GoString} {xss : List (List GoString)}
    (h : xs ∈ xss) : xs.length ≤ xss.flatten.length := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem h
  simp; omega

section node
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [HasExt idIssueExt] [HasExt netExt] [π : NetProtoGS]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch.Assumptions]
variable [go_etcd_io.etcd.cache.v3.Assumptions] [NaInvG GF] [prometheus.PromRegGS GF] [ρ : RemoteGS]

set_option maxHeartbeats 2400000 in
theorem Node.wp_proof (v : github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Deployment)
    (d : Deployment) (n : Nat) (proxy : GoString) (w : Workload) (i : Nat) (a : GoString)
    (hn : n < 2 ^ 31) (hl : d.nodeList[n]? = some (w, i, a)) (hk : w.kind = W64 0)
    (ht : threadBound GF ≤ 2 ^ 30) (Hfips : crypto.fips140.GodebugFips140Off) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch ∗
       deploymentRepr v d ∗ levelTok 0 ∗
       readproxy.nodeShare (Gg := hG.goose_globalGS) kvAll a (rotateL (d.members.map Member.client) i) proxy }}
      (App (App (App (Val (@! Node)) (Val #v)) (Val #(W64 n))) (Val #proxy))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hd, Hlt, Hsh⟩
  wp_auto
  wp_apply (wp_WellFormed v d Hfips) as %err %Herr
  · iframe #
  cases err with
  | ok i =>
    wp_auto
    iapply HΦ; ipureintro; trivial
  | nil =>
    have hwf := Herr rfl
    have hml : d.members.length ≤ typed.maxMembers := (Deployment.WellFormed.members hwf).2.2.2.1
    wp_auto
    ihave #Hw := deploymentRepr_workloads v d $$ Hd
    ihave #Hn' := deploymentRepr_nodes v d $$ Hd
    icases Hn' with ⟨%ss, #Hn, #Hns⟩
    ihave %Hwl := ownSlice_len _ _ _ $$ Hw
    ihave %Hnl := ownSlice_len _ _ _ $$ Hn
    ihave %Hssl := BigSepL2.bigSepL2_length $$ Hns
    rw [List.length_map] at Hwl
    wp_apply (Deployment.wp_Node v d (W64 n)) as %j %c %ok %Hok
    · iframe #
    cases ok with
    | false =>
      wp_auto
      iapply HΦ; ipureintro; trivial
    | true =>
      obtain ⟨-, hj0, hc0, w', ns, a', hw, hns, ha, hnl'⟩ := Hok rfl
      have hnN : sint.nat (W64 n) = n := by word
      rw [hnN, hl] at hnl'
      cases hnl'
      wp_auto
      have hjw : sint.nat j < d.workloads.length := (List.getElem?_eq_some_iff.1 hw).1
      have hjn : sint.nat j < d.nodes.length := (List.getElem?_eq_some_iff.1 hns).1
      have hcn : sint.nat c < ns.length := (List.getElem?_eq_some_iff.1 ha).1
      obtain ⟨s, hs⟩ : ∃ s, ss[sint.nat j]? = some s := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      ihave #Hs := BigSepL2.bigSepL2_lookup hs hns $$ Hns
      ihave %Hsl := ownSlice_len _ _ _ $$ Hs
      have hjl : sint.Z j < sint.Z v.Workloads'.len := by word
      have hjl' : sint.Z j < sint.Z v.Nodes'.len := by word
      have hcl : sint.Z c < sint.Z s.len := by word
      simp only [hj0, hjl, and_self, ↓reduceIte]
      have hw' : (d.workloads.map Workload.val)[sint.nat j]? = some w.val := by
        rw [List.getElem?_map, hw]; rfl
      icases ownSlice_elem_acc (sint.Z j) w.val v.Workloads' DFrac.discard _ hj0 hw' $$ Hw with ⟨#Hel, -⟩
      iStructNamed Hel
      simp only [Workload.val, hk]
      wp_auto
      simp only [hj0, hjl', and_self, ↓reduceIte]
      wp_apply (wp_load_slice_index v.Nodes' (sint.Z j) ss DFrac.discard s hj0) $$ [] as -
      · iframe #; ipureintro; exact hs
      simp only [hc0, hcl, and_self, ↓reduceIte]
      wp_apply (wp_load_slice_index s (sint.Z c) ns DFrac.discard a hc0) $$ [] as -
      · iframe #; ipureintro; exact ha
      wp_apply (Deployment.wp_Endpoints v d) as %eps Heps
      · iframe #
      imod ownSlice_persist _ _ _ $$ Heps with #Heps
      have hcount := nodeList_length_lt hwf
      rw [nodeList_length_eq hwf] at hcount
      have hsize := sublistLength (List.mem_of_getElem? hns)
      unfold typed.maxMembers at hml
      wp_apply (Rotate.wp_proof (V := GoString) (T := go.string) eps DFrac.discard (d.members.map Member.client) c)
        as %out ⟨-, Hout⟩
      · iframe #
        ipureintro
        intro _
        rw [List.length_map]
        word
      wp_apply (readproxy.Node.wp_proof (ρ := ρ) kvAll c a out _ proxy) $$ [Hlt Hsh Hout]
      · iframe # ∗
        ipureintro; exact ht
      iapply HΦ; itrivial

end node

def nodeProg [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]
    (d : Deployment) (n : Nat) (proxy : GoString) : Expr :=
  initialize' #() ;;
  App (App (App (Val (@! Node)) (deploymentLit d)) (Val #(W64 n))) (Val #proxy)

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

set_option maxHeartbeats 2400000 in
theorem nodeBoot [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch.Assumptions]
    [go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (_Hd : d.WellFormed) (n : Nat) (proxy : GoString) (w : Workload) (i : Nat) (a : GoString)
    (hn : n < 2 ^ 31) (hl : d.nodeList[n]? = some (w, i, a)) (hk : w.kind = W64 0)
    (Hfips : crypto.fips140.GodebugFips140Off) (σ : state)
    (Hbl : (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (ρ : RemoteGS) :
    Net.DistBootWpSLT etcdThreads 0 etcdSteps (nodeProg d n proxy) σ
      (readproxy.nodeShare (Gg := G) (ρ := ρ) kvAll a (rotateL (d.members.map Member.client) i) proxy) := by
  intro hG hGG hL hlo hrb hT
  obtain ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩ := hG
  simp only at hGG hL
  subst hGG hL
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩
  have htb : threadBound etcdDistGF ≤ 2 ^ 30 := by rw [hT]; unfold etcdThreads; omega
  iintro Hshare Hls Hgs Htok
  icases Net.localStart_fsEnv σ.world $$ Hls with ⟨%hE, -⟩
  icases (threadTok_level0 (GF := etcdDistGF)).1 $$ Htok with ⟨Hlt, -⟩
  imod (prometheus.regKeys_alloc (GF := etcdDistGF) regQs regOk) with ⟨%γreg, Hregs⟩
  letI : prometheus.PromRegGS etcdDistGF := ⟨γreg⟩
  ihave Hns := prometheus.idToks_regsFree (GF := etcdDistGF) regQs $$ Hregs
  ihave Hown := ownInitializing_of_empty (getIsPkgInit (GF := etcdDistGF)) $$ Hgs
  imodintro
  unfold nodeProg
  wp_apply (wp_initialize' Hfips ((congrFun hE _).trans Hbl) _ getIsPkgInit_wf) $$ [Hown Hns] as ⟨-, #Hpkg⟩
  · iframe
  wp_bind (deploymentLit d)
  iapply wp_deploymentLit
  iintro %v #Hrepr
  wp_apply (Node.wp_proof (ρ := ρ) v d n proxy w i a hn hl hk htb Hfips) $$ [Hlt Hshare]
  · iframe # ∗
  all_goals first | done | (ipureintro; rfl) | itrivial

end Perennial.EtcdGrove.readlaunch
