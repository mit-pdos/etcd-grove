/- Lean-first (no Rocq counterpart).

# `etcd/dist/kvremote`: M1, `etcd_kv_safe_nocrash`, from the crash proof and the two laws that are still open (proposal, 2026-12-26)

**A proposal, not approved: it changes the proof of a top-level theorem.** `etcd_kv_safe_nocrash_of` proves `etcd_kv_safe_nocrash.spec`, whose statement
does not change, from the crash cluster start (`crash/m1/ClusterStartNoneLinked.lean`) and the KV clients' own boots (`AdequacyClient.lean`). Until then the members
were booted by a proof of their own, with no crash. `hhost` is `embed`'s `init()`; `hEM` is the branch of the member's program that runs etcd's own main. Nobody
has proved them, so this proves no deployment safe. A linking module.
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.KvShape
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.AdequacyClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsStart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.Defs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AddrPlain
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Shares
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.BootBad
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NoCrashTransfer
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberCrashBoot
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.ClusterStartNoneLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DistCorruptLinksLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness go_etcd_io.raft.v3 Net
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
open github_com.mit_pdos.etcd_grove.examples.lib.remote
attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasFs etcdNetExts_hasNet etcdNetExts_hasReflect etcdFsSemStall GooseGlobalGS.gooseInvGS etcdNetExts_hasClock
  etcdFsSemOk

section members
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [cl_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- What the crash cluster start leaves for the members. -/
def kvMembersC (d : Deployment) (Γ : DistView) : IProp etcdDistGF :=
  letI := etcdNetExtsCrashInterpD4b
  iprop(∃ Pc : Nat → GooseLocalGS etcdDistGF → IProp etcdDistGF,
    ⌜∀ (i : Nat) (m : Member) (env : GoString → GoString), d.members[i]? = some m →
      env go!"ETCD_VERIFY" = go!"" → env go!"GRPC_BINARY_LOG_FILTER" = go!"" →
      Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
        (serverProg d i) env (Pc i)⌝ ∗
    [∗list] i ↦ m ∈ d.members, ∀ (L : GooseLocalGS etcdDistGF) (σ : state),
      ⌜L.goose_go_local_context = lctx⌝ -∗
      ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
      ⌜ServerStart m σ⌝ -∗
      Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
      ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L)

theorem kvMembersC_law (d : Deployment) (Hd : d.WellFormed) (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    (Hrb : receiptBound etcdDistGF ≤ etcdSteps) (ha : d.cfg.auth = false)
    (hhost : distDefaultHost.law) (hEM : Skel.distMainBranch.law) :
    member_boot_dist.law (GF := etcdDistGF) (Gg := G) (fun γk => kvSysNs0 γk gstOfNs) d (kvMembersC d) := by
  have Hbc : BootCore (distPs d) (distCtxs d) boot := Hbf
  have hcs := clusterStartDCC_none d Hd boot Hbf Henv Hfips Hmux Hrb Skel.corruptLinksAtD hhost hEM
  simp only [ha, Bool.false_eq_true, ↓reduceIte] at hcs
  unfold member_boot_dist.law
  iintro #Hreg Hs
  imod hcs $$ Hreg Hs with ⟨%c, %Pc, %Hc, -, Hkv, #Hcs, -, %Hwp, Hfirst⟩
  ihave Hsys := kvSysNs_boot kvAll c.γk Hc.1 (distPs d) _ (srvBootLogOk_of_BootLog _ _ _ Hbc.boot) $$ Hkv
  imodintro
  iexists c.view
  isplitr
  · ipureintro; rfl
  isplitl [Hsys]
  · rw [show c.view.kv = c.γk from rfl]
    iexact Hsys
  isplitr
  · rw [clusterMembersOf_eq]
    iexact Hcs
  · iunfold kvMembersC
    iexists Pc
    iframe Hfirst
    ipureintro; exact Hwp

/-- The members' part of the boot, at the start states. -/
theorem kvMembers_first {d : Deployment} {σs : List state}
    (Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (Pc : Nat → GooseLocalGS etcdDistGF → IProp etcdDistGF) :
    ([∗list] i ↦ m ∈ d.members, ∀ (L : GooseLocalGS etcdDistGF) (σ : state),
      ⌜L.goose_go_local_context = lctx⌝ -∗
      ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
      ⌜ServerStart m σ⌝ -∗
      Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
      ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) ⊢
    [∗list] i ↦ m ∈ servers d σs, ∀ L : GooseLocalGS etcdDistGF,
      ⌜L.goose_go_local_context = lctx⌝ -∗
      ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
      Net.fsStartResG L (extLocal Fs.fsExt m.2.world) -∗
      ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L := by
  have hsl : (servers d σs).length = d.members.length := by simp [servers, Hσs.1]
  let Ψ : Nat → IProp etcdDistGF := fun i => iprop(∀ (L : GooseLocalGS etcdDistGF) (σ : state),
      ⌜L.goose_go_local_context = lctx⌝ -∗
      ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
      ⌜∃ (hi : i < d.members.length), ServerStart d.members[i] σ⌝ -∗
      Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
      ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L)
  refine (BigSepL.bigSepL_mono (Ψ := fun i _ => Ψ i) (fun {i m} hm => ?_)).trans
    ((bigSepL_idx' Ψ d.members (servers d σs) hsl.symm).trans
      (BigSepL.bigSepL_mono (fun {i m} hm => ?_)))
  · iintro H %L %σ %hL %hth %hS Hfs Hgs
    obtain ⟨hi, hS⟩ := hS
    obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.1 hm
    iapply H $$ %L %σ %hL %hth %hS Hfs Hgs
  · unfold servers at hm
    rw [List.getElem?_mapIdx] at hm
    obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hm
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hσ
    have hi' : i < d.members.length := Hσs.1 ▸ hi
    have hS := Hσs.2 (d.members[i], σs[i]) (List.mem_iff_getElem.mpr
      ⟨i, by simp [List.length_zip]; omega, by simp [List.getElem_zip]⟩)
    iintro H %L %hL %hth Hfs Hgs
    iapply H $$ %L %_ %hL %hth %(⟨hi', hS⟩ : ∃ (hi : i < d.members.length), ServerStart d.members[i] _) Hfs Hgs

theorem kvMembers_wp {d : Deployment} {σs : List state} (Hσs : σs.length = d.members.length)
    {Q : Nat → Expr → (GoString → GoString) → Prop}
    (HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (Hbinlog : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hwp : ∀ (i : Nat) (m : Member) (env : GoString → GoString), d.members[i]? = some m →
      env go!"ETCD_VERIFY" = go!"" → env go!"GRPC_BINARY_LOG_FILTER" = go!"" → Q i (serverProg d i) env) :
    ∀ (i : Nat) (m : Expr × state), (servers d σs)[i]? = some m → Q i m.1 (extLocal Fs.fsExt m.2.world).env := by
  intro i m hm
  unfold servers at hm
  rw [List.getElem?_mapIdx] at hm
  obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hm
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hσ
  have hi' : i < d.members.length := Hσs ▸ hi
  exact Hwp i d.members[i] _ (List.getElem?_eq_getElem hi') (HEnv _ (List.getElem_mem _)) (Hbinlog _ (List.getElem_mem _))
end members

/-- **The machines the crash theorem keeps up**: the orchestrator's share, then each client machine's at its index, its address and the members' client
addresses rotated by the index. -/
def kvStableShare [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (d : Deployment) (w : Workload) (ns : List GoString) (ρ : RemoteGS) : Nat → IProp etcdDistGF
  | 0 => kvOrchPreNs (GF := etcdDistGF) (ρ := ρ) (d.members.map Member.client) ns w.ops
  | k + 1 => match d.nodeList[k]? with
    | some (_, c, a) => kvNodePreNs (GF := etcdDistGF) (ρ := ρ) kvAll (W64 c) a (rotateL (d.members.map Member.client) c)
    | none => iprop(True)

theorem kvStableShare_node [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    {d : Deployment} {w : Workload} {ns : List GoString} {ρ : RemoteGS} {k : Nat} {w' : Workload} {c : Nat} {a : GoString}
    (hk : d.nodeList[k]? = some (w', c, a)) :
    kvStableShare d w ns ρ (k + 1) =
      kvNodePreNs (GF := etcdDistGF) (ρ := ρ) kvAll (W64 c) a (rotateL (d.members.map Member.client) c) := by
  simp only [kvStableShare, hk]

/-- **The crash boot of a deployment of M1's scope**: the members from the crash cluster start, the orchestrator and the client machines from
their own boots (`AdequacyClient.lean`). -/
theorem kvBootC_of (hhost : distDefaultHost.law) (hEM : Skel.distMainBranch.law) :
    EtcdBootCAt (fun d => KvOnly d ∧ d.cfg.auth = false) := by
  intro _ _ _ _ _ _ _ _ _ d Hd Hscope σs σc σn Hp Hfips Hmux G hb
  obtain ⟨boot, Hbf, Henv, Hσs, Hσc, Hσn, HEnv, Hbinlog⟩ := Hp
  have hblS : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"" :=
    fun σ h => Hbinlog σ (List.mem_append_left _ (List.mem_append_left _ h))
  iintro Hs
  imod netProto_alloc ⊤ with ⟨%π, #Hreg⟩
  have hlaw := kvMembersC_law d Hd boot Hbf Henv Hfips Hmux hb Hscope.2 hhost hEM
  rcases kvOnly_shape Hd Hscope.1 with ⟨hw0, hn0⟩ | ⟨w, ns, hw1, hn1, hb1, hb2, hb3⟩
  · have hc0 : σc = [] := by
      have := Hσc.1; rw [hw0] at this; exact List.eq_nil_of_length_eq_zero (by simpa using this)
    have hn0' : σn = [] := by
      have := Hσn.1
      simp only [Deployment.nodeList, hw0, List.zip_nil_left, List.flatMap_nil, List.length_nil] at this
      exact List.eq_nil_of_length_eq_zero this
    subst hc0 hn0'
    simp only [Deployment.addrs, hn0, List.flatten_nil, List.append_nil]
    imod hlaw $$ Hreg Hs with ⟨%Γ, -, -, -, HMS⟩
    iunfold kvMembersC at HMS
    icases HMS with ⟨%Pc, %Hwp, Hfirst⟩
    imodintro
    iexists Pc, (fun _ => (iprop(True) : IProp etcdDistGF))
    isplitr
    · ipureintro
      exact kvMembers_wp (Q := fun i e env => Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps e env (Pc i))
        Hσs.1 HEnv hblS Hwp
    isplitr
    · ipureintro
      intro j m hm
      simp [clients, nodeMachines] at hm
    isplitl
    · iapply kvMembers_first Hσs Pc $$ Hfirst
    · simp only [clients, nodeMachines, List.mapIdx_nil, List.append_nil]
      iapply BigSepL.bigSepL_nil.2
      iempintro
  · obtain ⟨σo, rfl⟩ : ∃ σo, σc = [σo] := by
      have := Hσc.1
      rw [hw1] at this
      rcases σc with _ | ⟨σo, _ | ⟨_, _⟩⟩
      · simp at this
      · exact ⟨σo, rfl⟩
      · simp at this
    have hσn : σn.length = ns.length := by rw [Hσn.1, nodeList_length hw1 hn1]
    have hcl : (clients d [σo]).length = 1 := by simp [clients]
    imod (kv_start_deployment (GF := etcdDistGF) (fun γk => kvSysNs0 γk gstOfNs)
        (fun γk γr => kvSysNs γk γr gstOfNs) (kvSysNs_upInit kvAll) d w ns hw1 hn1 Hd.addrs.1
        ⟨by unfold etcdSteps at hb; omega, hb1, hb2, hb3⟩ (kvMembersC d) hlaw) $$ Hreg Hs
      with ⟨%Γ, %γr, %ρ, %Hauth, HMS, Ho, #Hmem, #Ha⟩
    iunfold kvMembersC at HMS
    icases HMS with ⟨%Pc, %Hwp, Hfirst⟩
    have Hnodes : (iprop(□ membersAt (GF := etcdDistGF) (d.members.map Member.client) Γ ∗
        □ [∗list] a ∈ ns, remoteAddr (kvRG (GF := etcdDistGF) kvAll (kvSysNs Γ.kv γr gstOfNs) kvEop) a) : IProp etcdDistGF) ⊢
        [∗list] k ↦ _x ∈ nodeMachines d σn, kvStableShare d w ns ρ (k + 1) :=
      bigSepL_of_box _ _ (fun k x hk => by
        try dsimp only
        have hkl : k < d.nodeList.length := by
          have := (List.getElem?_eq_some_iff.1 hk).1
          simp only [nodeMachines, List.length_mapIdx] at this
          rw [nodeList_length hw1 hn1]; omega
        obtain ⟨⟨w', c', a⟩, hx⟩ : ∃ x, d.nodeList[k]? = some x := ⟨_, List.getElem?_eq_getElem hkl⟩
        rw [kvStableShare_node hx]
        iintro ⟨#Hm, #Ha'⟩
        iunfold kvNodePreNs
        iexists Γ, γr
        isplitr
        · ipureintro
          exact ⟨Hauth, rotateL_plain Hd c', EtcdGrove.rpctypesEtcdError_asTarget,
            etcd_putget_dist.wenv_nonempty mvcc.api.mvccApi_names_nonempty_law_holds⟩
        isplitl []
        · iapply (membersAt_sub Γ (fun a h => mem_rotateL h)) $$ Hm
        · obtain ⟨j, hj⟩ := List.getElem?_of_mem (nodeList_addr hw1 hn1 hx)
          iapply (BigSepL.bigSepL_lookup hj) $$ Ha')
    imodintro
    iexists Pc, kvStableShare d w ns ρ
    isplitr
    · ipureintro
      exact kvMembers_wp (Q := fun i e env => Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps e env (Pc i))
        Hσs.1 HEnv hblS Hwp
    isplitr
    · ipureintro
      intro j m hm
      have hbl := Hbinlog m.2 (machines_env (d := d) (by
        have := List.mem_of_getElem? hm
        simp only [machines, List.append_assoc]
        exact List.mem_append_right _ this))
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [List.getElem?_append_left (by omega)] at hm
        simp only [clients, List.mapIdx_cons, List.mapIdx_nil, List.getElem?_cons_zero, Option.some.injEq] at hm
        subst hm
        show Net.DistBootWpSLT etcdThreads 0 etcdSteps (clientProg d 0) σo (kvStableShare d w ns ρ 0)
        exact kvOrchBoot d Hscope.1 Hfips 0 w ns (by omega) (by rw [hw1]; rfl) (by rw [hn1]; rfl) σo hbl ρ
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        rw [List.getElem?_append_right (by omega), hcl, Nat.add_sub_cancel] at hm
        unfold nodeMachines at hm
        rw [List.getElem?_mapIdx] at hm
        obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hm
        have hkl : k < d.nodeList.length := by
          have := (List.getElem?_eq_some_iff.1 hσ).1
          rw [nodeList_length hw1 hn1]; omega
        obtain ⟨⟨w', c', a⟩, hx⟩ : ∃ x, d.nodeList[k]? = some x := ⟨_, List.getElem?_eq_getElem hkl⟩
        show Net.DistBootWpSLT etcdThreads 0 etcdSteps (nodeProg d k) σ (kvStableShare d w ns ρ (k + 1))
        rw [kvStableShare_node hx]
        exact kvNodeBoot d Hscope.1 Hfips k w' c' a (by rw [nodeList_length hw1 hn1] at hkl; omega) hx σ hbl ρ
    isplitl [Hfirst]
    · iapply kvMembers_first Hσs Pc $$ Hfirst
    · iapply BigSepL.bigSepL_append.2
      isplitl [Ho]
      · simp only [clients, List.mapIdx_cons, List.mapIdx_nil]
        iapply BigSepL.bigSepL_singleton.2
        iunfold kvStableShare
        iunfold kvOrchPreNs
        iexists Γ, γr
        isplitr
        · ipureintro; exact Hauth
        iframe Ho
        iexact Hmem
      · rw [hcl]
        iapply Hnodes
        isplitr
        · imodintro
          iexact Hmem
        · imodintro
          iexact Ha

/-- **`etcd_kv_safe_nocrash.spec` from the two open laws** (see the file header): the crash theorem of M1's scope, at the executions in which every machine
stays up (`RobustWithAssumption.all_stable`). A malformed deployment stops at its check. -/
theorem etcd_kv_safe_nocrash_of (hhost : distDefaultHost.law) (hEM : Skel.distMainBranch.law) : etcd_kv_safe_nocrash.spec := by
  intro _ _ _ _ _ d Hscope boot Hbf Henv σs σc σn g Hσs Hσc Hσn HEnv Hbinlog Hfips Hmux
  rw [show machines d σs σc σn = servers d σs ++ (clients d σc ++ nodeMachines d σn) by
    simp only [machines, List.append_assoc]]
  refine @RobustWithAssumption.all_stable etcdNetExts etcdNetExtsReal _ _ _ _ _ _ _ _ ?_
  refine etcdNetExts_robust_stall ?_
  have Hfs : ∀ m, m ∈ servers d σs ++ (clients d σc ++ nodeMachines d σn) →
      Fs.FsInit (extLocal Fs.fsExt m.2.world) := fun m hm =>
    machines_fsInit Hσs.2 Hσc.2 Hσn.2 Hσs.1 (by simpa [machines, List.append_assoc] using hm)
  by_cases Hd : d.WellFormed
  · exact robust_of_dist_crash_adequacy_etcdNet idIssue_crash_interp (GF := etcdDistGF) d.addrs
      (servers d σs) (clients d σc ++ nodeMachines d σn) g etcdThreads etcdSteps 0 (Nat.zero_le _)
      Hd.addrs.1 Hd.addrs.2 Hfs
      (fun _ hb => kvBootC_of hhost hEM d Hd Hscope σs σc σn ⟨boot, Hbf, Henv, Hσs, Hσc, Hσn, HEnv, Hbinlog⟩ Hfips Hmux hb)
  · refine robust_of_dist_crash_adequacy_etcdNet idIssue_crash_interp (GF := etcdDistGF) []
      (servers d σs) (clients d σc ++ nodeMachines d σn) g etcdThreads etcdSteps 0 (Nat.zero_le _)
      List.nodup_nil (by simp) Hfs (fun _ hb => ?_)
    obtain ⟨Hc, Hst⟩ := etcdBootCBad_holds hhost d Hd σs σc σn Hfips Hbinlog hb
    iintro -
    imodintro
    iexists (fun _ (L : GooseLocalGS etcdDistGF) => ownGoState (hG := L.goose_go_stateGS) ∅),
      (fun _ => (iprop(True) : IProp etcdDistGF))
    isplitr
    · ipureintro
      exact Hc
    isplitr
    · ipureintro
      exact Hst
    isplitl
    · iapply (BigSepL.bigSepL_intro (P := (iprop(emp) : IProp etcdDistGF)) (fun _ _ _ => by
        iintro - %L %_ %_ - Hgs
        imodintro
        iexact Hgs))
      iempintro
    · iapply (BigSepL.bigSepL_intro (P := (iprop(emp) : IProp etcdDistGF)) (fun _ _ _ => BI.true_intro))
      iempintro

#print axioms etcd_kv_safe_nocrash_of

end Perennial.EtcdGrove.etcd_dist
end
