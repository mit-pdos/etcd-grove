/-
Lean-first (no Rocq counterpart).

# #68 H2b: `hraft_antithesis_robust_nocrash`'s proof, over the tracer's caller laws (helper tp, 2026-11-30)

The statement (`Spec/github_com/hashicorp/raft/examples/antithesis/TopLevelRobustness.lean`) over every
deployment `d`, as the kit's (`hraftnet/TopLevelRobustness.lean`): a well-formed `d` by the bridge from the
deployment's start (the registry, `d`'s addresses and the collector's unset: `robust_of_distProtoLisRBTT`, no
wildcard listener; runs of fewer than `hraftStepBound` steps, each machine's thread bound
`hraftThreadBound`, its main thread's token), the traced start (`Deploy.lean`'s `hraft_ant_start`, at the
start's heap), and each machine's program from its share (converted to its own heap; `ProgsLinked.lean`:
`antithesis`'s first-run boot, the deployment's literal, the entry point's spec over the antithesis `Link`);
a malformed one by the same bridge at no address, every machine returning after its check.

**One hypothesis remains**, `antSrvLaws.law` (`Deploy.lean`): the tracer's caller laws, which helpers rw and rf
are proving (`notes/hraft-antithesis-h2-refinement.md` §9, "Helper tp"). `hraft_antithesis_robust_nocrash_of`
is the composition; the theorem `hraft_antithesis_robust_nocrash` is `hraft_antithesis_robust_nocrash_of`
applied to the law's proof, once it lands. (helper lw) `hraft_antithesis_robust_nocrash_of'` takes only the
open laws (`antOpenLaws`, `SrvLawsLinked.lean`).
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.TopLevelRobustness
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Link
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.ProgsLinked
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.SrvLawsLinked
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.StartAt
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.Machines
public import Dsverify.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Bridge

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Robustness

namespace hraft_ant

section machines
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- **Machine `i` of the deployment**: the orchestrator, a client's, a server's or the collector's. -/
theorem machines_getElem? (d : Deployment) (σ : Nat → state) (i : Nat) (m : Expr × state)
    (h : (machines d σ)[i]? = some m) :
    (i = 0 ∧ m = (orchProg d, σ 0)) ∨
    (∃ c, c < d.kit.clients.length ∧ i = 1 + c ∧ m = (clientProg d c, σ (1 + c))) ∨
    (∃ k, k < d.kit.servers.length ∧ i = 1 + d.kit.clients.length + k ∧
      m = (serverProg d k, σ (1 + d.kit.clients.length + k))) ∨
    (i = 1 + d.kit.clients.length + d.kit.servers.length ∧
      m = (collectorProg d, σ (1 + d.kit.clients.length + d.kit.servers.length))) := by
  unfold machines at h
  rcases i with _ | i
  · left
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  · right
    simp only [List.getElem?_cons_succ] at h
    rw [List.getElem?_append] at h
    split at h
    · rename_i hi
      simp only [List.length_append, List.length_map, List.length_range] at hi
      rw [List.getElem?_append] at h
      split at h
      · obtain ⟨hc, rfl⟩ := hraft_dist.getElem?_map_range _ _ _ _ h
        exact .inl ⟨i, hc, by omega, rfl⟩
      · rename_i hi2
        simp only [List.length_map, List.length_range] at hi2 h
        obtain ⟨hk, rfl⟩ := hraft_dist.getElem?_map_range _ _ _ _ h
        refine .inr (.inl ⟨i - d.kit.clients.length, hk, by omega, ?_⟩)
        congr 2 <;> omega
    · rename_i hi
      simp only [List.length_append, List.length_map, List.length_range] at hi h
      right; right
      have h0 : i - (d.kit.clients.length + d.kit.servers.length) = 0 := by
        rcases Nat.lt_or_ge (i - (d.kit.clients.length + d.kit.servers.length)) 1 with h1 | h1
        · omega
        · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h
      rw [h0] at h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      refine ⟨by omega, ?_⟩
      rw [← h]
      all_goals (congr 2 <;> omega)

end machines

end hraft_ant

namespace github_com.hashicorp.raft.examples.antithesis

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.lib.remote.counter (remoteGF)
open github_com.hashicorp.raft.examples.hraftnet (HK atStart hraftThreadBound hraftStepBound)

/-! ## The machines' shares, by index -/

section shares
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]

/-- Machine `i`'s share (`machines`' numbering): the orchestrator's, client `i - 1`'s, server `i - nc`'s
(raft server `i - nc`), the collector's. -/
def antPs [ρ : RemoteGS] (K : HK GF) (γp : PendNames) (T : SrvT GF) (D : hraft_ant.Deployment) :
    Nat → IProp GF := fun i =>
  if i = 0 then orchShare K γp
  else if i ≤ D.kit.nc then antCliShare K (i - 1)
  else if i ≤ D.kit.nc + D.kit.ns then antSrvShare T D (i - D.kit.nc)
  else collShare (EtcdGrove.HraftAnt.antProto T.ac) T.K.W D

theorem bigSepL_range_mapA {A : Type _} (n : Nat) (f : Nat → A) (Φ : Nat → IProp GF)
    (Ψ : Nat → A → IProp GF) (h : ∀ k, k < n → Φ k ⊢ Ψ k (f k)) :
    ([∗list] k ∈ List.range n, Φ k) ⊢ [∗list] k ↦ x ∈ (List.range n).map f, Ψ k x := by
  rw [BigSepL.bigSepL_map]
  refine BigSepL.bigSepL_mono (fun {k x} hk => ?_)
  have hk' : k < n ∧ x = k := by
    rcases Nat.lt_or_ge k n with hl | hl
    · rw [List.getElem?_range hl] at hk; exact ⟨hl, (Option.some.inj hk).symm⟩
    · rw [List.getElem?_eq_none (by simpa using hl)] at hk; cases hk
  obtain ⟨hl, rfl⟩ := hk'
  exact h x hl

theorem range'_one_bigSepLA (n : Nat) (Φ : Nat → IProp GF) :
    ([∗list] j ∈ List.range' 1 n, Φ j) ⊢ [∗list] k ∈ List.range n, Φ (1 + k) := by
  rw [List.range'_eq_map_range, BigSepL.bigSepL_map]

/-- **The shares' list, by machine.** -/
theorem antPs_split [ρ : RemoteGS] (K : HK GF) (γp : PendNames) (T : SrvT GF) (d : hraft_ant.Deployment)
    (σ : Nat → state) :
    orchShare K γp ∗ ([∗list] c ∈ List.range d.kit.nc, antCliShare K c) ∗
      ([∗list] j ∈ List.range' 1 d.kit.ns, antSrvShare T d j) ∗
      collShare (EtcdGrove.HraftAnt.antProto T.ac) T.K.W d ⊢
      [∗list] i ↦ _m ∈ hraft_ant.machines d σ, antPs K γp T d i := by
  iintro ⟨Ho, Hcs, Hss, Hcol⟩
  ihave Hss := range'_one_bigSepLA d.kit.ns (fun j => antSrvShare T d j) $$ Hss
  unfold hraft_ant.machines
  iapply BigSepL.bigSepL_cons.2
  isplitl [Ho]
  · simp only [antPs, ↓reduceIte]; iexact Ho
  iapply BigSepL.bigSepL_append.2
  isplitl [Hcs Hss]
  · iapply BigSepL.bigSepL_append.2
    isplitl [Hcs]
    · iapply (bigSepL_range_mapA d.kit.clients.length _ (fun c => antCliShare K c)
        (fun k _ => antPs K γp T d (k + 1)) (fun k hk => by
          show antCliShare K k ⊢ antPs K γp T d (k + 1)
          unfold antPs
          rw [if_neg (by omega), if_pos (by simp only [hraft_dist.Deployment.nc]; omega),
            show k + 1 - 1 = k by omega])) $$ Hcs
    simp only [List.length_map, List.length_range]
    iapply (bigSepL_range_mapA d.kit.servers.length _ (fun k => antSrvShare T d (1 + k))
      (fun k _ => antPs K γp T d (k + d.kit.clients.length + 1)) (fun k hk => by
        show antSrvShare T d (1 + k) ⊢ antPs K γp T d (k + d.kit.clients.length + 1)
        unfold antPs
        simp only [hraft_dist.Deployment.nc, hraft_dist.Deployment.ns]
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
          show k + d.kit.clients.length + 1 - d.kit.clients.length = 1 + k by omega])) $$ Hss
  simp only [List.length_append, List.length_map, List.length_range]
  iapply BigSepL.bigSepL_cons.2
  isplitl [Hcol]
  · unfold antPs
    simp only [hraft_dist.Deployment.nc, hraft_dist.Deployment.ns]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    iexact Hcol
  iapply BigSepL.bigSepL_nil.2; iempintro

end shares

/-! ## The shares at a machine's heap -/

section startAt
attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet GooseGlobalGS.gooseInvGS
variable [go_gctx : GoGlobalContext] {GF : BundledGFunctors} [hPre : GooseGpreS GF]
variable [lctx : GoLocalContext] [sem : go.Semantics] [π : NetProtoGS]
variable [package_sem : github_com.hashicorp.raft.Assumptions]
variable [tsem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable (G : GooseGlobalGS .hasLC GF) (Lexts : Exts.LocalGS _ GooseInterp.interps GF)
  (Lheap : NaHeapGS Loc val GF) (Lgs : GoStateGS GF) (Lthr : ThreadGS GF) (Lcr : CrashGS GF)

set_option maxHeartbeats 4000000 in
theorem antSrvShare_at (T : SrvT GF) (D : hraft_ant.Deployment) (j : Nat) :
    antSrvShare (hG := atStart lctx G) T D j ⊢
      antSrvShare (hG := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩) T D j := by
  with_unfolding_all exact .rfl

theorem antCliShare_at [ρ : RemoteGS] (K : HK GF) (c : Nat) :
    antCliShare (hG := atStart lctx G) K c ⊢
      antCliShare (hG := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩) K c := by
  with_unfolding_all exact .rfl

theorem collShare_at (P : EtcdGrove.HraftCollect.ReportProto GF) (W : net.rpc.RpcWorld GF)
    (D : hraft_ant.Deployment) :
    collShare (hG := atStart lctx G) P W D ⊢
      collShare (hG := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩) P W D := by
  with_unfolding_all exact .rfl

theorem adminShare_at (K : HK GF) :
    adminShare (hG := atStart lctx G) K ⊢ adminShare (hG := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩) K := by
  with_unfolding_all exact .rfl

theorem orchShare_at [ρ : RemoteGS] (K : HK GF) (γp : PendNames) :
    orchShare (hG := atStart lctx G) K γp ⊢
      orchShare (hG := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩) K γp := by
  iintro H
  unfold orchShare
  icases H with ⟨Had, #Hrem, #Hmap, #Hpend, Hlib, Hbud⟩
  ihave Had' := adminShare_at G Lexts Lheap Lgs Lthr Lcr K $$ Had
  ihave #Hpend' := hraftnet.pendCtx_at G Lexts Lheap Lgs Lthr Lcr K.g.st γp $$ Hpend
  ihave Hlib' := hraftnet.pendLib_at G Lexts Lheap Lgs Lthr Lcr γp $$ Hlib
  isplitl [Had']; · iexact Had'
  isplitr; · iexact Hrem
  isplitr; · iexact Hmap
  isplitr; · iexact Hpend'
  isplitl [Hlib']; · iexact Hlib'
  iexact Hbud

end startAt

/-! ## The composition -/

/-- A report protocol for a malformed deployment's collector (its share is never used). -/
def trivProto {GF : BundledGFunctors} [GooseExts] : EtcdGrove.HraftCollect.ReportProto GF :=
  ⟨fun _ _ => iprop(True), fun _ _ _ _ => iprop(True), fun _ _ _ => iprop(True), fun _ _ => iprop(True),
    fun _ _ _ _ => by infer_instance, fun _ _ _ => by infer_instance, fun _ _ => by infer_instance⟩

section nocrash
attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet netExts_hasReflect
  GooseGlobalGS.gooseInvGS

/-- **`hraft_antithesis_robust_nocrash`, given the tracer's caller laws** (`antSrvLaws.law`). -/
theorem hraft_antithesis_robust_nocrash_of (HL : antSrvLaws.law) : hraft_antithesis_robust_nocrash.spec := by
  intro gctx lctx sem hs bvi d σ g hfresh hg hl
  have hnetG : (extGlobal netExt g.globalWorld).init := hg.1
  have hnetL : ∀ m ∈ hraft_ant.machines d σ, (extLocal netExt m.2.world).init :=
    fun m hm => (hl m (by simpa using hm)).1
  by_cases hD : hraft_ant.wellFormed d
  · have hnd : (d.kit.addrs ++ [d.collector]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hD.1.nodup, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact fun h => hD.2.2.2 (h ▸ ha)
    have hok : ∀ a ∈ d.kit.addrs ++ [d.collector], addrOk a = true := by
      intro a ha
      rcases List.mem_append.1 ha with h | h
      · exact hD.1.ok a h
      · simp only [List.mem_singleton] at h; subst h; exact hD.2.2.1
    refine github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.robust_of_distProtoLisRBTT
      (GF := remoteGF) (d.kit.addrs ++ [d.collector]) [] (hraft_ant.machines d σ) g hraftThreadBound
      hraftStepBound List.Pairwise.nil (fun _ _ _ h => by simp at h) ?_ ⟨hnd, hok, hnetG, hnetL⟩ hfresh hg hl
    intro G π hrb
    haveI hRB : ReceiptBoundLe remoteGF (2 ^ 62) := ⟨hrb⟩
    iintro #Hreg Hs -
    imod hraft_ant_start (hG := atStart lctx G) HL d hD $$ Hreg Hs
      with ⟨%ρ, %K, %γp, %T, %hKT, Ho, Hcs, Hss, Hcol⟩
    obtain ⟨hKD, hTK⟩ := hKT
    imodintro
    iexists antPs (hG := atStart lctx G) (ρ := ρ) K γp T d
    isplitr
    · ipureintro
      intro i m hm hG hGG hctx hT
      obtain ⟨G', ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
      dsimp only at hGG hctx hT
      subst hGG hctx
      letI hG : HeapGS .hasLC remoteGF := ⟨G', ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
      haveI htb : ThreadBoundLe remoteGF (2 ^ 28) := ⟨hT⟩
      have hrb64 : receiptBound remoteGF ≤ 2 ^ 64 := by
        have := hRB.receiptBound_le; omega
      have hb : receiptBound remoteGF ≤ 2 ^ 64 ∧ threadBound remoteGF ≤ 2 ^ 31 := by
        have := htb.threadBound_le; constructor <;> omega
      rcases hraft_ant.machines_getElem? d σ i m hm with ⟨rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ |
        ⟨k, hk, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · -- the orchestrator
        simp only [antPs, ↓reduceIte]
        iintro HP Hgs -
        iapply (wp_orchProgA EtcdGrove.antithesis.wp_Orch d) $$ [HP] Hgs
        iintro %_
        iexists K, γp
        isplitr; · ipureintro; exact hKD.symm
        iapply orchShare_at G' Lexts Lheap Lgs Lthr Lcr K γp $$ HP
      · -- client `c`
        simp only [antPs]
        rw [if_neg (by omega), if_pos (by simp only [hraft_dist.Deployment.nc]; omega),
          show 1 + c - 1 = c by omega]
        iintro HP Hgs -
        iapply (wp_clientProgA EtcdGrove.antithesis.wp_Client K d hKD.symm hD c (by rw [hKD]; exact hc)
          hrb64) $$ [HP] Hgs
        iapply antCliShare_at G' Lexts Lheap Lgs Lthr Lcr K c $$ HP
      · -- server `k`
        simp only [antPs]
        simp only [hraft_dist.Deployment.nc, hraft_dist.Deployment.ns]
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
          show 1 + d.kit.clients.length + k - d.kit.clients.length = k + 1 by omega]
        iintro HP Hgs Htok
        iapply (wp_serverProgA EtcdGrove.antithesis.wp_Server d k hb) $$ [HP] Hgs Htok
        have hk' : uint.nat (W64 (k : Int)) = k := by
          have : k ≤ 255 := by
            have h1 := hD.1.ns_le
            have h2 : hraft_dist.maxServers = 255 := rfl
            simp only [hraft_dist.Deployment.ns] at h1; omega
          word
        iintro %_
        rw [hk']
        iexists T
        iapply antSrvShare_at G' Lexts Lheap Lgs Lthr Lcr T d (k + 1) $$ HP
      · -- the collector
        simp only [antPs]
        simp only [hraft_dist.Deployment.nc, hraft_dist.Deployment.ns]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        iintro HP Hgs -
        iapply (wp_collectorProgA EtcdGrove.antithesis.wp_Collector _ _ d
          (by have := htb.threadBound_le; omega)) $$ [HP] Hgs
        iintro %_
        iapply collShare_at G' Lexts Lheap Lgs Lthr Lcr _ _ d $$ HP
    · iapply antPs_split (hG := atStart lctx G) (ρ := ρ) K γp T d σ
      iframe Ho Hcs Hss Hcol
  · refine github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.robust_of_distProtoLisRBTT
      (GF := remoteGF) [] [] (hraft_ant.machines d σ) g hraftThreadBound hraftStepBound
      List.Pairwise.nil (fun _ _ _ h => by simp at h) ?_ ⟨List.nodup_nil, by simp, hnetG, hnetL⟩
      hfresh hg hl
    intro G π hrb
    haveI hRB : ReceiptBoundLe remoteGF (2 ^ 62) := ⟨hrb⟩
    iintro - - -
    imodintro
    iexists fun _ => (iprop(True) : IProp remoteGF)
    isplitr
    · ipureintro
      intro i m hm hG hGG hctx hT
      obtain ⟨G', ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
      dsimp only at hGG hctx hT
      subst hGG hctx
      letI hG : HeapGS .hasLC remoteGF := ⟨G', ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
      haveI htb : ThreadBoundLe remoteGF (2 ^ 28) := ⟨hT⟩
      have hb : receiptBound remoteGF ≤ 2 ^ 64 ∧ threadBound remoteGF ≤ 2 ^ 31 := by
        have := hRB.receiptBound_le; have := htb.threadBound_le; constructor <;> omega
      letI ρ0 : RemoteGS := ⟨default, fun _ => none, fun _ _ => default⟩
      rcases hraft_ant.machines_getElem? d σ i m hm with ⟨rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ |
        ⟨k, hk, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · iintro - Hgs -
        iapply (wp_orchProgA EtcdGrove.antithesis.wp_Orch d) $$ [] Hgs
        iintro %hw
        exact absurd hw hD
      · iintro - Hgs -
        iapply (wp_clientProgA_bad EtcdGrove.antithesis.wp_WellFormed d hD c) $$ Hgs
      · iintro - Hgs Htok
        iapply (wp_serverProgA EtcdGrove.antithesis.wp_Server d k hb) $$ [] Hgs Htok
        iintro %hw
        exact absurd hw.1 hD
      · iintro - Hgs -
        iapply (wp_collectorProgA EtcdGrove.antithesis.wp_Collector trivProto
          (⟨fun _ _ => none, default, fun _ => [], fun _ => []⟩ : net.rpc.RpcWorld remoteGF) d
          hb.2) $$ [] Hgs
        iintro %hw
        exact absurd hw hD
    · iapply (BigSepL.bigSepL_intro (P := (iprop(emp) : IProp remoteGF)) (fun _ _ _ => BI.true_intro))
      iempintro

#print axioms hraft_antithesis_robust_nocrash_of

/-- (helper lw) **The theorem over the open laws only** (`SrvLawsLinked.lean`'s `antOpenLaws`: `LeadAcc`, the
vote/pre-vote/TimeoutNow send hypotheses, `aeLaw`, `rxLaws`, `applyLaw`, `bootLaw`, the store laws): every other
law of `antSrvLaws.law` is proved (`antSrvLaws_of`). -/
theorem hraft_antithesis_robust_nocrash_of' (HO : antOpenLaws) : hraft_antithesis_robust_nocrash.spec :=
  hraft_antithesis_robust_nocrash_of (antSrvLaws_of HO)

#print axioms hraft_antithesis_robust_nocrash_of'

end nocrash

end github_com.hashicorp.raft.examples.antithesis
end Perennial
