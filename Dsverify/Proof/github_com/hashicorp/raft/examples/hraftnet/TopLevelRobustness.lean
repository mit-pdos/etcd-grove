/-
The hraft kit's top-level results (`Spec/github_com/hashicorp/raft/examples/hraftnet/TopLevelRobustness.lean`),
proved over every deployment `d` (notes/dsv-hraft.md, "The deployment"), as craq's and vr's but with the
deployment a Go value: a well-formed `d` (`d.WF`) by the bridge from the deployment's start (the registry,
`d`'s addresses unset: dsv-epaxos's `robust_of_distProtoLisRBTT`, no wildcard listener; runs of fewer than
`hraftStepBound` steps, each machine's thread bound `hraftThreadBound`, its main thread's token), the kit's
start (`hraft_start d`, at the start's heap `atStart lctx G`: `StartAt.lean`), and each machine's program
from its share (converted to its own heap, `orchShare_at`, `cliShare_at`, `srvShare_at`;
`ProgsLinked.lean`: `hraftnet`'s first-run boot, the deployment's literal, the entry point's spec over the
kit's links, `Link.lean`); a malformed one by the same bridge at no address, every machine returning after
its check (`wp_*Prog_bad`).
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.TopLevelRobustness
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.Link
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.StartAt
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.ProgsLinked
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.Machines
public import Dsverify.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Bridge
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.StableBoot
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.BootLinked

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Robustness

namespace github_com.hashicorp.raft.examples.hraftnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.lib.remote.counter (remoteGF)

/-! ## The machines' shares, by index -/

section shares
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]

/-- Machine `i`'s share (`machines`' numbering, `nc` clients): the orchestrator's, client `i - 1`'s,
server `i - nc`'s. -/
def kitPs [ρ : RemoteGS] (K : HK GF) (γp : PendNames) (nc : Nat) : Nat → IProp GF := fun i =>
  if i = 0 then orchShare K γp else if i ≤ nc then cliShare K (i - 1) else srvShare K (i - nc)

/-- A big separating conjunction over `List.range n` as one over the list `(List.range n).map f`,
by index. -/
theorem bigSepL_range_map {A : Type _} (n : Nat) (f : Nat → A) (Φ : Nat → IProp GF)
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

theorem range'_one_bigSepL (n : Nat) (Φ : Nat → IProp GF) :
    ([∗list] j ∈ List.range' 1 n, Φ j) ⊢ [∗list] k ∈ List.range n, Φ (1 + k) := by
  rw [List.range'_eq_map_range, BigSepL.bigSepL_map]

/-- **The shares' list, by machine** (`machines d σ` with `d`'s `nc` clients and `ns` servers). -/
theorem kitPs_split [ρ : RemoteGS] (K : HK GF) (γp : PendNames) (d : hraft_dist.Deployment)
    (σ : Nat → state) :
    orchShare K γp ∗ ([∗list] c ∈ List.range d.clients.length, cliShare K c) ∗
      ([∗list] j ∈ List.range' 1 d.servers.length, srvShare K j) ⊢
      [∗list] i ↦ _m ∈ hraft_dist.machines d σ, kitPs K γp d.clients.length i := by
  iintro ⟨Ho, Hcs, Hss⟩
  ihave Hss := range'_one_bigSepL d.servers.length (fun j => srvShare K j) $$ Hss
  unfold hraft_dist.machines
  iapply BigSepL.bigSepL_cons.2
  isplitl [Ho]
  · simp only [kitPs, ↓reduceIte]; iexact Ho
  iapply BigSepL.bigSepL_append.2
  isplitl [Hcs]
  · iapply (bigSepL_range_map d.clients.length _ (fun c => cliShare K c)
      (fun k _ => kitPs K γp d.clients.length (k + 1)) (fun k hk => by
        show cliShare K k ⊢ kitPs K γp d.clients.length (k + 1)
        unfold kitPs
        rw [if_neg (by omega), if_pos (by omega), show k + 1 - 1 = k by omega])) $$ Hcs
  · rw [List.length_map, List.length_range]
    iapply (bigSepL_range_map d.servers.length _ (fun k => srvShare K (1 + k))
      (fun k _ => kitPs K γp d.clients.length (k + d.clients.length + 1)) (fun k hk => by
        show srvShare K (1 + k) ⊢ kitPs K γp d.clients.length (k + d.clients.length + 1)
        unfold kitPs
        rw [if_neg (by omega), if_neg (by omega),
          show k + d.clients.length + 1 - d.clients.length = 1 + k by omega])) $$ Hss

end shares

section nocrash
attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet netExts_hasReflect
  GooseGlobalGS.gooseInvGS

/-- **The hraft kit, closed, over every deployment** (see the statement's file). -/
theorem hraft_nocrash_robust : hraft_nocrash_robust.spec := by
  intro gctx lctx sem hs bvi d σ g hfresh hg hl
  have hnetG : (extGlobal netExt g.globalWorld).init := hg.1
  have hnetL : ∀ m ∈ hraft_dist.machines d σ, (extLocal netExt m.2.world).init :=
    fun m hm => (hl m (by simpa using hm)).1
  by_cases hD : d.WF
  · refine github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.robust_of_distProtoLisRBTT
      (GF := remoteGF) d.addrs [] (hraft_dist.machines d σ) g hraftThreadBound hraftStepBound
      List.Pairwise.nil (fun _ _ _ h => by simp at h) ?_ ⟨hD.nodup, hD.ok, hnetG, hnetL⟩ hfresh hg hl
    intro G π hrb
    haveI hRB : ReceiptBoundLe remoteGF (2 ^ 62) := ⟨hrb⟩
    iintro #Hreg Hs -
    imod hraft_start (hG := atStart lctx G) d hD $$ Hreg Hs with ⟨%ρ, %K, %γp, %hKD, Ho, Hcs, Hss⟩
    imodintro
    iexists kitPs (hG := atStart lctx G) (ρ := ρ) K γp d.clients.length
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
      rcases hraft_dist.machines_getElem? d σ i m hm with ⟨rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ |
        ⟨k, hk, rfl, rfl⟩
      · simp only [kitPs, ↓reduceIte]
        iintro HP Hgs -
        rw [← hKD]
        iapply (wp_orchProg EtcdGrove.hraftnet.wp_Orch K γp) $$ [HP] Hgs
        iapply orchShare_at G' Lexts Lheap Lgs Lthr Lcr K γp $$ HP
      · simp only [kitPs]
        rw [if_neg (by omega), if_pos (by omega), show 1 + c - 1 = c by omega]
        iintro HP Hgs -
        rw [← hKD] at hc ⊢
        iapply (wp_clientProg EtcdGrove.hraftnet.wp_Client K c hc hrb64) $$ [HP] Hgs
        iapply cliShare_at G' Lexts Lheap Lgs Lthr Lcr K c $$ HP
      · simp only [kitPs]
        rw [if_neg (by omega), if_neg (by omega),
          show 1 + d.clients.length + k - d.clients.length = k + 1 by omega]
        iintro HP Hgs Htok
        rw [← hKD] at hk ⊢
        iapply (wp_serverProg EtcdGrove.hraftnet.wp_Server K k hk hb) $$ [HP] Hgs Htok
        iapply srvShare_at G' Lexts Lheap Lgs Lthr Lcr K (k + 1) $$ HP
    · iapply kitPs_split (hG := atStart lctx G) (ρ := ρ) K γp d σ
      iframe Ho Hcs Hss
  · refine github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.robust_of_distProtoLisRBTT
      (GF := remoteGF) [] [] (hraft_dist.machines d σ) g hraftThreadBound hraftStepBound
      List.Pairwise.nil (fun _ _ _ h => by simp at h) ?_ ⟨List.nodup_nil, by simp, hnetG, hnetL⟩
      hfresh hg hl
    intro G π hrb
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
      rcases hraft_dist.machines_getElem? d σ i m hm with ⟨rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ |
        ⟨k, hk, rfl, rfl⟩
      · iintro - Hgs -
        iapply (wp_orchProg_bad EtcdGrove.hraftnet.wp_WellFormed d hD) $$ Hgs
      · iintro - Hgs -
        iapply (wp_clientProg_bad EtcdGrove.hraftnet.wp_WellFormed d hD c) $$ Hgs
      · iintro - Hgs -
        iapply (wp_serverProg_bad EtcdGrove.hraftnet.wp_WellFormed d hD k) $$ Hgs
    · iapply (BigSepL.bigSepL_intro (P := (iprop(emp) : IProp remoteGF)) (fun _ _ _ => BI.true_intro))
      iempintro

#print axioms hraft_nocrash_robust

/-- **`hraft_nocrash_robust` at the kit's old deployment** (the statement's file). -/
theorem hraft_nocrash_robust_kit : hraft_nocrash_robust_kit.spec := by
  intro _ _ _ _ _ σ g
  exact hraft_nocrash_robust hraft_dist.kitDeployment σ g

end nocrash

/-! ## `hraft_robust`: servers that crash and restart

Over the crash bridge with the thread bound and the registry (`Net.robust_of_netFsBootT`,
`Net/Statement/NetFsBridgeT.lean`), at `kvraftGF` (`kvraftExts`), as the no-crash theorem: a well-formed
deployment at its addresses (`hD`): the start (`hraft_start d`, at the start's heap `atStartFs lctx G`),
the stable machines (the orchestrator and the clients: `ProgsLinked.lean`'s programs, over the net and
file extensions), every restartable server's generations (`rserver.rsrvPc_crashBoot`) and first
generation from its share and its machine's first file system, an empty root at `hraftDataDir`
(`rserver.rsrvPc_first`); a malformed one at no address, every generation of every machine returning
after its check (`rserver.rserverBad_crashBoot`, `wp_*Prog_bad`). -/

section crash
open NetFs
attribute [local instance] kvraftExts kvraftExtsSemantics kvraftExtsInterp kvraftExtsCrashInterp
  kvraftExts_hasNet kvraftExts_hasFs kvraftExts_hasReflect GooseGlobalGS.gooseInvGS

/-- **hraft with servers that crash and restart, over every deployment** (the statement's file,
`hraft_robust`). -/
theorem hraft_robust : hraft_robust.spec := by
  intro gctx lctx sem hs rs bvi d σ g hdir
  by_cases hD : d.WF
  · refine robust_of_netFsBootT (GF := kvraftGF) d.addrs (hraft_dist.crashServers d σ)
      (hraft_dist.stableMachines d σ) g hraftThreadBound hraftStepBound hD.nodup hD.ok ?_
    intro G π hrb
    haveI hRB : ReceiptBoundLe kvraftGF (2 ^ 62) := ⟨hrb⟩
    have hrb64 : receiptBound kvraftGF ≤ 2 ^ 64 := by
      have := hRB.receiptBound_le; omega
    iintro #Hreg Hs
    imod hraft_start (hG := atStartFs lctx G) d hD $$ Hreg Hs with ⟨%ρ, %K, %γp, %hKD, Ho, Hcs, Hss⟩
    imodintro
    iexists fun i => rserver.rsrvPc K (i + 1)
    iexists fun j => if j = 0 then iprop(orchShare (hG := atStartFs lctx G) (ρ := ρ) K γp)
      else iprop(cliShare (hG := atStartFs lctx G) (ρ := ρ) K (j - 1))
    isplitr
    · -- every server's generations
      ipureintro
      intro i m hm
      obtain ⟨hi, rfl⟩ := hraft_dist.crashServers_getElem? d σ i m hm
      rw [← hKD] at hi ⊢
      exact rserver.rsrvPc_crashBoot K i hi
    isplitr
    · -- the orchestrator and the clients
      ipureintro
      intro j m hm
      refine StableBootWpT.of_stableBootWp _ _ _ _ (stableBootWp_of _ _ _ ?_)
      intro Lexts Lheap Lgs Lthr Lcr
      letI hG : HeapGS .hasLC kvraftGF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
      rcases hraft_dist.stableMachines_getElem? d σ j m hm with ⟨rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩
      · simp only [↓reduceIte]
        iintro HP Hgs
        rw [← hKD]
        iapply (wp_orchProg EtcdGrove.hraftnet.wp_Orch K γp) $$ [HP] Hgs
        iapply orchShare_atFs G Lexts Lheap Lgs Lthr Lcr K γp $$ HP
      · dsimp only
        rw [if_neg (by omega), show 1 + c - 1 = c by omega]
        iintro HP Hgs
        rw [← hKD] at hc ⊢
        iapply (wp_clientProg EtcdGrove.hraftnet.wp_Client K c hc hrb64) $$ [HP] Hgs
        iapply cliShare_atFs G Lexts Lheap Lgs Lthr Lcr K c $$ HP
    letI hG0 : HeapGS .hasLC kvraftGF := atStartFs lctx G
    isplitl [Hss]
    · -- every server's first generation
      ihave Hss := range'_one_bigSepL d.servers.length (fun j => srvShare (hG := atStartFs lctx G) K j) $$ Hss
      unfold hraft_dist.crashServers
      iapply (bigSepL_range_map d.servers.length _ _ _ (fun k hk => ?_)) $$ Hss
      have hk' : 1 + k ≤ K.D.ns := by rw [hKD]; show 1 + k ≤ d.servers.length; omega
      iintro Hsh %hfs
      ihave H := rserver.rsrvPc_first K (1 + k) ⟨by omega, by omega⟩ _ hfs (hdir k hk).1 (hdir k hk).2 $$ Hsh
      rw [show 1 + k = k + 1 by omega]
      iexact H
    · -- the stable machines' shares
      unfold hraft_dist.stableMachines
      iapply BigSepL.bigSepL_cons.2
      isplitl [Ho]
      · simp only [↓reduceIte]; iexact Ho
      iapply (bigSepL_range_map d.clients.length _ _ _ (fun k hk => ?_)) $$ Hcs
      show cliShare (hG := atStartFs lctx G) (ρ := ρ) K k ⊢ _
      dsimp only
      rw [if_neg (show k + 1 ≠ 0 by omega), show k + 1 - 1 = k by omega]
  · refine robust_of_netFsBootT (GF := kvraftGF) [] (hraft_dist.crashServers d σ)
      (hraft_dist.stableMachines d σ) g hraftThreadBound hraftStepBound List.nodup_nil (by simp) ?_
    intro G π hrb
    iintro - -
    imodintro
    iexists fun _ L => ownGoState (hG := L.goose_go_stateGS) ∅
    iexists fun _ => (iprop(True) : IProp kvraftGF)
    isplitr
    · ipureintro
      intro i m hm
      obtain ⟨-, rfl⟩ := hraft_dist.crashServers_getElem? d σ i m hm
      exact rserver.rserverBad_crashBoot d hD i
    isplitr
    · ipureintro
      intro j m hm
      refine StableBootWpT.of_stableBootWp _ _ _ _ (stableBootWp_of _ _ _ ?_)
      intro Lexts Lheap Lgs Lthr Lcr
      letI hG : HeapGS .hasLC kvraftGF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
      rcases hraft_dist.stableMachines_getElem? d σ j m hm with ⟨rfl, rfl⟩ | ⟨c, -, rfl, rfl⟩
      · iintro - Hgs
        iapply (wp_orchProg_bad EtcdGrove.hraftnet.wp_WellFormed d hD) $$ Hgs
      · iintro - Hgs
        iapply (wp_clientProg_bad EtcdGrove.hraftnet.wp_WellFormed d hD c) $$ Hgs
    isplitl
    · iapply (BigSepL.bigSepL_intro (P := (iprop(emp) : IProp kvraftGF)) (fun _ _ _ => by
        iintro - - %L %hL - Hgs
        imodintro
        iexact Hgs))
      iempintro
    · iapply (BigSepL.bigSepL_intro (P := (iprop(emp) : IProp kvraftGF)) (fun _ _ _ => BI.true_intro))
      iempintro

#print axioms hraft_robust

/-- **`hraft_robust` at the kit's old deployment** (the statement's file). -/
theorem hraft_robust_kit : hraft_robust_kit.spec := by
  intro _ _ _ _ _ _ σ g hdir
  refine hraft_robust hraft_dist.kitDeployment σ g ?_
  intro i hi
  exact hdir (1 + 5 + i) (by omega) (by simp [hraft_dist.kitDeployment] at hi; omega)

end crash

end github_com.hashicorp.raft.examples.hraftnet
end Perennial
