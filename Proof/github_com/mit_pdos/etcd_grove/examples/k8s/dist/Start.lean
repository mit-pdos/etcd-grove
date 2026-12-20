/- Lean-first (no Rocq counterpart).
# `k8s/dist`: the deployment's start (K12 S8, `notes/k8s-dist-k12-scope.md`, "K12 S1: the start design" D5, D6)

`k8s_startG`: for a well-formed k8s deployment, from the registry and every address unset, every machine's
share: the members' (`memberShareD`, by `clusterStartDC` at `lm := .none`, `cret := 0`), the two
orchestrators' (`orchShareK cO`, at every compactor registry `reg`) and the client machines' (`nodeShareK sN cN`,
at every `reg`, from that registry's authority `regAuth ∅`).

The compactor registry is per machine (K12b-31, option 1, decided by etcd-grove-03 2026-11-30): Go's
`StartCompactorPerEndpoint` keeps it in a package variable of each process, and an endpoint claim (`epOf`) holds a
saved predicate about the claiming machine's heap, so the claims of a compactor machine are made at its own boot,
from the `regAuth ∅` the boot allocates (`regAuth_alloc`) before it fixes `reg`. Nothing the start allocates
mentions `reg` (the registered store service `storeSvcG (storeUpdLateK …)` and `sN` do not take it).
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreOrchStart
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StartParts
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreKey
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CompactorShares
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.TopLevelDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.ClusterStartD
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.Start
@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode k8s k8s_etcd3 Net
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output)
open go_etcd_io.etcd.server.v3.etcdserver etcd_dist

section start
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors}
variable [lctx : GoLocalContext] [sem : go.Semantics]
-- Only for `Deployment.WellFormed` and `start_pure`, which take a registry without reading it (their sections
-- declare one); the machines' registries are the shares' own `reg` binders.
variable [reg₀ : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [github_com.mit_pdos.etcd_grove.examples.lib.remote.Assumptions]
variable [github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]
variable [sync.Assumptions]
variable [π : NetProtoGS]

/-- **The k8s machines' part of the start** (the orchestrators' and client machines' shares), from the cluster's
client-side facts at the cluster names `c` (what both the no-crash cluster start `clusterStartDC` and the crash one
give): `k8s_startG` without its first step, for the crash theorem's start (`k8s_robust`), where the members' part
comes from the crash cluster start instead. -/
theorem k8s_startS [G : GooseGlobalGS HasLC.hasLC GF] (L₀ : GooseLocalGS GF)
    (wp_Do : ∀ (L : GooseLocalGS GF) [RemoteGS],
      letI : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩; Do.spec_svc (GF := GF) (I := Input) (O := SOut))
    (wp_StoreCodec : ∀ (L : GooseLocalGS GF) (reg : EtcdGrove.k8s.CompactorRegistry),
      letI : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩;
      StoreCodec.spec (GF := GF) (reg := reg))
    (d : Deployment) (Hd : d.WellFormed) (boot : List LogEntry)
    (Hbf : etcd_dist.BootFacts d.cluster boot) (Hrb : receiptBound GF ≤ 2 ^ 48)
    (hV : Nonempty (client.WEnv GF))
    (c : ClusterNames) (hlog : c.γk.log0 = [[], []]) (hcret : c.γk.cret = 0) :
    ⊢ regCtx (Gg := G) -∗
      (letI : HeapGS HasLC.hasLC GF := ⟨G, { L₀ with goose_go_local_context := lctx }⟩;
        iprop(clusterFactsOf (GF := GF) c false ∗ etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))) ∗
        clientSvcFacts (cmsD d.cluster) (c.view false))) -∗
      ([∗list] a ∈ d.storeAddrs ++ d.compAddrs, addrUnset (Gg := G) a) ={⊤}=∗
      ([∗list] j ∈ List.range orchCount, ∀ L : GooseLocalGS GF,
        ⌜@ThreadGS.threadBound GF L.goose_threadGS ≤ 2 ^ 30 - 1⌝ → ∀ reg : EtcdGrove.k8s.CompactorRegistry,
        letI : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩;
        orchShareK (reg := reg) cO d (W64 (Int.ofNat j))) ∗
      [∗list] n ∈ List.range d.nodeCount, ∀ L : GooseLocalGS GF,
        ⌜@ThreadGS.threadBound GF L.goose_threadGS ≤ 2 ^ 30 - 1⌝ → ∀ reg : EtcdGrove.k8s.CompactorRegistry,
        letI : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩;
        iprop(k8s.regAuth (reg := reg) (∅ : GMap GoString GName) ==∗ nodeShareK sN (cN (reg := reg)) d (W64 (Int.ofNat n))) := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, { L₀ with goose_go_local_context := lctx }⟩
  obtain ⟨hpl, hlen, hend, hret⟩ := start_pure Hd
  have hks : d.storeW.kind = storeKind := Hd.2.2.2.2.1.1
  have hkc : d.compW.kind = compactorKind := Hd.2.2.2.2.2.1.1
  have hne : ¬ (compactorKind = storeKind) := by unfold compactorKind storeKind; exact w1_ne_w0
  have hauth : d.cluster.cfg.auth = false := Hd.2.1
  have Hbc : BootCore (distPs d.cluster) (distCtxs d.cluster) boot := Hbf
  have hbl := srvBootLogOk_of_BootLog _ _ _ Hbc.boot
  obtain ⟨V⟩ := hV
  let mk : GName → StoreCfg GF DObj := fun γ => storeCfgK default default (inProcEtcd [] V) default default γ
  iintro #Hreg ⟨#Hcf, Hetcd, #Hcs⟩ Hs
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hsa, Hca⟩
  obtain ⟨hkvs, hch, hrev⟩ := bootSt_facts c.γk hlog (distPs d.cluster) _ hbl
  have hc0 := compacted_boot _ hch hrev
  ihave #Hmem : membersAt (Gg := hG.goose_globalGS) d.eps c.view $$ []
  · rw [show d.eps = d.cluster.members.map etcd_dist.Member.client from rfl]
    iapply github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.membersAt_of_members
    rw [github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.clusterMembersOf_eq]
    iexact Hcs
  ihave #Hkvi := kvInv_of_clusterFacts (G := hG.goose_globalGS) c $$ Hcf
  -- step 4: the shared KV's prefixes, the store's history, the seed, the services, the compactor shares
  imod (pfx3_alloc c.γk _ hkvs hch ⊤) $$ Hetcd with ⟨%γh, %γr, %γw, %γc, #Hlb, ⟨#Hr, Hrh⟩, Hw, Hcm⟩
  ihave Hsh := shist_alloc mk (fun _ => rfl) _ hkvs hrev
  imod Hsh with ⟨%γS, Hsh⟩
  -- the store's key: what every shared store term is written over (K12b-29's R2/R3)
  let kS : k8s.StoreKey DObj := ⟨driverCodec, go!"/registry", go!"/objs", γS⟩
  have hk0 : (mk γS).key = kS := rfl
  imod (seed_alloc c.γk γr γh _ hkvs hch ⊤) $$ [Hrh] with ⟨%γcs, %γA, %γB, #Hinv, Haus⟩
  · iframe Hr Hrh Hlb
  imod (svcs_alloc (I := Input) (storeSvcG (storeUpdLateK kS γr γh
      (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))))) ⊤ d.storeAddrs) $$ Hreg Hsa
    with ⟨%ρS, %HbS, #HmS, #HaS⟩
  imod (svcs_alloc (I := Nat) (compSvcG (GF := GF)) ⊤ d.compAddrs) $$ Hreg Hca with ⟨%ρC, %HbC, #HmC, #HaC⟩
  imod (cmpShares_alloc c.γk γh γw γc (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))) (by omega) ⊤) $$ [Hw Hcm] with ⟨⟨%γw', #HW⟩, ⟨%γc', #HC⟩⟩
  · rw [← change_countable_eq]
    iframe Hlb Hw Hcm
  ihave #Hrd := writer_readAu c.γk γw' $$ HW
  -- the registered store service is each machine's late service, at the machine's own configuration
  have cSvcAt : ∀ (L : GooseLocalGS GF) (a : GoString),
      svcAddr (Gg := G) (ρ := ρS) (storeSvcG (storeUpdLateK (hG := hG) kS γr γh (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))))) a ⊢
      (letI : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩;
       svcAddr (Gg := G) (ρ := ρS)
        (storeSvcLate (storeCfgK default default (inProcEtcd [] V) default default γS) γr γh (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))).toRSvc a) := by
    intro L a
    letI hGL : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩
    have e := svcAddr_storeSvcLate (hG := hGL) (ρ := ρS)
      (storeCfgK default default (inProcEtcd [] V) default default γS) γr γh (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))) a
    have hkL : (storeCfgK (hG := hGL) default default (inProcEtcd [] V) default default γS).key = kS := rfl
    rw [hkL] at e
    exact Eq.subst (motive := fun X => _ ⊢ X) e .rfl
  -- step 5: distribute
  imodintro
  isplitl [Haus Hsh]
  · rw [show List.range orchCount = [0, 1] from rfl]
    iapply BigSepL.bigSepL_cons.2
    isplitl [Haus Hsh]
    · iintro %L %hT %reg'
      letI hGL : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩
      let cL : StoreCfg GF DObj := storeCfgK default default (inProcEtcd [] V) default default γS
      have hkL : cL.key = kS := rfl
      have cSh : shistOwn (hG := hG) (mk γS) (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))) ⊢
          shistOwn cL (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))) := by
        have e0 := shistOwn_key (hG := hG) (mk γS) (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))
        have eL := shistOwn_key cL (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))
        rw [hk0] at e0
        rw [hkL] at eL
        rw [e0, eL]
        exact .rfl
      ihave Hsh := cSh $$ Hsh
      ihave HaSL := (BigSepL.bigSepL_mono (fun _ => cSvcAt L _)) $$ HaS
      ihave Hct := storeContract_alloc (hG := hGL) (reg := reg') (ρ := ρS) (@wp_Do L ρS) (wp_StoreCodec L reg') cL
        (storeCfgK_cfgD _ _ _ _ _ _) γr γh γcs γA γB (client.kvClientN .@ "seed") _ hkvs hch hc0 (by omega)
        d.storeAddrs HbS $$ [Hsh HaSL]
      · iframe Hinv Hsh HmS HaSL
      have h0 : (iprop(∃ Γ, clusterShare Γ d.eps ∗ storeOrchShare Γ d.eps d.storeAddrs) : IProp GF) ⊢
          orchShareK (reg := reg') cO d (W64 (Int.ofNat 0)) := by
        unfold orchShareK wlShareK
        rw [show W64 (Int.ofNat 0) = W64 0 from rfl, if_pos rfl]
        simp only [hks, ↓reduceIte]
        try (iintro H; iexact H)
      iapply h0
      iexists c.view
      isplitl []
      · iunfold clusterShare
        simp only [show c.view.kv = c.γk from rfl]
        isplitr; · ipureintro; rfl
        isplitr; · iexact Hmem
        iexact Hrd
      iunfold storeOrchShare
      simp only [show c.view.kv = c.γk from rfl]
      iexists cL, seedQK γcs γA γB γh (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))), pendDE
      isplitr; · ipureintro; exact lintestN_pendDE
      isplitl []
      · have ha : ∀ (S : RSvc GF Input SOut) (l : List GoString),
            ([∗list] a ∈ l, svcAddr (Gg := G) (ρ := ρS) S a) ⊢
              [∗list] a ∈ l, ∃ P Q, addrProto (Gg := G) a P Q := by
          intro S l
          refine BigSepL.bigSepL_mono ?_
          intro k a _
          iintro H
          iunfold svcAddr at H
          iexists _, _
          iexact H
        iapply ha $$ HaS
      have cAu : ((letI : HeapGS HasLC.hasLC GF := hG
          iprop([∗list] k ∈ [kA, kB], ⧗ 1 -∗ AU <{ ∃∃ (σ : KVState), etcdKV c.γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
            <{ etcdKV c.γk (kvOpStep (seedOp k) σ) ∗ ⌜kvRoom σ⌝, COMM seedQK γcs γA γB γh (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))) k σ }>)) : IProp GF) ⊢ (iprop([∗list] k ∈ [kA, kB], ⧗ 1 -∗ AU <{ ∃∃ (σ : KVState), etcdKV c.γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
            <{ etcdKV c.γk (kvOpStep (seedOp k) σ) ∗ ⌜kvRoom σ⌝, COMM seedQK γcs γA γB γh (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))) k σ }>) : IProp GF) := .rfl
      ihave Haus := cAu $$ Haus
      iframe Haus Hct
    iapply BigSepL.bigSepL_cons.2
    isplitl []
    · iintro %L %hT %reg'
      letI hGL : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩
      have h1 : (iprop(∃ Γ, clusterShare Γ d.eps ∗ cO d.compAddrs) : IProp GF) ⊢
          orchShareK (reg := reg') cO d (W64 (Int.ofNat 1)) := by
        unfold orchShareK wlShareK
        rw [show W64 (Int.ofNat 1) = W64 1 from rfl, if_neg (by decide), if_pos rfl]
        simp only [hkc, hne, ↓reduceIte]
        try (iintro H; iexact H)
      iapply h1
      iexists c.view
      isplitl []
      · iunfold clusterShare
        simp only [show c.view.kv = c.γk from rfl]
        isplitr; · ipureintro; rfl
        isplitr; · iexact Hmem
        iexact Hrd
      iunfold cO
      isplitl
      · imodintro
        iexists π, ρC
        isplitr; · ipureintro; exact HbC
        iframe HmC HaC
      · ipureintro; omega
    · iapply BigSepL.bigSepL_nil.2; iempintro
  · -- the client machines: `sN` and `cN` at every index and every `L`, from the persistent facts
    have hS : ∀ (L : GooseLocalGS GF), @ThreadGS.threadBound GF L.goose_threadGS ≤ 2 ^ 30 - 1 → ∀ a,
        (iprop(membersAt (Gg := G) d.eps c.view ∗
        kvPfxHP c.γk regP γr (fun _ => True) γh (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))) ∗
        monoListLbOwn γh (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))).changes ∗
        □ [∗list] a ∈ d.storeAddrs, svcAddr (Gg := G) (ρ := ρS)
          (storeSvcG (storeUpdLateK (hG := hG) kS γr γh (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))))) a) :
          IProp GF) ⊢ sN (hG := ⟨G, { L with goose_go_local_context := lctx }⟩) d.storeW a d.storeAddrs d.eps := by
      intro L Htb a
      letI hGL : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩
      iintro ⟨#Hm, #Hp, #Hl, #Ha⟩
      iunfold sN
      imodintro
      iexists π, ρS, c.view, default, default, inProcEtcd [] V, default, default, γS, γr, γh,
        kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)),
        (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))).changes
      simp only [show c.view.kv = c.γk from rfl]
      isplitr; · ipureintro; exact ⟨rfl, hpl, Htb, hlen⟩
      isplitr; · iexact Hm
      isplitr; · iexact Hp
      isplitr; · iexact Hl
      iintro %k %ad %hk'
      obtain ⟨-, hk⟩ := hk'
      iapply (cSvcAt L ad)
      iapply (BigSepL.bigSepL_lookup (Φ := fun _ ad => svcAddr (Gg := G) (ρ := ρS)
        (storeSvcG (storeUpdLateK (hG := hG) kS γr γh (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))))
        ad) hk) $$ Ha
    have hC : ∀ (L : GooseLocalGS GF), @ThreadGS.threadBound GF L.goose_threadGS ≤ 2 ^ 30 - 1 →
        ∀ (reg' : EtcdGrove.k8s.CompactorRegistry) cc,
        (iprop((membersAt (Gg := G) d.eps c.view ∗
        kvInv (GF := GF) ⟨c.γ, [], W64 0⟩ c.γk ∗ writerShare c.γk γw' ∗ cmpShare c.γk γc' ∗
        □ [∗list] a ∈ d.compAddrs, svcAddr (Gg := G) (ρ := ρC) (compSvcG (GF := GF)) a) ∗
        (letI : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩;
         letI : EtcdGrove.k8s.CompactorRegistry := reg';
            iprop(□ [∗list] ep ∈ d.eps, epOf ep c.γk (fun _ => iprop(True))))) :
          IProp GF) ⊢ cN (hG := ⟨G, { L with goose_go_local_context := lctx }⟩) (reg := reg') cc d.compAddrs d.eps := by
      intro L Htb reg' cc
      letI hGL : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩
      iintro ⟨⟨#Hm, #Hk, #Hw, #Hc, #Ha⟩, #He⟩
      iunfold cN
      imodintro
      iexists π, ρC, c.view, ⟨c.γ, [], W64 0⟩
      simp only [show c.view.kv = c.γk from rfl]
      isplitr; · ipureintro; exact ⟨rfl, hcret, hpl, by omega, hlen⟩
      isplitr
      · iintro %ad %had
        iapply (BigSepL.bigSepL_lookup (Φ := fun _ ad => svcAddr (Gg := G) (ρ := ρC)
          (compSvcG (GF := GF)) ad) had) $$ Ha
      isplitr; · iexact Hm
      isplitr; · iexact Hk
      have cW : ((letI : HeapGS HasLC.hasLC GF := hG; writerShare c.γk γw') : IProp GF) ⊢
          writerShare c.γk γw' := .rfl
      have cC : ((letI : HeapGS HasLC.hasLC GF := hG; cmpShare c.γk γc') : IProp GF) ⊢
          cmpShare c.γk γc' := .rfl
      isplitr; · iintro -; iexists γw'; iapply cW; iexact Hw
      isplitr; · iintro -; iexists γc'; iapply cC; iexact Hc
      iintro -; iexact He
    have hN : ∀ S C : IProp GF,
        (∀ (L : GooseLocalGS GF), @ThreadGS.threadBound GF L.goose_threadGS ≤ 2 ^ 30 - 1 → ∀ a,
          S ⊢ sN (hG := ⟨G, { L with goose_go_local_context := lctx }⟩) d.storeW a d.storeAddrs d.eps) →
        (∀ (L : GooseLocalGS GF), @ThreadGS.threadBound GF L.goose_threadGS ≤ 2 ^ 30 - 1 →
          ∀ (reg' : EtcdGrove.k8s.CompactorRegistry) cc,
          iprop(C ∗ (letI : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩;
            letI : EtcdGrove.k8s.CompactorRegistry := reg';
            iprop(□ [∗list] ep ∈ d.eps, epOf ep c.γk (fun _ => iprop(True))))) ⊢
          cN (hG := ⟨G, { L with goose_go_local_context := lctx }⟩) (reg := reg') cc d.compAddrs d.eps) →
        □ (S ∗ C) ⊢ [∗list] n ∈ List.range d.nodeCount, ∀ L : GooseLocalGS GF,
          ⌜@ThreadGS.threadBound GF L.goose_threadGS ≤ 2 ^ 30 - 1⌝ → ∀ reg : EtcdGrove.k8s.CompactorRegistry,
          letI : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩;
          iprop(k8s.regAuth (reg := reg) (∅ : GMap GoString GName) ==∗ nodeShareK sN (cN (reg := reg)) d (W64 (Int.ofNat n))) := by
      intro S C hS' hC'
      refine BigSepL.bigSepL_intro (fun _ x _ => ?_)
      iintro #⟨HS, HC⟩ %L %hT %reg' HR
      letI hGL : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩
      imod (eps_claim (hG := hGL) (reg := reg') c.γk (fun _ => iprop(True)) d.eps ∅ hend
        (fun _ _ => by simp [GMap.lookup_empty])) $$ HR with #He
      imodintro
      iapply (node_dist (hG := hGL) (reg := reg') d hks hkc S _ (hS' L hT) (hC' L hT reg') x)
      imodintro
      isplitr; · iexact HS
      isplitr; · iexact HC
      iexact He
    iapply (hN _ _ hS hC)
    imodintro
    isplitl []
    · isplitr; · iexact Hmem
      isplitr; · iexact Hr
      isplitr; · iexact Hlb
      iexact HaS
    · isplitr; · iexact Hmem
      isplitr; · iexact Hkvi
      isplitr; · iexact HW
      isplitr; · iexact HC
      iexact HaC

/-- **The k8s deployment's start** (see the file header), under the global ghost state `G` only (K12b-27's
finding, option A): the start's updates are global; each orchestrator's and client machine's share is
given for every local ghost state `L` of the machine's boot (with its thread bound), at `⟨G, { L with goose_go_local_context := lctx }⟩`. `L₀` is
any local ghost state, at which the start's lemmas (stated under `HeapGS`, using only its global part) are
instantiated; nothing is owned at it. Each local ghost state is taken at the start's Go local context `lctx`
(the boots' `L.goose_go_local_context = lctx`, `DistBootWpSLT`), so that `sem` applies at it. The orchestrators'
and client machines' shares are given at every compactor registry `reg` of the machine's boot (the file header);
a client machine's takes its registry's `regAuth ∅`, from which a compactor machine claims every endpoint
(`eps_claim`, its `cN`'s `epOf`). -/
theorem k8s_startG [G : GooseGlobalGS HasLC.hasLC GF] (L₀ : GooseLocalGS GF)
    (wp_Do : ∀ (L : GooseLocalGS GF) [RemoteGS],
      letI : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩; Do.spec_svc (GF := GF) (I := Input) (O := SOut))
    (wp_StoreCodec : ∀ (L : GooseLocalGS GF) (reg : EtcdGrove.k8s.CompactorRegistry),
      letI : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩;
      StoreCodec.spec (GF := GF) (reg := reg))
    (d : Deployment) (Hd : d.WellFormed) (boot : List LogEntry)
    (Hbf : etcd_dist.BootFacts d.cluster boot) (Hrb : receiptBound GF ≤ 2 ^ 48)
    (hV : Nonempty (client.WEnv GF)) :
    ⊢ regCtx (Gg := G) -∗
      ([∗list] a ∈ d.memberAddrs ++ d.storeAddrs ++ d.compAddrs, addrUnset (Gg := G) a) ={⊤}=∗
      ([∗list] i ↦ _m ∈ d.cluster.members, ∃ c, memberShareD (GF := GF) (G := G) c .none
        d.cluster (distPs d.cluster) (distCtxs d.cluster) boot i) ∗
      ([∗list] j ∈ List.range orchCount, ∀ L : GooseLocalGS GF,
        ⌜@ThreadGS.threadBound GF L.goose_threadGS ≤ 2 ^ 30 - 1⌝ → ∀ reg : EtcdGrove.k8s.CompactorRegistry,
        letI : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩;
        orchShareK (reg := reg) cO d (W64 (Int.ofNat j))) ∗
      [∗list] n ∈ List.range d.nodeCount, ∀ L : GooseLocalGS GF,
        ⌜@ThreadGS.threadBound GF L.goose_threadGS ≤ 2 ^ 30 - 1⌝ → ∀ reg : EtcdGrove.k8s.CompactorRegistry,
        letI : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩;
        iprop(k8s.regAuth (reg := reg) (∅ : GMap GoString GName) ==∗ nodeShareK sN (cN (reg := reg)) d (W64 (Int.ofNat n))) := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, { L₀ with goose_go_local_context := lctx }⟩
  obtain ⟨hpl, hlen, hend, hret⟩ := start_pure Hd
  have hks : d.storeW.kind = storeKind := Hd.2.2.2.2.1.1
  have hkc : d.compW.kind = compactorKind := Hd.2.2.2.2.2.1.1
  have hne : ¬ (compactorKind = storeKind) := by unfold compactorKind storeKind; exact w1_ne_w0
  have hauth : d.cluster.cfg.auth = false := Hd.2.1
  have Hbc : BootCore (distPs d.cluster) (distCtxs d.cluster) boot := Hbf
  have hbl := srvBootLogOk_of_BootLog _ _ _ Hbc.boot
  obtain ⟨V⟩ := hV
  let mk : GName → StoreCfg GF DObj := fun γ => storeCfgK default default (inProcEtcd [] V) default default γ
  unfold Deployment.memberAddrs
  iintro #Hreg Hs
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hs, Hca⟩
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hm, Hsa⟩
  -- steps 0-3: the cluster (as `etcd_start`)
  imod (clusterStartDC (G := hG.goose_globalGS) d.cluster Hd.1 boot Hbf (by omega) .none (nomatch ·) 0
      (v3compactor.bootCfg_off _ _ _ hret) (fun h => by simp [hauth] at h)) $$ Hreg Hm
    with ⟨%c, %Hc, #Hcf, Hetcd, #Hcs, -, Hms⟩
  obtain ⟨hlog, -, hcret, -⟩ := Hc
  simp only [hauth]
  try isimp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at Hetcd
  ihave Hsc : iprop([∗list] a ∈ d.storeAddrs ++ d.compAddrs, addrUnset (Gg := G) a) $$ [Hsa Hca]
  · iapply BigSepL.bigSepL_append.2
    iframe Hsa Hca
  imod (k8s_startS (G := G) L₀ wp_Do wp_StoreCodec d Hd boot Hbf Hrb ⟨V⟩ c hlog hcret) $$ Hreg [Hetcd] Hsc
    with ⟨HO, HN⟩
  · iframe Hcf Hetcd Hcs
  imodintro
  isplitl [Hms]
  · have hm : ([∗list] i ↦ _m ∈ d.cluster.members, memberShareD (GF := GF) (G := G) c .none
        d.cluster (distPs d.cluster) (distCtxs d.cluster) boot i) ⊢
        [∗list] i ↦ _m ∈ d.cluster.members, ∃ c, memberShareD (GF := GF) (G := G) c .none
          d.cluster (distPs d.cluster) (distCtxs d.cluster) boot i := by
      refine BigSepL.bigSepL_mono ?_
      intro k m _
      iintro H
      iexists c
      iexact H
    simp only [hauth] at hm
    iapply hm $$ Hms
  iframe HO HN

end start

end k8s_dist
end EtcdGrove
end Perennial
