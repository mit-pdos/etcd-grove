/- Lean-first (no Rocq counterpart).
# `k8s/dist`: the deployment's start (K12 S8, `notes/k8s-dist-k12-scope.md`, "K12 S1: the start design" D5, D6)

`k8s_start`: for a well-formed k8s deployment, from the registry, every address unset and the compactor
registry's authority (`regAuth ∅`, which the boot allocates before it fixes `reg`), every machine's share:
the members' (`memberShareD`, by `clusterStartDC` at `lm := .none`, `cmp := true`, `cret := 0`), the two
orchestrators' (`orchShareK cO`) and the client machines' (`nodeShareK sN cN`).
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreOrchStart
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StartParts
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
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [github_com.mit_pdos.etcd_grove.examples.lib.remote.Assumptions]
variable [github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]
variable [sync.Assumptions]
variable [π : NetProtoGS]

/-- **The k8s deployment's start** (see the file header). -/
theorem k8s_start
    (wp_Do : ∀ [RemoteGS], Do.spec_svc (GF := GF) (hG := hG) (I := Input) (O := SOut))
    (wp_StoreCodec : StoreCodec.spec (GF := GF) (hG := hG))
    (d : Deployment) (Hd : d.WellFormed) (boot : List LogEntry)
    (Hbf : etcd_dist.BootFacts d.cluster boot) (Hrb : receiptBound GF ≤ 2 ^ 48)
    (Htb : threadBound GF ≤ 2 ^ 30 - 1) -- K12b-25: sN needs it, cO/cN the weaker 2^30
    (hV : Nonempty (client.WEnv GF)) :
    ⊢ regCtx (Gg := hG.goose_globalGS) -∗
      ([∗list] a ∈ d.memberAddrs ++ d.storeAddrs ++ d.compAddrs, addrUnset (Gg := hG.goose_globalGS) a) -∗
      k8s.regAuth (GF := GF) (∅ : GMap GoString GName) ={⊤}=∗
      ([∗list] i ↦ _m ∈ d.cluster.members, ∃ c, memberShareD (GF := GF) (G := hG.goose_globalGS) c .none
        d.cluster (distPs d.cluster) (distCtxs d.cluster) boot i) ∗
      ([∗list] j ∈ List.range orchCount, orchShareK cO d (W64 (Int.ofNat j))) ∗
      [∗list] n ∈ List.range d.nodeCount, nodeShareK sN cN d (W64 (Int.ofNat n)) := by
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
  iintro #Hreg Hs HR
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hs, Hca⟩
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hm, Hsa⟩
  -- steps 0-3: the cluster (as `etcd_start`)
  imod (clusterStartDC (G := hG.goose_globalGS) d.cluster Hd.1 boot Hbf (by omega) .none (nomatch ·) true 0
      (v3compactor.bootCfg_off _ _ _ _ hret) (fun h => by rw [hauth] at h; cases h)) $$ Hreg Hm
    with ⟨%c, %Hc, #Hcf, Hetcd, #Hcs, -, Hms⟩
  obtain ⟨hlog, -, hcmp, hcret, -⟩ := Hc
  obtain ⟨hkvs, hch, hrev⟩ := bootSt_facts c.γk hlog (distPs d.cluster) _ hbl
  have hc0 := compacted_boot _ hch hrev
  simp only [hauth]
  isimp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at Hetcd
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
  imod (seed_alloc c.γk γr γh _ hkvs hch ⊤) $$ [Hrh] with ⟨%γcs, %γA, %γB, #Hinv, Haus⟩
  · iframe Hr Hrh Hlb
  imod (svcs_alloc (I := Input) (storeSvcLate (mk γS) γr γh
      (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))).toRSvc ⊤ d.storeAddrs) $$ Hreg Hsa
    with ⟨%ρS, %HbS, #HmS, #HaS⟩
  imod (svcs_alloc (I := Nat) (compSvcG (GF := GF)) ⊤ d.compAddrs) $$ Hreg Hca with ⟨%ρC, %HbC, #HmC, #HaC⟩
  ihave Hct := storeContract_alloc (ρ := ρS) (@wp_Do ρS) wp_StoreCodec (mk γS) (storeCfgK_cfgD _ _ _ _ _ _)
    γr γh γcs γA γB (client.kvClientN .@ "seed") _ hkvs hch hc0 (by omega) d.storeAddrs HbS $$ [Hsh]
  · iframe Hinv Hsh HmS HaS
  imod (cmpShares_alloc c.γk γh γw γc (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))) (by omega) ⊤) $$ [Hw Hcm] with ⟨⟨%γw', #HW⟩, ⟨%γc', #HC⟩⟩
  · rw [← change_countable_eq]
    iframe Hlb Hw Hcm
  imod (eps_claim c.γk (fun _ => iprop(True)) d.eps ∅ hend (fun _ _ => by simp [GMap.lookup_empty])) $$ HR
    with #Heps
  ihave #Hrd := writer_readAu c.γk γw' $$ HW
  -- step 5: distribute
  imodintro
  isplitl [Hms]
  · have hm : ([∗list] i ↦ _m ∈ d.cluster.members, memberShareD (GF := GF) (G := hG.goose_globalGS) c .none
        d.cluster (distPs d.cluster) (distCtxs d.cluster) boot i) ⊢
        [∗list] i ↦ _m ∈ d.cluster.members, ∃ c, memberShareD (GF := GF) (G := hG.goose_globalGS) c .none
          d.cluster (distPs d.cluster) (distCtxs d.cluster) boot i := by
      refine BigSepL.bigSepL_mono ?_
      intro k m _
      iintro H
      iexists c
      iexact H
    iapply hm $$ Hms
  isplitl [Haus Hct]
  · rw [show List.range orchCount = [0, 1] from rfl]
    iapply BigSepL.bigSepL_cons.2
    isplitl [Haus Hct]
    · have h0 : (iprop(∃ Γ, clusterShare Γ d.eps ∗ storeOrchShare Γ d.eps d.storeAddrs) : IProp GF) ⊢
          orchShareK cO d (W64 (Int.ofNat 0)) := by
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
      iexists mk γS, seedQK γcs γA γB γh (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))), pendDE
      isplitr; · ipureintro; exact lintestN_pendDE
      isplitl []
      · have ha : ∀ (S : RSvc GF Input SOut) (l : List GoString),
            ([∗list] a ∈ l, svcAddr (Gg := hG.goose_globalGS) (ρ := ρS) S a) ⊢
              [∗list] a ∈ l, ∃ P Q, addrProto (Gg := hG.goose_globalGS) a P Q := by
          intro S l
          refine BigSepL.bigSepL_mono ?_
          intro k a _
          iintro H
          iunfold svcAddr at H
          iexists _, _
          iexact H
        iapply ha $$ HaS
      iframe Haus Hct
    iapply BigSepL.bigSepL_cons.2
    isplitl []
    · have h1 : (iprop(∃ Γ, clusterShare Γ d.eps ∗ cO d.compAddrs) : IProp GF) ⊢
          orchShareK cO d (W64 (Int.ofNat 1)) := by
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
  · -- the client machines: `sN` and `cN` at every index, from the persistent facts
    have hS : ∀ a, (iprop(membersAt (Gg := hG.goose_globalGS) d.eps c.view ∗
        kvPfxHP c.γk regP γr (fun _ => True) γh (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))) ∗
        monoListLbOwn γh (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))).changes ∗
        □ [∗list] a ∈ d.storeAddrs, svcAddr (Gg := hG.goose_globalGS) (ρ := ρS)
          (storeSvcLate (mk γS) γr γh (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))).toRSvc a) :
          IProp GF) ⊢ sN d.storeW a d.storeAddrs d.eps := by
      intro a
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
      iapply (BigSepL.bigSepL_lookup (Φ := fun _ ad => svcAddr (Gg := hG.goose_globalGS) (ρ := ρS)
        (storeSvcLate (mk γS) γr γh (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))).toRSvc ad) hk)
        $$ Ha
    have hC : ∀ cc, (iprop(membersAt (Gg := hG.goose_globalGS) d.eps c.view ∗
        kvInv (GF := GF) ⟨c.γ, [], W64 0⟩ c.γk ∗ writerShare c.γk γw' ∗ cmpShare c.γk γc' ∗
        (□ [∗list] ep ∈ d.eps, epOf ep c.γk (fun _ => iprop(True))) ∗
        □ [∗list] a ∈ d.compAddrs, svcAddr (Gg := hG.goose_globalGS) (ρ := ρC) (compSvcG (GF := GF)) a) :
          IProp GF) ⊢ cN cc d.compAddrs d.eps := by
      intro cc
      iintro ⟨#Hm, #Hk, #Hw, #Hc, #He, #Ha⟩
      iunfold cN
      imodintro
      iexists π, ρC, c.view, ⟨c.γ, [], W64 0⟩
      simp only [show c.view.kv = c.γk from rfl]
      isplitr; · ipureintro; exact ⟨rfl, hcmp, hcret, hpl, by omega, hlen⟩
      isplitr
      · iintro %ad %had
        iapply (BigSepL.bigSepL_lookup (Φ := fun _ ad => svcAddr (Gg := hG.goose_globalGS) (ρ := ρC)
          (compSvcG (GF := GF)) ad) had) $$ Ha
      isplitr; · iexact Hm
      isplitr; · iexact Hk
      isplitr; · iintro -; iexists γw'; iexact Hw
      isplitr; · iintro -; iexists γc'; iexact Hc
      iintro -; iexact He
    iapply (nodes_dist d hks hkc _ _ hS hC d.nodeCount)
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
      isplitr; · iexact Heps
      iexact HaC

end start

end k8s_dist
end EtcdGrove
end Perennial
