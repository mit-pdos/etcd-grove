/- Lean-first (no Rocq counterpart).
# `k8s/dist`: the start's parts (K12 S8, `notes/k8s-dist-k12-scope.md`, "K12b-24")

Helper lemmas of `k8s_start` (`Start.lean`), each one allocation step of the shared KV's start:

- `pfx3_apart`, `pfx3_alloc`: the three prefixes `regP` (the store's, no discipline), `cwP` (the compactor
  writer's, `okW`) and `cmpP` (the compactors', `okC`), by `kvPfxP_alloc` at the boot state;
- `seed_alloc`: the seed invariant and the two seed puts' AUs (`storeOrchShare`'s), by `seedW_init`,
  `seedInv_alloc`, `seedAU`;
- `shist_alloc`: the store's history `shistOwn` at the boot state, at a fresh name;
- `cmpShares_alloc`: from `cwP`'s and `cmpP`'s, the compactor machines' persistent shares (`writerShare`,
  `cmpShare`), by `winvD_alloc` and `cinvD_alloc`;
- `svcs_alloc`: a service's addresses at the start (a fresh slot map, no call budget, `addr_set_proto` per
  address), once for the store's (`storeSvcLate`) and once for the compactor's (`compSvcG`);
- `eps_claim`: every endpoint's `epOf` from the registry's authority `regAuth ∅` (`epOf_alloc`);
- `node_dist`, `nodes_dist`: the client machines' shares (`nodeShareK`) from the persistent `sN`, `cN` of every index;
- `writer_readAu`: `clusterShare`'s `kvReadAu` (read update, no change) from the writer's share.
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CmpInv
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.InvP
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreOrchStart
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CompactorShares
@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver k8s
open k8s_compactor etcd_dist mvcc linkv
open k8s_etcd3

/-- The start's three prefixes, none a prefix of another. -/
theorem pfx3_apart : ∀ (i j : Nat) (a b : GoString), i ≠ j →
    [regP, cwP, cmpP][i]? = some a → [regP, cwP, cmpP][j]? = some b → ¬ a <+: b := by
  intro i j a b hij ha hb
  match i, j, ha, hb with
  | 0, 0, _, _ => exact absurd rfl hij
  | 1, 1, _, _ => exact absurd rfl hij
  | 2, 2, _, _ => exact absurd rfl hij
  | 0, 1, ha, hb | 0, 2, ha, hb | 1, 0, ha, hb | 1, 2, ha, hb | 2, 0, ha, hb | 2, 1, ha, hb =>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ha hb
    subst ha hb
    simp only [regP, cwP, cmpP, compactRevKey]
    decide
  | i + 3, _, ha, _ => simp at ha
  | _, j + 3, _, hb => simp at hb

/-- The start's disciplines: none at `regP`, `okW` at `cwP`, `okC` at `cmpP`. -/
def pfx3Ok (p : GoString) : mvcc.Change → Prop :=
  if p = cwP then okW else if p = cmpP then okC else fun _ => True

section parts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The three prefixes at the start** (`kvPfxP_alloc` over `[regP, cwP, cmpP]`): the history's name `γh` with a
lower bound of the start's changes, and per prefix its share and the owner's half at `pfxV0`. -/
theorem pfx3_alloc (γk : KVNames) (σ₀ : KVState) (h0 : σ₀.kvs = []) (hc0 : σ₀.changes = [[]]) (E : CoPset) :
    etcdKV (GF := GF) γk σ₀ ={E}=∗ ∃ (γh γr γw γc : GName), monoListLbOwn γh σ₀.changes ∗
      (kvPfxHP γk regP γr (fun _ => True) γh σ₀ ∗ ghostVar γr (1 : Qp).half pfxV0) ∗
      (kvPfxHP γk cwP γw okW γh σ₀ ∗ ghostVar γw (1 : Qp).half pfxV0) ∗
      (kvPfxHP γk cmpP γc okC γh σ₀ ∗ ghostVar γc (1 : Qp).half pfxV0) := by
  iintro Hkv
  imod (kvPfxP_alloc (GF := GF) γk σ₀ h0 (fun cs h => by rw [hc0] at h; simpa using h)
      [regP, cwP, cmpP] pfx3_apart pfx3Ok E) $$ Hkv with ⟨%γh, %γs, %hl, #Hlb, H⟩
  rcases γs with _ | ⟨g1, _ | ⟨g2, _ | ⟨g3, _ | ⟨g4, γs⟩⟩⟩⟩ <;> try (simp at hl; done)
  simp only [List.zip_cons_cons, List.zip_nil_right]
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨H1, G1⟩, H⟩
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨H2, G2⟩, H⟩
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨H3, G3⟩, -⟩
  have e1 : pfx3Ok regP = fun _ => True := by
    unfold pfx3Ok; rw [if_neg (by simp only [regP, cwP]; decide), if_neg (by simp only [regP, cmpP, compactRevKey]; decide)]
  have e2 : pfx3Ok cwP = okW := by unfold pfx3Ok; rw [if_pos rfl]
  have e3 : pfx3Ok cmpP = okC := by
    unfold pfx3Ok; rw [if_neg (by simp only [cwP, cmpP, compactRevKey]; decide), if_pos rfl]
  rw [e1, e2, e3]
  simp only
  rw [← change_countable_eq]
  imodintro
  iexists γh, g1, g2, g3
  iframe Hlb H1 G1 H2 G2 H3 G3

/-- **The compactor machines' shares at the start**: the writer's (`cwP`, by `winvD_alloc`) and the compactors'
(`cmpP`, by `cinvD_alloc`), both persistent. -/
theorem cmpShares_alloc (γk : KVNames) (γh γw γc : GName) (σ₀ : KVState) (hrev : 1 ≤ σ₀.rev) (E : CoPset) :
    monoListLbOwn (GF := GF) γh σ₀.changes ∗
      (kvPfxHP γk cwP γw okW γh σ₀ ∗ ghostVar γw (1 : Qp).half pfxV0) ∗
      (kvPfxHP γk cmpP γc okC γh σ₀ ∗ ghostVar γc (1 : Qp).half pfxV0) ⊢
    |={E}=> (∃ γ, writerShare γk γ) ∗ ∃ γ, cmpShare γk γ := by
  rw [← change_countable_eq]
  iintro ⟨#Hlb, ⟨#Hw, Gw⟩, ⟨#Hc, Gc⟩⟩
  ihave Hw2 := winvD_alloc γw γh σ₀ E $$ Gw
  imod Hw2 with Hwi
  ihave Hc2 := cinvD_alloc γk γc γh σ₀ E $$ Gc
  imod Hc2 with ⟨%seen, #Hci⟩
  imodintro
  isplitl [Hwi]
  · iexists ⟨γw, γh, σ₀⟩
    iunfold writerShare
    iframe Hw Hwi Hlb
  · iexists ⟨seen, γc, γh, σ₀⟩
    iunfold cmpShare
    iframe Hc Hci Hlb
    ipureintro; exact hrev

/-- **The cluster's persistent read update** (`clusterShare`'s `kvReadAu`), from the writer's share: its owner
invariant `winvD` keeps nothing, so a read commits with no change (`kvPfxP_readAuH` at `cwP`). -/
theorem writer_readAu (γk : KVNames) (γ : WNamesD) :
    writerShare (GF := GF) γk γ ⊢ kvReadAu γk (fun _ => iprop(True)) := by
  have hs : cwS ≠ "share" := by decide
  iintro #H
  iunfold writerShare at H
  icases H with ⟨Hp, Hi, Hlb⟩
  iunfold winvD at Hi
  iapply (kvPfxP_readAuH γk cwP γ.γw okW γ.γh γ.σ₀ cwS hs (fun _ => iprop(True)) γ.σ₀.changes
    (fun _ => iprop(True)))
  iframe Hp Hi Hlb
  imodintro
  iintro %σ %_ HA HW
  imodintro
  iframe HA HW
  imodintro
  itrivial

end parts

section seed
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [github_com.mit_pdos.etcd_grove.examples.lib.remote.Assumptions]
variable [github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]

/-- **The seed phase at the start**: from `regP`'s share and its owner's half at `pfxV0`, the seed invariant
(`seedInv_alloc` over `seedW_init`'s flags) and the two seed puts' AUs in `storeOrchShare`'s form, posting
`seedQK` (`seedAU` at `b := true`, `false`). -/
theorem seed_alloc (γk : KVNames) (γr γh : GName) (σ₀ : KVState) (h0 : σ₀.kvs = []) (hc0 : σ₀.changes = [[]])
    (E : CoPset) :
    kvPfxHP (GF := GF) γk regP γr (fun _ => True) γh σ₀ ∗ ghostVar γr (1 : Qp).half pfxV0 ∗
      monoListLbOwn γh σ₀.changes ⊢
    |={E}=> ∃ γc γA γB : GName,
      inv (client.kvClientN .@ "seed")
        (seedInvBody γr γc (seedW γA γB γh (kvOpStep (seedOp kA)) (kvOpStep (seedOp kB)) regP σ₀)) ∗
      [∗list] k ∈ [kA, kB], ⧗ 1 -∗ AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γk (kvOpStep (seedOp k) σ) ∗ ⌜kvRoom σ⌝, COMM seedQK γc γA γB γh σ₀ k σ }> := by
  have hv : pfxVH regP σ₀ = pfxV0 := pfxVH_init h0 (fun cs h => by rw [hc0] at h; simpa using h) regP
  rw [← change_countable_eq]
  iintro ⟨#Hp, Hr, #Hlb⟩
  imod (seedW_init (GF := GF) γh (kvOpStep (seedOp kA)) (kvOpStep (seedOp kB)) regP σ₀) with ⟨%γA, %γB, HW, HA, HB⟩
  rw [hv]
  imod (seedInv_alloc (GF := GF) E (client.kvClientN .@ "seed") γr
      (seedW γA γB γh (kvOpStep (seedOp kA)) (kvOpStep (seedOp kB)) regP σ₀) pfxV0) $$ [Hr HW]
    with ⟨%γc, #Hinv, Hc1, Hc2⟩
  · iframe Hr HW
  have hs : ("seed" : String) ≠ "share" := by decide
  have hAU := fun b => seedAU (GF := GF) b ((⊤ \ ↑srvRaftN) \ ↑kvN) client.kvClientN_mask γk regP γr
    (fun _ => True) γh σ₀ "seed" hs σ₀.changes γc γA γB (kvOpStep (seedOp kA)) (kvOpStep (seedOp kB))
    (seedOp_local_if b) (seedOp_ok_if b) (seedOp_rev_le_if b) (seedOp_changes_prefix kA) (seedOp_changes_prefix kB)
  have hne : (kB = kA) = False := by simp only [eq_iff_iff, iff_false]; decide
  have hA := hAU true
  have hB := hAU false
  simp only [↓reduceIte, Bool.false_eq_true] at hA hB
  imodintro
  iexists γc, γA, γB
  iframe Hinv
  iapply BigSepL.bigSepL_cons.2
  isplitl [Hc1 HA]
  · iintro Hlc
    simp only [seedQK, ↓reduceIte]
    iapply hA
    iframe Hp Hinv Hc1 HA Hlb Hlc
  iapply BigSepL.bigSepL_cons.2
  isplitl [Hc2 HB]
  · iintro Hlc
    simp only [seedQK, hne, if_false]
    iapply hB
    iframe Hp Hinv Hc2 HB Hlb Hlc
  iapply BigSepL.bigSepL_nil.2
  iempintro

/-- **The store's history at the start** (`histAuth_seed`'s, at the boot state): etcd's first revision, with no
change, for the configuration `mk γh` at the fresh name `γh` (`mk`'s other fields chosen before it). -/
theorem shist_alloc (mk : GName → StoreCfg GF DObj) (hmk : ∀ γ, (mk γ).γh = γ) (σ₀ : KVState)
    (h0 : σ₀.kvs = []) (hrev : σ₀.rev = 1) :
    ⊢ |==> ∃ γh, shistOwn (mk γh) σ₀ := by
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := Changes) with ⟨%γh, HA⟩
  imod ghost_map_insert_persist (W64 1) ([] : Changes) rfl $$ HA with ⟨HA, #H1⟩
  imodintro
  iexists γh
  iunfold shistOwn
  rw [hmk]
  isplitl
  · iunfold histAuth
    iexists _
    iframe HA
    isplitr
    · ipureintro
      intro r ch hv
      by_cases e0 : W64 1 = r
      · subst e0; rw [hrev]; decide
      rw [GMap.lookup_insert_ne _ _ e0] at hv
      cases hv
    iunfold kvSeen
    imodintro
    iintro %v %hv
    rw [h0] at hv
    cases hv
  iunfold oneKeyRevs
  imodintro
  iintro %r %hr
  have e : r = 1 := by rw [hrev] at hr; omega
  subst e
  iexists []
  rw [hmk]
  isplit
  · iexact H1
  · ipureintro; simp

end seed

section svc
open github_com.mit_pdos.etcd_grove.examples.lib.remote Net
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [π : NetProtoGS]

/-- Every address of `addrs` serves `S` (`addr_set_proto` per address). -/
theorem svcAddrs_set [ρ : RemoteGS] {I O : Type} [Pos.Countable I] [Pos.Countable O] (S : RSvc GF I O)
    (E : CoPset) : ∀ addrs : List GoString,
    ⊢ regCtx (Gg := hG.goose_globalGS) -∗ ([∗list] a ∈ addrs, addrUnset (Gg := hG.goose_globalGS) a) ={E}=∗
      [∗list] a ∈ addrs, svcAddr (Gg := hG.goose_globalGS) S a
  | [] => by
    iintro - -
    imodintro
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | a :: l => by
    iintro #Hreg Hu
    icases BigSepL.bigSepL_cons.1 $$ Hu with ⟨Ha, Hu⟩
    imod (addr_set_proto (Gg := hG.goose_globalGS) E a (reqP S a) (repP S)) $$ Hreg Ha with #Hp
    imod (svcAddrs_set S E l) $$ Hreg Hu with Hl
    imodintro
    iapply BigSepL.bigSepL_cons.2
    isplitl []
    · iunfold svcAddr; iexact Hp
    · iexact Hl

/-- **A service's addresses at the start**: a fresh slot map (`mapCtx_alloc` at no budgeted address), no
call budget at any address, and every address of `addrs` serving `S`. -/
theorem svcs_alloc {I O : Type} [Pos.Countable I] [Pos.Countable O] (S : RSvc GF I O) (E : CoPset)
    (addrs : List GoString) :
    ⊢ regCtx (Gg := hG.goose_globalGS) -∗ ([∗list] a ∈ addrs, addrUnset (Gg := hG.goose_globalGS) a) ={E}=∗
      ∃ ρ : RemoteGS, ⌜∀ a ∈ addrs, ρ.bud a = none⌝ ∗ mapCtx (Gg := hG.goose_globalGS) (ρ := ρ) (I := I) ∗
        [∗list] a ∈ addrs, svcAddr (Gg := hG.goose_globalGS) (ρ := ρ) S a := by
  iintro #Hreg Hu
  imod (mapCtx_alloc (Gg := hG.goose_globalGS) (I := I) E [] 0 List.nodup_nil) with ⟨%ρ, %hb, #Hm, -⟩
  imod (svcAddrs_set (ρ := ρ) S E addrs) $$ Hreg Hu with Hs
  imodintro
  iexists ρ
  iframe Hm Hs
  ipureintro
  intro a _
  rw [hb a]
  simp

end svc

section dist
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [github_com.mit_pdos.etcd_grove.examples.lib.remote.Assumptions]
variable [github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]
variable [sync.Assumptions]
variable [π : Net.NetProtoGS]

/-- **Every endpoint's claim** for the cluster `γk` (`epOf`, `epOf_alloc` per endpoint), from the registry's
authority at a map holding none of them. -/
theorem eps_claim (γk : KVNames) (recorded : w64 → IProp GF) :
    ∀ (eps : List GoString) (M : GMap GoString GName), eps.Nodup → (∀ ep ∈ eps, M.lookup ep = none) →
    k8s.regAuth (GF := GF) M ⊢ |==> [∗list] ep ∈ eps, epOf ep γk recorded
  | [], _, _, _ => by
    iintro -
    imodintro
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | ep :: l, M, hnd, hM => by
    obtain ⟨hn, hl⟩ := List.nodup_cons.1 hnd
    have hM' : ∀ e ∈ l, ∀ γa, (M.insert ep γa).lookup e = none := by
      intro e he γa
      have hne : ep ≠ e := by rintro rfl; exact hn he
      rw [GMap.lookup_insert_ne _ _ hne]
      exact hM e (List.mem_cons_of_mem _ he)
    iintro HA
    imod (epOf_alloc M ep γk recorded (hM ep List.mem_cons_self)) $$ HA with ⟨%γa, HA, #He⟩
    imod (eps_claim γk recorded l (M.insert ep γa) hl (fun e he => hM' e he γa)) $$ HA with Hl
    imodintro
    iapply BigSepL.bigSepL_cons.2
    iframe He Hl

/-- **A client machine's share** (`nodeShareK` at index `x`): the store's machines' `sN` and the compactor's
machines' `cN`, persistent, from `S` and `C` holding them at every index (`nodeOf` only picks which). -/
theorem node_dist (d : Deployment) (hks : d.storeW.kind = storeKind) (hkc : d.compW.kind = compactorKind)
    (S C : IProp GF) (hS : ∀ a, S ⊢ sN d.storeW a d.storeAddrs d.eps)
    (hC : ∀ c, C ⊢ cN c d.compAddrs d.eps) (x : Nat) :
    □ (S ∗ C) ⊢ nodeShareK sN cN d (W64 (Int.ofNat x)) := by
  have hne : ¬ (compactorKind = storeKind) := by unfold compactorKind storeKind; exact w1_ne_w0
  unfold nodeShareK
  rcases d.nodeOf (W64 (Int.ofNat x)) with _ | ⟨j, c⟩
  · iintro -; itrivial
  · simp only
    by_cases hj : j = W64 0
    · rw [if_pos hj]
      unfold nodeArmK
      rw [if_pos hks]
      iintro #⟨HS, -⟩
      iapply (hS c) $$ HS
    · rw [if_neg hj]
      unfold nodeArmK
      rw [hkc, if_neg hne, if_pos rfl]
      iintro #⟨-, HC⟩
      iapply (hC c) $$ HC

/-- **The client machines' shares** (`nodeShareK`), by `node_dist` at every index. -/
theorem nodes_dist (d : Deployment) (hks : d.storeW.kind = storeKind) (hkc : d.compW.kind = compactorKind)
    (S C : IProp GF) (hS : ∀ a, S ⊢ sN d.storeW a d.storeAddrs d.eps)
    (hC : ∀ c, C ⊢ cN c d.compAddrs d.eps) (k : Nat) :
    □ (S ∗ C) ⊢ [∗list] n ∈ List.range k, nodeShareK sN cN d (W64 (Int.ofNat n)) :=
  BigSepL.bigSepL_intro (fun _ x _ => node_dist d hks hkc S C hS hC x)

/-- The members' client endpoints are a sublist of the members' addresses. -/
theorem eps_sublist (ms : List etcd_dist.Member) :
    (ms.map etcd_dist.Member.client).Sublist (ms.flatMap etcd_dist.Member.addrs) := by
  refine List.Sublist.trans ?_ (etcd_dist.memberAddrs_sublist ms)
  induction ms with
  | nil => simp
  | cons m ms ih => simpa using (ih.cons_cons m.client).cons m.peer

/-- **The start's pure facts of a well-formed deployment** (`sN`'s, `cN`'s, `eps_claim`'s and `clusterStartDC`'s):
plain endpoints, fewer than `2^32` of them, distinct, and no retention. -/
theorem start_pure {d : Deployment} (hd : d.WellFormed) :
    plainEndpoints d.eps ∧ d.eps.length < 2 ^ 32 ∧ d.eps.Nodup ∧ d.cluster.cfg.retention = W64 0 := by
  refine ⟨eps_plain hd, ?_, ?_, ?_⟩
  · obtain ⟨-, -, -, hlen, -⟩ := hd.1.members
    simp only [Deployment.eps, List.length_map]
    unfold etcd_dist.typed.maxMembers at hlen
    omega
  · have h := hd.2.2.2.2.2.2.2.2.2
    have hm : d.memberAddrs.Nodup := (List.nodup_append.1 (List.nodup_append.1 h).1).1
    exact (eps_sublist d.cluster.members).nodup hm
  · have h := hd.2.2.1
    word

/-- The store's configuration `storeCfgK` is the driver's (`CfgD`). -/
theorem storeCfgK_cfgD (kc cl : Loc) (K : K8sEtcd GF) (mt lt : Loc) (γh : GName) :
    CfgD (storeCfgK kc cl K mt lt γh) := ⟨rfl, rfl⟩

/-- A state at revision `1` with one revision of changes is uncompacted. -/
theorem compacted_boot (σ : KVState) (hc : σ.changes = [[]]) (hr : σ.rev = 1) : σ.compacted = 0 := by
  unfold KVState.rev at hr; rw [hc] at hr; simp at hr; exact hr

end dist

end k8s_dist
end EtcdGrove
end Perennial
