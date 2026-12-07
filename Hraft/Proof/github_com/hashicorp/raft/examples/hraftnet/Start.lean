/-
The hraft kit's deployment start (notes/dsv-hraft.md, S5g, "The deployment"; vr's `vsrnet/Start.lean`):
for any well-formed deployment `D` (`hraft_dist.Deployment.WF`), from the protocol library's registry
and the deployment's addresses unset, the kit's ghost state and every machine's share:

* remote's slot map with the client addresses' call budgets `orchBud` (`mapCtx_alloc`, over
  `D.clients`), the clients' ghost state (`cluster_start` for `D.nc` clients: the model's halves, the
  escrow's map, the counters at 1, `seqs0`, the ids' invariant), remote's pending library over the
  model's half (`pend_alloc`);
* the protocols of sizes `1..D.ns` before their receipts (`alloc_family`: `gprot.alloc_names` per
  size, over the deployment's servers, the first configuration `bootSrvs n`), the draw's map `γc`,
  the frontier's list `fr` (empty), the share tokens `sh` (keys `0..D.ns`: 0 the orchestrator's
  `drawTok`, `j` server `j`'s), the draw's invariant (undrawn);
* the rpc world `W` (raw net/rpc; the services `clusterSSOf`: the drawn protocol's `RaftRPC` and `API` at
  each server address `D.srvA`), its registry's invariant, a listener at each server address
  (`rpcLisP_set`, from the address unset: `addrUnset_lisUnset`), the configuration addresses'
  (`D.cfgA`) `confProto`, the client addresses' remote protocols of `regR K.g.st`;
* the shares: the orchestrator's `orchShare K γp`, client `c`'s `cliShare K c` (`Client.spec`'s
  precondition but its packages' facts, the codec and the deployment's value), server `j`'s
  `srvShare K j`.
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.OrchDefs
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.Machines

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.hraftnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.hashicorp.raft github_com.hashicorp.raft.gprot github_com.hashicorp.raft.proto

attribute [local instance] GooseGlobalGS.gooseInvGS

/-! ## Maps with given keys -/

/-- The map of every key of `l` to `v`. -/
def keysMap {V : Type _} (l : List Nat) (v : V) : GMap Nat V := l.foldr (fun k m => m.insert k v) ∅

theorem keysMap_cons {V : Type _} (a : Nat) (l : List Nat) (v : V) :
    keysMap (a :: l) v = (keysMap l v).insert a v := rfl

theorem keysMap_lookup {V : Type _} (v : V) :
    ∀ (l : List Nat) (k : Nat), (keysMap l v).lookup k = if k ∈ l then some v else none
  | [], k => by simp [keysMap]
  | a :: l, k => by
    rw [keysMap_cons, GMap.lookup_insert_eq_iff, keysMap_lookup v l k]
    by_cases h : a = k
    · subst h; simp
    · have h' : k ≠ a := Ne.symm h
      simp [h, h']

/-- The clients' counters at the start: client `c < nc` at 1. -/
def seqs0 (nc : Nat) : GMap Nat Nat := keysMap (List.range nc) 1

theorem seqBound_seqs0 (nc : Nat) : SeqBound nc (seqs0 nc) := by
  intro c m h
  unfold seqs0 at h
  rw [keysMap_lookup] at h
  split at h
  · rename_i hc; exact List.mem_range.1 hc
  · cases h

/-- `List.idxOf` of a list without duplicates finds an element at its index. -/
theorem idxOf_getElem_nodup {α : Type _} [BEq α] [LawfulBEq α] :
    ∀ (l : List α) (i : Nat) (h : i < l.length), l.Nodup → l.idxOf l[i] = i
  | [], _, h, _ => absurd h (by simp)
  | a :: l, 0, _, _ => by simp
  | a :: l, i + 1, h, hnd => by
    have hn := List.nodup_cons.1 hnd
    have hi : i < l.length := by simpa using h
    have hne : a ≠ l[i] := fun e => hn.1 (e ▸ List.getElem_mem hi)
    rw [List.getElem_cons_succ, List.idxOf_cons, ite_eq_right (by simpa using hne),
      idxOf_getElem_nodup l i hi hn.2]

section lis
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- At a valid address, the address unset is the listener at it unset (an exact listener; rpcdriver's,
for any `GF`). -/
theorem addrUnset_lisUnset' (a : GoString) (h : addrOk a = true) :
    addrUnset (Gg := G) a ⊢ lisUnset (Gg := G) a := by
  have hl : PartialMap.get? (addrSpace ()) a = some () := by
    rw [gmap_get?_eq]; exact addrSpace_lookup_ok () h
  unfold addrUnset lisUnset
  have key : ∀ {k : GoString} {v : Unit}, PartialMap.get? (Std.delete (addrSpace ()) a) k = some v →
      (iprop(□ True) : IProp GF) ⊢
        iprop(⌜lisAccepts a k⌝ → netPend (NG (Gg := G)) k ∅ ∗ netLisTok (NG (Gg := G)) k) := by
    intro k v hk
    iintro - %hacc
    have hk' : a = k := (lisAccepts_addrOk h).mp hacc
    subst hk'
    rw [gmap_get?_eq] at hk
    have : (GMap.delete a (addrSpace ())) !! a = none := GMap.lookup_delete _ _
    rw [show Std.delete (addrSpace ()) a = GMap.delete a (addrSpace ()) from rfl, this] at hk
    cases hk
  refine Entails.trans ?_ (BigSepM.bigSepM_delete hl).2
  iintro ⟨Hp, -, Ht⟩
  isplitl [Hp Ht]
  · iintro %_; iframe Hp Ht
  · iapply (BigSepM.bigSepM_intro key)
    imodintro; itrivial

/-- Raw net/rpc listeners at the addresses `l`, from their addresses unset. -/
theorem rpcLis_set_all [NetProtoGS] (W : net.rpc.RpcWorld GF) (hW : ∀ a, W.hs a = [] ∧ W.hsAns a = []) :
    ∀ l : List GoString, (∀ a ∈ l, addrOk a = true ∧ listenOk a = true) →
    ⊢ regCtx (Gg := G) -∗ inv net.rpc.regN' (net.rpc.regInv (Gg := G) W) -∗
      ([∗list] a ∈ l, addrUnset (Gg := G) a) ={⊤}=∗ [∗list] a ∈ l, net.rpc.rpcLisP (Gg := G) W a [] []
  | [], _ => by
    iintro - - -
    imodintro
    iapply BigSepL.bigSepL_nil.2; iempintro
  | a :: l, hl => by
    iintro #Hreg #Hrw Hs
    icases BigSepL.bigSepL_cons.1 $$ Hs with ⟨Ha, Hs⟩
    have ha := hl a List.mem_cons_self
    ihave Hla := addrUnset_lisUnset' a ha.1 $$ Ha
    imod net.rpc.rpcLisP_set ⊤ W a [] [] ha.2 (fun b _ => hW b) $$ Hreg Hrw Hla with #Hp
    imod rpcLis_set_all W hW l (fun b hb => hl b (List.mem_cons_of_mem _ hb)) $$ Hreg Hrw Hs with Hps
    imodintro
    iapply BigSepL.bigSepL_cons.2
    iframe Hp Hps

end lis

section start
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]


/-- **The world's services** at the server addresses, of the deployment's ghost names `K`: server
`j`'s address (`K.D.srvA[j-1]`) offers the drawn protocol's `RaftRPC` of `j` and the `API`. -/
def clusterSSOf (K : HCluster GF) (a svc : GoString) : Option (net.rpc.MethodSpec GF) :=
  if a ∈ K.D.srvA then
    (if svc = rpctransport.svcName then some (raftSvcK K (K.D.srvA.idxOf a + 1))
     else if svc = go!"API" then some (apiSvcK K) else none)
  else none

theorem srvA_getD (D : hraft_dist.Deployment) (j : Nat) (hj : 1 ≤ j ∧ j ≤ D.ns) :
    D.srvA[j - 1]? = some (D.srvA.getD (j - 1) go!"") := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
    rw [hraft_dist.Deployment.srvA_length]; omega)]
  rfl

theorem srvA_idx (D : hraft_dist.Deployment) (hnd : D.srvA.Nodup) (j : Nat) (hj : 1 ≤ j ∧ j ≤ D.ns) :
    D.srvA.getD (j - 1) go!"" ∈ D.srvA ∧ D.srvA.idxOf (D.srvA.getD (j - 1) go!"") + 1 = j := by
  have hl : j - 1 < D.srvA.length := by rw [hraft_dist.Deployment.srvA_length]; omega
  have he : D.srvA.getD (j - 1) go!"" = D.srvA[j - 1] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; rfl
  rw [he]
  exact ⟨List.getElem_mem _, by rw [idxOf_getElem_nodup _ _ hl hnd]; omega⟩

theorem clusterSS_of (K : HCluster GF) (h : ∀ a svc, K.W.SS a svc = clusterSSOf K a svc) : clusterSS K := by
  intro j svc hj1 hj6
  rw [h]
  unfold clusterSSOf
  obtain ⟨hm, hi⟩ := srvA_idx K.D K.hD.srvA_nodup j ⟨hj1, hj6⟩
  rw [if_pos hm, hi]

/-- Client machine `c`'s share of the start: `Client.spec`'s precondition but its packages' facts,
net/rpc's codec and the deployment's value. -/
def cliShare [ρ : RemoteGS] (K : HCluster GF) (c : Nat) : IProp GF :=
  iprop(⌜clusterSS K⌝ ∗ drawInv K ∗ idInv K.g ∗ seqOwn K.g c 1 ∗
    ([∗list] a ∈ K.D.srvA, net.rpc.rpcAddr (Gg := hG.goose_globalGS) K.W a) ∗
    remoteAddr (Gg := hG.goose_globalGS) (regR K.g.st) (K.D.clients.getD c go!"") ∗
    ⌜ρ.bud (K.D.clients.getD c go!"") = some orchBud⌝)

/-- A map of keys without duplicates, as a list. -/
theorem bigSepM_keysMap {V : Type _} (P : Nat → V → IProp GF) (v : V) :
    ∀ l : List Nat, l.Nodup → ([∗map] k ↦ x ∈ keysMap l v, P k x) ⊢ [∗list] k ∈ l, P k v
  | [], _ => by
    iintro -
    iapply BigSepL.bigSepL_nil.2; iempintro
  | a :: l, hl => by
    have hn := List.nodup_cons.1 hl
    have hnone : PartialMap.get? (keysMap l v) a = none := by
      show (keysMap l v).lookup a = none
      rw [keysMap_lookup, ite_eq_right hn.1]
    rw [keysMap_cons]
    iintro H
    icases (BigSepM.bigSepM_insert hnone).1 $$ H with ⟨Ha, H⟩
    iapply BigSepL.bigSepL_cons.2
    iframe Ha
    iapply bigSepM_keysMap P v l hn.2 $$ H

theorem seqs0_split (g : KG) (nc : Nat) :
    ([∗map] c ↦ m ∈ seqs0 nc, seqOwn (GF := GF) g c m) ⊢ [∗list] c ∈ List.range nc, seqOwn g c 1 :=
  bigSepM_keysMap (seqOwn g) 1 (List.range nc) List.nodup_range

/-- A family of protocols updated at `k`. -/
def updFam (γs : Nat → GNames) (k : Nat) (γ : GNames) : Nat → GNames :=
  fun n => if n = k then γ else γs n

theorem updFam_eq (γs : Nat → GNames) (k : Nat) (γ : GNames) : updFam γs k γ k = γ := by
  simp [updFam]

theorem updFam_ne (γs : Nat → GNames) (k : Nat) (γ : GNames) (n : Nat) (h : n ≠ k) :
    updFam γs k γ n = γs n := by
  simp [updFam, h]

/-- The protocols of sizes `1..k + 1` (over `ns` servers) before their receipts. -/
theorem alloc_family_succ (ns : Nat) (hns : ns < 2 ^ 63) : ∀ k : Nat,
    ⊢ |={⊤}=> ∃ γs : Nat → GNames,
      ⌜(∀ n, 1 ≤ n ∧ n ≤ k + 1 → (γs n).srvs = sidsUpTo ns ∧ (γs n).g = genesisOf (bootSrvs n) ∧
        (γs n).cv = cfgDec (sidsUpTo ns) ∧ (γs n).cfgFixed = false) ∧ ∀ n, (γs n).cp = fun _ => True⌝ ∗
      [∗list] m ∈ List.range' 1 (k + 1), (opsAuth (GF := GF) (γs m) ∅ ∗ allocPre (γs m))
  | 0 => by
    imod alloc_names (GF := GF) ⊤ (sidsUpTo ns) (genesisOf (bootSrvs 1)) (cfgDec (sidsUpTo ns))
      (sidsUpTo_nodup ns hns) rfl with ⟨%γ, %h, Hops, Hpre⟩
    imodintro
    iexists fun _ => γ
    isplitr
    · ipureintro
      refine ⟨fun n hn => ?_, fun _ => h.2.2.2.2⟩
      have : n = 1 := by omega
      subst this; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    rw [show List.range' 1 (0 + 1) = [1] from rfl]
    iapply BigSepL.bigSepL_cons.2
    iframe Hops Hpre
    iapply BigSepL.bigSepL_nil.2; iempintro
  | k + 1 => by
    imod alloc_family_succ ns hns k with ⟨%γs, %hγs, Hl⟩
    imod alloc_names (GF := GF) ⊤ (sidsUpTo ns) (genesisOf (bootSrvs (k + 2))) (cfgDec (sidsUpTo ns))
      (sidsUpTo_nodup ns hns) rfl with ⟨%γ, %h, Hops, Hpre⟩
    imodintro
    iexists updFam γs (k + 2) γ
    isplitr
    · ipureintro
      refine ⟨fun n hn => ?_, fun n => ?_⟩
      · by_cases he : n = k + 2
        · subst he; rw [updFam_eq]; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
        · rw [updFam_ne _ _ _ _ he]; exact hγs.1 n ⟨hn.1, by omega⟩
      · by_cases he : n = k + 2
        · subst he; rw [updFam_eq]; exact h.2.2.2.2
        · rw [updFam_ne _ _ _ _ he]; exact hγs.2 n
    have hr : List.range' 1 (k + 1 + 1) = List.range' 1 (k + 1) ++ [k + 2] := by
      rw [List.range'_concat (s := 1) (n := k + 1), show 1 + 1 * (k + 1) = k + 2 by omega]
    rw [hr]
    iapply BigSepL.bigSepL_append.2
    isplitl [Hl]
    · iapply (BigSepL.bigSepL_impl (Φ := fun _ m => iprop(opsAuth (GF := GF) (γs m) ∅ ∗ allocPre (γs m))))
        $$ Hl
      imodintro
      iintro %i %m %hm Hm
      have hmk : m ≠ k + 2 := by
        have := List.mem_of_getElem? hm
        simp only [List.mem_range'_1] at this
        omega
      rw [updFam_ne _ _ _ _ hmk]
      iexact Hm
    · iapply BigSepL.bigSepL_cons.2
      rw [updFam_eq]
      iframe Hops Hpre
      iapply BigSepL.bigSepL_nil.2; iempintro

/-- **The protocols of sizes `1..k`** (over `ns` servers, size `n`'s first configuration `bootSrvs n`)
before their receipts. -/
theorem alloc_family (ns : Nat) (hns : ns < 2 ^ 63) (k : Nat) (hk : 1 ≤ k) :
    ⊢ |={⊤}=> ∃ γs : Nat → GNames,
      ⌜(∀ n, 1 ≤ n ∧ n ≤ k → (γs n).srvs = sidsUpTo ns ∧ (γs n).g = genesisOf (bootSrvs n) ∧
        (γs n).cv = cfgDec (sidsUpTo ns) ∧ (γs n).cfgFixed = false) ∧ ∀ n, (γs n).cp = fun _ => True⌝ ∗
      [∗list] m ∈ List.range' 1 k, (opsAuth (GF := GF) (γs m) ∅ ∗ allocPre (γs m)) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact alloc_family_succ ns hns k'

theorem drawInv_alloc (K : HCluster GF) :
    ghostMapAuth (GF := GF) (K := Nat) (V := Nat) K.γc 1 ∅ ⊢ |={⊤}=> drawInv K := by
  iintro H
  unfold drawInv
  imod inv_alloc drawN ⊤ iprop(∃ m : GMap Nat Nat, ghostMapAuth K.γc 1 m ∗
    (⌜m = ∅⌝ ∨ ∃ n : Nat, ⌜m = (∅ : GMap Nat Nat).insert 0 n⌝ ∗ drawTok K ∗
      service.frInv (K.γs n) (K.fcs n) ∗ [∗list] j ∈ List.range' 1 K.D.ns, (srvPkg K n j ∨ shareTok K j)))
    $$ [H] with #Hi
  · inext
    iexists ∅
    iframe H
    ileft; ipureintro; rfl
  imodintro
  iexact Hi

/-- What every server's share holds but its token. -/
def srvPers (K : HCluster GF) : IProp GF :=
  iprop(confProtos K.γc K.D ∗ ([∗list] a ∈ K.D.srvA, net.rpc.rpcAddr (Gg := hG.goose_globalGS) K.W a) ∗
    ([∗list] a ∈ K.D.srvA, net.rpc.rpcLisP (Gg := hG.goose_globalGS) K.W a [] []) ∗
    ⌜clusterSS K ∧ γsOk K⌝ ∗ drawInv K)

instance srvPers_persistent (K : HCluster GF) : Persistent (srvPers K) := by
  unfold srvPers; infer_instance

theorem srvShare_of (K : HCluster GF) (j : Nat) (hj : 1 ≤ j ∧ j ≤ K.D.ns) :
    □ srvPers K ∗ shareTok K j ⊢ srvShare K j := by
  iintro ⟨#Hp, Ht⟩
  unfold srvPers
  icases Hp with ⟨#Hcp, #Hra, #Hl, %Hss, #Hdi⟩
  unfold srvShare
  iframe Hcp Hra Hdi Ht
  isplitr
  · iapply (BigSepL.bigSepL_lookup (Φ := fun _ a => net.rpc.rpcLisP (Gg := hG.goose_globalGS) K.W a [] [])
      (srvA_getD K.D j hj)) $$ Hl
  ipureintro; exact Hss

theorem clients_getD (D : hraft_dist.Deployment) (c : Nat) (hc : c < D.nc) :
    D.clients[c]? = some (D.clients.getD c go!"") := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
  rfl

/-- **The start**, for any well-formed deployment `D`: the kit's ghost state, the addresses'
protocols, remote's slot map and pending library, and every machine's share. -/
theorem hraft_start (D : hraft_dist.Deployment) (hD : D.WF) :
    ⊢ regCtx (Gg := hG.goose_globalGS) -∗
      ([∗list] a ∈ D.addrs, addrUnset (Gg := hG.goose_globalGS) a) ={⊤}=∗
      ∃ (ρ : RemoteGS) (K : HCluster GF) (γp : PendNames), ⌜K.D = D⌝ ∗ orchShare (ρ := ρ) K γp ∗
        ([∗list] c ∈ List.range D.nc, cliShare (ρ := ρ) K c) ∗
        ([∗list] j ∈ List.range' 1 D.ns, srvShare K j) := by
  iintro #Hreg Hs
  unfold hraft_dist.Deployment.addrs
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hs, Hsc⟩
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hsv, Hscf⟩
  imod mapCtx_alloc (Gg := hG.goose_globalGS) (I := HIn) ⊤ D.clients orchBud hD.clients_nodup
    with ⟨%ρ, %Hρ, #Hmap, Hunits⟩
  imod cluster_start (GF := GF) D.nc (seqs0 D.nc) hD.nc_le (seqBound_seqs0 D.nc)
    with ⟨%g, -, Hkp, Hst, #Hid, Hseqs⟩
  have hv : ghostVar (GF := GF) (A := service.Reg) g.st (1 : Qp).half [] ⊢
      (regR (GF := GF) (Gg := hG.goose_globalGS) g.st).sysState
        (regR (GF := GF) (Gg := hG.goose_globalGS) g.st).B.init := .rfl
  ihave Hst := hv $$ Hst
  haveI : ∀ st, Timeless ((regR (GF := GF) (Gg := hG.goose_globalGS) g.st).sysState st) :=
    fun st => by unfold regR regR.vals; infer_instance
  imod pend_alloc (Gg := hG.goose_globalGS) (regR g.st) ⊤ (regS (GF := GF)) rfl $$ Hst
    with ⟨%γp, #Hpend, Hlib⟩
  have hns63 : D.ns < 2 ^ 63 := by have : D.ns ≤ 255 := hD.ns_le; omega
  imod alloc_family (GF := GF) D.ns hns63 D.ns hD.ns_pos with ⟨%γs, %hγs, Hds⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Nat) with ⟨%γc, Hc⟩
  imod mono_list_own_alloc (GF := GF) (A := proto.Entry) [] with ⟨%fr, Hfr, -⟩
  have hnd : (0 :: List.range' 1 D.ns).Nodup :=
    List.nodup_cons.2 ⟨by simp [List.mem_range'_1], List.nodup_range'⟩
  imod ghost_map_alloc (GF := GF) (keysMap (0 :: List.range' 1 D.ns) ()) with ⟨%sh, -, Htoks⟩
  ihave Htoks := bigSepM_keysMap (fun k x => ghostMapElem (GF := GF) (K := Nat) (V := Unit) sh k
    (DFrac.own 1) x) () _ hnd $$ Htoks
  icases BigSepL.bigSepL_cons.1 $$ Htoks with ⟨Ht0, Htoks⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := net.rpc.RpcConnNames) with ⟨%γw, Hw⟩
  have hcp : ∀ n (d : List w8), d.length ≤ 1000 → (γs n).cp d := fun n _ _ => by rw [hγs.2 n]; trivial
  let K0 : HCluster GF := ⟨D, hD, γc, γs, g, fr, ⟨fun _ _ => none, γw, fun _ => [], fun _ => []⟩, sh, hcp⟩
  let K : HCluster GF := ⟨D, hD, γc, γs, g, fr, ⟨clusterSSOf K0, γw, fun _ => [], fun _ => []⟩, sh, hcp⟩
  have hss : clusterSS K := clusterSS_of K (fun _ _ => rfl)
  have hγ : γsOk K := fun n hn => hγs.1 n hn
  imod inv_alloc net.rpc.regN' ⊤ (net.rpc.regInv (Gg := hG.goose_globalGS) K.W) $$ [Hw] with #HregW
  · inext
    unfold net.rpc.regInv
    iexists ∅
    isplitl [Hw]
    · iexact Hw
    iapply BigSepM.bigSepM_empty.2; iempintro
  have hsok : ∀ a ∈ D.srvA, addrOk a = true ∧ listenOk a = true := fun a ha =>
    ⟨hD.srvA_ok a ha, by simp [listenOk, hD.srvA_ok a ha]⟩
  imod rpcLis_set_all (G := hG.goose_globalGS) K.W (fun _ => ⟨rfl, rfl⟩) D.srvA hsok
    $$ Hreg HregW Hsv with #Hlis
  ihave #Hra : [∗list] a ∈ D.srvA, net.rpc.rpcAddr (Gg := hG.goose_globalGS) K.W a $$ []
  · iapply (BigSepL.bigSepL_mono (Φ := fun _ a => net.rpc.rpcLisP (Gg := hG.goose_globalGS) K.W a [] [])
      (Ψ := fun _ a => net.rpc.rpcAddr (Gg := hG.goose_globalGS) K.W a)
      (fun {k a} hk => net.rpc.rpcLisP_addrOk K.W a [] []
        (hsok a (List.mem_of_getElem? hk)).1)) $$ Hlis
  imod addrs_set_proto (Gg := hG.goose_globalGS) ⊤ (fun _ => confProto γc D.ns) (fun _ => ackProto) D.cfgA
    $$ Hreg Hscf with #Hpcf
  imod addrs_set_proto (Gg := hG.goose_globalGS) ⊤
    (fun a => reqP (Gg := hG.goose_globalGS) (RBase.svc (regR (Gg := hG.goose_globalGS) g.st)) a)
    (fun _ => repP (Gg := hG.goose_globalGS) (RBase.svc (regR (Gg := hG.goose_globalGS) g.st))) D.clients
    $$ Hreg Hsc with #Hpc
  ihave #Hrem : [∗list] a ∈ D.clients, remoteAddr (Gg := hG.goose_globalGS) (regR K.g.st) a $$ [Hpc]
  · unfold remoteAddr svcAddr; iexact Hpc
  ihave #Hcp : confProtos (G := hG.goose_globalGS) K.γc K.D $$ [Hpcf]
  · unfold confProtos; iexact Hpcf
  imod drawInv_alloc K $$ [Hc] with #Hdi
  · iexact Hc
  ihave Hseqs := seqs0_split g D.nc $$ Hseqs
  ihave #Hsp : srvPers K $$ []
  · unfold srvPers
    iframe Hcp Hra Hlis Hdi
    ipureintro; exact ⟨hss, hγ⟩
  imodintro
  iexists ρ, K, γp
  isplitr; · ipureintro; rfl
  isplitl [Ht0 Hds Hkp Hfr Hlib Hunits]
  · unfold orchShare
    iframe Hcp Hra Hdi Hrem Hmap Hpend Hlib Hunits
    isplitr
    · ipureintro; exact ⟨hss, hγ⟩
    isplitl [Ht0]
    · unfold drawTok; iexact Ht0
    unfold drawPre drawPre1
    iframe Hkp Hfr
    iexact Hds
  isplitl [Hseqs]
  · iapply (BigSepL.bigSepL_impl (Φ := fun _ c => seqOwn (GF := GF) g c 1)) $$ Hseqs
    imodintro
    iintro %k %c %hk Hn
    have hc : c < D.nc := by
      have := List.mem_of_getElem? hk
      simpa using this
    unfold cliShare
    iframe Hdi Hid Hra Hn
    isplitr; · ipureintro; exact hss
    isplitr
    · iapply BigSepL.bigSepL_lookup (clients_getD D c hc) $$ Hrem
    ipureintro
    rw [Hρ, if_pos (List.mem_of_getElem? (clients_getD D c hc))]
  iapply (BigSepL.bigSepL_impl (Φ := fun _ j => ghostMapElem (GF := GF) (K := Nat) (V := Unit) sh j
    (DFrac.own 1) ())) $$ Htoks
  imodintro
  iintro %k %j %hk Ht
  have hj : 1 ≤ j ∧ j ≤ D.ns := by
    have := List.mem_of_getElem? hk
    simp only [List.mem_range'_1, hraft_dist.Deployment.ns] at this ⊢
    omega
  iapply srvShare_of K j hj
  iframe Hsp
  unfold shareTok; iexact Ht

end start

end github_com.hashicorp.raft.examples.hraftnet
end Perennial
