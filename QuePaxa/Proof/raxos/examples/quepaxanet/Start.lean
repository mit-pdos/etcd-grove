/- Lean-first (no Rocq counterpart).

**quepaxa's start** (the lab's `Kit/Start.lean`, re-based on the deployment `QpCfg.cfgD`): from the
deployment's start resources as `robust_of_distProtoLisRB` gives them (`Net/Statement/DistBridgeLis`:
the protocol library's registry, the listed addresses `listedAddrs` unset, the wildcards `wildLis`
unset), allocate QuePaxa's ghost names (`StartGhost.lean`), the gRPC library's slot map, the two
invariants, the slot map and the pending library of remote, and set every address's protocols
(`netProtos`, remote's on the serve addresses); give the orchestrator, each client machine and each
server machine its share: exactly the preconditions of `Orch.spec`, `Client.spec` and `Server.spec`
(`ClientSpec.lean`) but the package's initialization and the deployment's value (`qp_start`).

**The addresses.** The listed addresses are every address of the deployment but the proxies' and the
recorders' (`listedAddrs`, a permutation of `d.addrs` with `d.wildAddrs` taken out: `addrs_perm`);
the wildcards are the proxies' and the recorders' `"0.0.0.0:<port>"` (`wildLis`, `wildOf` of
`d.wildAddrs`, `wildLis_eq`). The bridge's side conditions follow from `WellFormed` (`d.WF`): the
listed addresses distinct and valid, no two wildcards taking an address in common (their owners'
ports are distinct: `WF.alone`), no wildcard taking a listed address (`WF.lisAccepts_wild`).

The recorders' wildcards serve their gRPC tables (`grpc_lis_set`, over the slot map
`depSlots_alloc` gives; quepaxa-plain plan §8 step 5).
-/
module

public import QuePaxa.Proof.raxos.examples.quepaxanet.StartGhost

@[expose] public section

variable [Perennial.raxos.QpCfg]

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

namespace Perennial

namespace raxos.examples.quepaxanet

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net BigSepM BigSepL EtcdGrove
open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote
open raxos raxos.pure quepaxa_dist

/-! ## The addresses -/

/-- The wildcard at an address's port (`"0.0.0.0:" + port`: `proxy.go`'s and `recorder.go`'s). -/
def wildOf (a : GoString) : GoString := go!"0.0.0.0:" ++ fmt.decimalNat (portNat a)

/-- The listed addresses: every address of the deployment but the proxies' and the recorders'. -/
def listedAddrs : List GoString :=
  QpCfg.cfgD.clientAddrs ++ QpCfg.cfgD.cconfAddrs ++ QpCfg.cfgD.confAddrs ++ QpCfg.cfgD.serveAddrs

/-- The wildcard listeners: the proxies', then the recorders'. -/
def wildLis : List GoString := (List.range' 1 nS).map proxyLis ++ (List.range' 1 nS).map recLis

theorem map_getD_range (l : List GoString) : (List.range l.length).map (fun c => l.getD c []) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact getD_eq_getElem h2

theorem map_getD_range' (l : List GoString) :
    (List.range' 1 l.length).map (fun k => l.getD (k - 1) []) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range']
  rw [show 1 + 1 * i - 1 = i by omega]
  exact getD_eq_getElem h2

theorem clientAddrs_eq : (List.range nC).map clientAddr = QpCfg.cfgD.clientAddrs := by
  have h := map_getD_range QpCfg.cfgD.clientAddrs
  rw [quepaxa_dist.Deployment.length_clientAddrs] at h
  exact h

theorem cconfAddrs_eq : (List.range nC).map cconfAddr = QpCfg.cfgD.cconfAddrs := by
  have h := map_getD_range QpCfg.cfgD.cconfAddrs
  rw [quepaxa_dist.Deployment.length_cconfAddrs] at h
  exact h

theorem serveAddrs_eq : (List.range nC).map serveAddr = QpCfg.cfgD.serveAddrs := by
  have h := map_getD_range QpCfg.cfgD.serveAddrs
  rw [quepaxa_dist.Deployment.length_serveAddrs] at h
  exact h

theorem confAddrs_eq : (List.range' 1 nS).map confAddr = QpCfg.cfgD.confAddrs := by
  have h := map_getD_range' QpCfg.cfgD.confAddrs
  rw [quepaxa_dist.Deployment.length_confAddrs] at h
  exact h

theorem proxyAddrs_eq : (List.range' 1 nS).map proxyAddr = QpCfg.cfgD.proxyAddrs := by
  have h := map_getD_range' QpCfg.cfgD.proxyAddrs
  rw [quepaxa_dist.Deployment.length_proxyAddrs] at h
  exact h

theorem recAddrs_eq : (List.range' 1 nS).map recAddr = QpCfg.cfgD.recAddrs := by
  have h := map_getD_range' QpCfg.cfgD.recAddrs
  rw [quepaxa_dist.Deployment.length_recAddrs] at h
  exact h

theorem wildLis_eq : wildLis = QpCfg.cfgD.wildAddrs.map wildOf := by
  unfold wildLis quepaxa_dist.Deployment.wildAddrs
  rw [List.map_append, ← proxyAddrs_eq, ← recAddrs_eq, List.map_map, List.map_map]
  congr 1 <;> exact List.map_congr_left (fun _ _ => rfl)

/-- Three projections of each element, flattened, are the three projections' lists. -/
theorem flatMap3_perm {α β : Type _} (f g h : α → β) : ∀ l : List α,
    (l.flatMap (fun x => [f x, g x, h x])).Perm (l.map f ++ l.map g ++ l.map h)
  | [] => by simp
  | x :: l => by
    have ih := flatMap3_perm f g h l
    simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append]
    refine List.Perm.cons _ ?_
    refine (List.Perm.cons _ (List.Perm.cons _ ih)).trans ?_
    refine (List.Perm.swap _ _ _).trans ?_
    refine (List.Perm.cons _ ?_).trans List.perm_middle.symm
    exact (List.Perm.cons _ (List.Perm.refl _)).trans
      (by rw [List.append_assoc, List.append_assoc]; exact List.perm_middle.symm)

/-- **The listed addresses and the wildcards' owners are the deployment's addresses.** -/
theorem addrs_perm : (listedAddrs ++ QpCfg.cfgD.wildAddrs).Perm QpCfg.cfgD.addrs := by
  have h1 := flatMap3_perm quepaxa_dist.ServerAddrs.proxy quepaxa_dist.ServerAddrs.recorder
    quepaxa_dist.ServerAddrs.conf QpCfg.cfgD.servers
  have h2 := flatMap3_perm quepaxa_dist.ClientAddrs.client quepaxa_dist.ClientAddrs.conf
    quepaxa_dist.ClientAddrs.serve QpCfg.cfgD.clients
  have h3 := (h1.append h2).symm
  refine List.Perm.trans ?_ h3
  rw [List.perm_iff_count]
  intro a
  unfold listedAddrs quepaxa_dist.Deployment.wildAddrs quepaxa_dist.Deployment.clientAddrs
    quepaxa_dist.Deployment.cconfAddrs quepaxa_dist.Deployment.confAddrs
    quepaxa_dist.Deployment.serveAddrs quepaxa_dist.Deployment.proxyAddrs
    quepaxa_dist.Deployment.recAddrs
  simp only [List.count_append]
  omega

theorem listed_wild_nodup : (listedAddrs ++ QpCfg.cfgD.wildAddrs).Nodup :=
  addrs_perm.nodup_iff.2 QpCfg.cfgWF.nodup

theorem listedAddrs_nodup : listedAddrs.Nodup := (List.nodup_append.1 listed_wild_nodup).1

theorem listedAddrs_mem {a : GoString} (h : a ∈ listedAddrs) : a ∈ QpCfg.cfgD.addrs :=
  addrs_perm.subset (List.mem_append_left _ h)

theorem listedAddrs_ok : ∀ a ∈ listedAddrs, addrOk a = true :=
  fun a h => QpCfg.cfgWF.ok a (listedAddrs_mem h)

theorem serveAddrs_nodup : QpCfg.cfgD.serveAddrs.Nodup :=
  listedAddrs_nodup.sublist (List.sublist_append_right _ _)

theorem wildOf_port (w : GoString) : wildPort (wildOf w) = some (fmt.decimalNat (portNat w)) :=
  wildPort_zero _

/-- **No two wildcards take an address in common.** -/
theorem wildLis_pairwise :
    wildLis.Pairwise (fun l1 l2 => ∀ a, lisAccepts l1 a → ¬ lisAccepts l2 a) := by
  rw [wildLis_eq, List.pairwise_map]
  have hnd : QpCfg.cfgD.wildAddrs.Nodup := (List.nodup_append.1 listed_wild_nodup).2.1
  refine hnd.imp_of_mem (fun {w1 w2} h1 h2 hne => ?_)
  refine wild_disj (wildOf_port w1) (wildOf_port w2) (portOf_zero _) (portOf_zero _) ?_
  intro he
  have hp := decimalNat_inj he
  exact QpCfg.cfgWF.alone w1 h1 w2 (QpCfg.cfgD.wildAddrs_sub w2 h2) (Ne.symm hne) hp.symm

/-- **No wildcard takes a listed address.** -/
theorem wildLis_disj : ∀ a ∈ listedAddrs, ∀ la ∈ wildLis, ¬ lisAccepts la a := by
  intro a ha la hla h
  rw [wildLis_eq, List.mem_map] at hla
  obtain ⟨w, hw, rfl⟩ := hla
  have he := QpCfg.cfgWF.lisAccepts_wild hw (listedAddrs_mem ha) (wildOf_port w) h
  subst he
  exact (List.nodup_append.1 listed_wild_nodup).2.2 _ ha _ hw rfl

theorem proxyLis_ok (k : Nat) (hk : k ∈ List.range' 1 nS) : listenOk (proxyLis k) = true :=
  proxyLis_listenOk k (by simp at hk; omega)

theorem recLis_ok (r : Nat) (hr : r ∈ List.range' 1 nS) : listenOk (recLis r) = true :=
  recLis_listenOk r (by simp at hr; omega)

section start
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]
variable [π : NetProtoGS]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- Set the protocols of the addresses `f c` (`c ∈ l`), `P c` and `Q c`. -/
theorem addrs_set_proto_map (E : CoPset) (f : Nat → GoString) (P Q : Nat → Proto GF) :
    ∀ l : List Nat,
    ⊢ regCtx (Gg := Gg) -∗ ([∗list] c ∈ l, addrUnset (Gg := Gg) (f c)) ={E}=∗
      [∗list] c ∈ l, addrProto (Gg := Gg) (f c) (P c) (Q c)
  | [] => by
    iintro - -
    imodintro
    iapply bigSepL_nil.2; iempintro
  | c :: l => by
    iintro #Hreg Hs
    icases bigSepL_cons.1 $$ Hs with ⟨Hu, Hs⟩
    imod addr_set_proto E (f c) (P c) (Q c) $$ Hreg Hu with #Hp
    imod addrs_set_proto_map E f P Q l $$ Hreg Hs with Hps
    imodintro
    iapply bigSepL_cons.2
    iframe Hp Hps

/-- Set the protocols of the listeners `f k` (`k ∈ l`), `P k` and `Q k`. -/
theorem lis_set_proto_map (E : CoPset) (f : Nat → GoString) (P Q : Nat → Proto GF) :
    ∀ l : List Nat, (∀ k ∈ l, listenOk (f k) = true) →
    ⊢ regCtx (Gg := Gg) -∗ ([∗list] k ∈ l, lisUnset (Gg := Gg) (f k)) ={E}=∗
      [∗list] k ∈ l, lisProto (Gg := Gg) (f k) (P k) (Q k)
  | [], _ => by
    iintro - -
    imodintro
    iapply bigSepL_nil.2; iempintro
  | k :: l, hok => by
    iintro #Hreg Hs
    icases bigSepL_cons.1 $$ Hs with ⟨Hu, Hs⟩
    imod lis_set_proto E (f k) (P k) (Q k) (hok k List.mem_cons_self) $$ Hreg Hu with #Hp
    imod lis_set_proto_map E f P Q l (fun k' h => hok k' (List.mem_cons_of_mem _ h)) $$ Hreg Hs
      with Hps
    imodintro
    iapply bigSepL_cons.2
    iframe Hp Hps

/-- The recorders' listeners: every address recorder `r`'s wildcard takes serves its table
(`grpc_lis_set`, over the gRPC library's slot map `σ`). -/
theorem recs_setup (E : CoPset) (γ : QNames) (σ : NetSlotGS) : ∀ l : List Nat,
    (∀ r ∈ l, listenOk (recLis r) = true) →
    ⊢ regCtx (Gg := Gg) -∗ depSlotsCtx (Gg := Gg) (σ := σ) -∗
      ([∗list] r ∈ l, lisUnset (Gg := Gg) (recLis r)) ={E}=∗ [∗list] r ∈ l, recLisG (G := Gg) γ r
  | [], _ => by
    iintro - - -
    imodintro
    iapply bigSepL_nil.2; iempintro
  | r :: l, hok => by
    iintro #Hreg #Hs Hus
    icases bigSepL_cons.1 $$ Hus with ⟨Hu, Hus⟩
    imod grpc_lis_set (Gg := Gg) (π := π) (σ := σ) E (recLis r) (consensusSvc (G := Gg) γ r)
      (hok r List.mem_cons_self) $$ Hreg Hs Hu with #Hp
    imod recs_setup E γ σ l (fun k' h => hok k' (List.mem_cons_of_mem _ h)) $$ Hreg Hs Hus with Hps
    imodintro
    iapply bigSepL_cons.2
    iframe Hps
    unfold recLisG
    iexists σ
    iexact Hp

/-- Every protocol of `netProtos` from the listed addresses (but the serve addresses) and the
wildcards unset. -/
theorem net_setup (γ : QNames) (σ : NetSlotGS) :
    ⊢ regCtx (Gg := Gg) -∗ depSlotsCtx (Gg := Gg) (σ := σ) -∗
      ([∗list] c ∈ List.range nC, addrUnset (Gg := Gg) (clientAddr c)) -∗
      ([∗list] c ∈ List.range nC, addrUnset (Gg := Gg) (cconfAddr c)) -∗
      ([∗list] k ∈ List.range' 1 nS, addrUnset (Gg := Gg) (confAddr k)) -∗
      ([∗list] k ∈ List.range' 1 nS, lisUnset (Gg := Gg) (proxyLis k)) -∗
      ([∗list] r ∈ List.range' 1 nS, lisUnset (Gg := Gg) (recLis r)) ={⊤}=∗
      netProtos γ := by
  iintro #Hreg #Hw Hcl Hcc Hcf Hpx Hrc
  imod addrs_set_proto_map ⊤ clientAddr (clientInProto γ) (fun _ => silentProto) (List.range nC)
    $$ Hreg Hcl with #Hpc
  imod addrs_set_proto_map ⊤ cconfAddr (fun _ => confInProto γ) (fun _ => ackProto) (List.range nC)
    $$ Hreg Hcc with #Hpcc
  imod addrs_set_proto_map ⊤ confAddr (fun _ => confInProto γ) (fun _ => ackProto) (List.range' 1 nS)
    $$ Hreg Hcf with #Hpcf
  imod lis_set_proto_map ⊤ proxyLis (proxyInProto γ) (fun _ => silentProto) (List.range' 1 nS)
    proxyLis_ok $$ Hreg Hpx with #Hpp
  imod recs_setup ⊤ γ σ (List.range' 1 nS) recLis_ok $$ Hreg Hw Hrc with #Hpr
  imodintro
  unfold netProtos
  iframe Hpc Hpcc Hpcf Hpp Hpr

instance spentLb_persistent (γ : QNames) (m : Int) : Persistent (spentLb (GF := GF) γ m) := by
  unfold spentLb; infer_instance

/-- The client machines' shares, from their parts. -/
theorem clients_dist (γ : QNames) : ∀ l : List Nat,
    ⊢ sharedRes γ -∗
      ([∗list] c ∈ l, ghostMapElem γ.cnt c (DFrac.own (1 : Qp).half) (0 : Nat)) -∗
      ([∗list] c ∈ l, [∗list] t ∈ ticketsOf c, ticketTok γ t) -∗
      [∗list] c ∈ l, clientRes γ c
  | [] => by
    iintro - - -
    iapply bigSepL_nil.2; iempintro
  | c :: l => by
    iintro #Hsh Hns Htks
    icases bigSepL_cons.1 $$ Hns with ⟨Hn, Hns⟩
    icases bigSepL_cons.1 $$ Htks with ⟨Htk, Htks⟩
    iapply bigSepL_cons.2
    isplitl [Hn Htk]
    · unfold clientRes; iframe Hn Htk Hsh
    iapply clients_dist γ l $$ Hsh Hns Htks

/-- The server machines' shares, from their parts. -/
theorem servers_dist (γ : QNames) : ∀ l : List Nat,
    ⊢ sharedRes γ -∗ ([∗list] k ∈ l, netTok γ k) -∗
      ([∗list] k ∈ l, recHalf (GF := GF) γ ((k : Nat) : Int) ∅) -∗
      ([∗list] k ∈ l, initFront (GF := GF) γ ((k : Nat) : Int) 1) -∗
      [∗list] k ∈ l, serverRes γ k
  | [] => by
    iintro - - - -
    iapply bigSepL_nil.2; iempintro
  | k :: l => by
    iintro #Hsh Hts Hrs Hfs
    icases bigSepL_cons.1 $$ Hts with ⟨Ht, Hts⟩
    icases bigSepL_cons.1 $$ Hrs with ⟨Hr, Hrs⟩
    icases bigSepL_cons.1 $$ Hfs with ⟨Hf, Hfs⟩
    iapply bigSepL_cons.2
    isplitl [Ht Hr Hf]
    · unfold serverRes; iframe Ht Hr Hf Hsh
    iapply servers_dist γ l $$ Hsh Hts Hrs Hfs

theorem serverIds_nat : serverIds = (List.range' 1 nS).map (fun k : Nat => (k : Int)) := rfl

theorem range'_one (n : Nat) : List.range' 1 n = (List.range n).map (fun i => i + 1) := by
  rw [List.range'_eq_map_range]
  congr 1
  funext i
  omega

theorem qR_init (γ : QNames) : (qR (Gg := Gg) γ).B.init = kvAbs [] := rfl

/-- **quepaxa's start** (see the file header): from the registry, the listed addresses unset and
the wildcards unset, QuePaxa's ghost state and every machine's share. -/
theorem qp_start :
    ⊢ regCtx (Gg := Gg) -∗ ([∗list] a ∈ listedAddrs, addrUnset (Gg := Gg) a) -∗
      ([∗list] la ∈ wildLis, lisUnset (Gg := Gg) la) ={⊤}=∗
      ∃ (γ : QNames) (ρ : RemoteGS) (γp : PendNames),
        orchRes γ ∗ ([∗list] a ∈ QpCfg.cfgD.serveAddrs, remoteAddr (Gg := Gg) (ρ := ρ) (qR γ) a) ∗
        mapCtx (Gg := Gg) (ρ := ρ) (I := QIn) ∗
        pendCtx (Gg := Gg) (qR γ) (qS0 (GF := GF)) γp ∗
        pendLib (Gg := Gg) (qS0 (GF := GF)) γp (qS0 (GF := GF)).M.init ∗
        ([∗list] a ∈ QpCfg.cfgD.serveAddrs, budUnits (Gg := Gg) (ρ := ρ) a 60) ∗
        ([∗list] c ∈ List.range nC, clientRes γ c) ∗
        ([∗list] i ∈ List.range nS, serverRes γ (i + 1)) := by
  iintro #Hreg Hs Hl
  unfold listedAddrs
  icases bigSepL_append.1 $$ Hs with ⟨Hs, Hca⟩
  icases bigSepL_append.1 $$ Hs with ⟨Hs, Hcf⟩
  icases bigSepL_append.1 $$ Hs with ⟨Hcl, Hcc⟩
  rw [← clientAddrs_eq, ← cconfAddrs_eq, ← confAddrs_eq, bigSepL_map, bigSepL_map, bigSepL_map]
  unfold wildLis
  icases bigSepL_append.1 $$ Hl with ⟨Hpx, Hrc⟩
  rw [bigSepL_map, bigSepL_map]
  imod alloc_init (Gg := Gg) with ⟨%γ, Hc, Hsm, Ho0⟩
  imod depSlots_alloc (Gg := Gg) (π := π) ⊤ with ⟨%σ, #Hw⟩
  imod net_setup γ σ $$ Hreg Hw Hcl Hcc Hcf Hpx Hrc with #Hnet
  iunfold ownRes at Ho0
  icases Ho0 with ⟨Hconf, Hp, Hcnt, Htick, #Hnil, #Hspent, Hrecs, Hfronts, Hnets⟩
  imod inv_alloc consN ⊤ (consInv γ) $$ [Hc] with #Hci
  · inext; iapply consInv_init $$ Hc
  imod inv_alloc smrN ⊤ (smrInv γ) $$ [Hsm] with #Hsi
  · inext; iapply smrInv_init; iframe Hsm Hnil
  ihave #Hb : batchReg γ go!"nil" nilBatch $$ []
  · unfold batchReg; iexists RegEntry.nil; iframe Hnil; ipureintro
    exact ⟨rfl, fun _ => rfl, fun h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  ihave #Hsh : sharedRes γ $$ []
  · unfold sharedRes; iframe Hci Hsi Hnet Hb Hspent
  imod mapCtx_alloc (Gg := Gg) (I := QIn) ⊤ QpCfg.cfgD.serveAddrs 60 serveAddrs_nodup
    with ⟨%ρ, -, #Hmap, Hbud⟩
  imod addrs_set_proto (Gg := Gg) ⊤ (fun a => reqP (Gg := Gg) (RBase.svc (qR γ)) a)
    (fun _ => repP (Gg := Gg) (RBase.svc (qR γ))) QpCfg.cfgD.serveAddrs $$ Hreg Hca with #Hpc
  ihave Hown : (qR (Gg := Gg) γ).sysState (qR (Gg := Gg) γ).B.init $$ [Hp]
  · rw [qR_init]
    unfold qR qR.vals ownState
    dsimp only
    iexists []
    iframe Hp
    ipureintro; rfl
  imod pend_alloc (Gg := Gg) (qR γ) ⊤ (qS0 (GF := GF)) rfl $$ Hown with ⟨%γp, #Hpend, Hlib⟩
  rw [serverIds_nat, bigSepL_map, bigSepL_map]
  imodintro
  iexists γ, ρ, γp
  isplitl [Hconf]
  · unfold orchRes; iframe Hconf Hsh
  isplitr
  · unfold remoteAddr svcAddr; iexact Hpc
  iframe Hmap Hpend Hlib Hbud
  isplitl [Hcnt Htick]
  · iapply clients_dist γ (List.range nC) $$ Hsh Hcnt Htick
  · ihave Hss := servers_dist γ (List.range' 1 nS) $$ Hsh Hnets Hrecs Hfronts
    rw [range'_one, bigSepL_map]
    iexact Hss

end start

end raxos.examples.quepaxanet
end Perennial
