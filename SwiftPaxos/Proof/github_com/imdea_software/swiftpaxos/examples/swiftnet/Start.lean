/-
**The deployment's start** (in place of the lab's `Proof/swiftnet/Start.lean`, `StartOk`, for the
kit over remote; dsv-epaxos's `ep_ghost_start`/`ep_start` are the pattern): from the start's
registry (`regCtx`), the deployment's exact addresses unset (`swStartAddrs`: the plain addresses
and the replicas' net/rpc addresses) and its listeners unset (`swLas`: the master's wildcard
`masterLis`, `":port"`, and the replicas' peer wildcards `replicaLis`, `"0.0.0.0:port"`), allocate

* the configuration's and the membership's mono lists (their writers' tokens to the orchestrator
  and the master), the slot's abstract key-value state `γ.lin` (half to `sp.alloc`, half to the
  link invariant), the SwiftPaxos names, invariant, client and replica shares and prediction
  tokens (`sp.alloc`);
* the net/rpc world: the raw world `W₀ = ⟨services γc γm, γw⟩`, the kit's world its HTTP form
  `RpcHttpAddr.httpW W₀` (the project lead's EPaxos review, 1), the latter's connection registry
  (`regInv`, at `W₀`'s name: `httpW_reg`);
* remote's store's ghost variable `γk` at the model's initial state (half `sysK γk`, which the
  top level hands to remote's pending library, half to the link invariant `linkInv γ γk`);

and set the protocols: the plain addresses' (`addrs_set_proto`, `protoP`/`protoQ`), the replicas'
peer listeners' (`lis_set_proto`, `sp.inP`/`sp.outQ`), and the rpc listeners' over HTTP
(`RpcHttpAddr.rpcLisP_set`, at `masterLis` and, as exact listeners, at the replicas' net/rpc addresses;
the handshake premise from `httpW_hs`/`httpW_hsAns`). The result: `common γ` and each node's share
(`conf.writer γ`, `clientNodeShare γ c`, `serverShare γ i`), the link invariant and `sysK γk` at
the initial state.

The client machines' request addresses (`clientAddrs`) are remote's: the top level sets them.

All over the deployment (`SwCfg`): the addresses' validity and distinctness from `WF.ok`/`WF.nodup`
(`swAddrs_ok`, `swAddrs_nodup`), the wildcards' disjointness from each other and from the exact
addresses from `WF.alone` (`swLas_pairwise`, `swLas_disj`: a wildcard at a wildcard owner's port takes
no other address of the deployment, `masterLis_alone`, `replicaLis_alone`), what the deployment
bridge needs of them.
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.ClientLin
public import GooseLang.Ext.Net.Decide

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.github_com.imdea_software.swiftpaxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net Dsv

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp
  GooseGlobalGS.gooseInvGS netShaExts_has netShaExts_hasSha256 netShaExts_hasClock

/-! ## The deployment's addresses and listeners -/

section addrs
variable [SwCfg]

/-- The deployment's listeners: the master's and the replicas' peer wildcards. -/
def swLas : List GoString := masterLis :: replicaLis

theorem masterLis_ok : listenOk masterLis = true := swiftpaxos_dist.listenOk_any masterAddr_ok

theorem replicaLis_ok : ∀ la ∈ replicaLis, listenOk la = true := by
  intro la h
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
  exact swiftpaxos_dist.listenOk_zero (replicaAddrs_ok w hw)

theorem masterLis_master : lisAccepts masterLis masterAddr :=
  Or.inr ⟨_, swiftpaxos_dist.wildPort_any _, swiftpaxos_dist.portOf_addrOk masterAddr_ok⟩

/-- **The wildcards take no address in common** (their owners' ports are distinct: `WF.alone`). -/
theorem swLas_pairwise :
    swLas.Pairwise (fun l1 l2 => ∀ a, lisAccepts l1 a → ¬ lisAccepts l2 a) := by
  unfold swLas replicaLis
  rw [List.pairwise_cons, List.pairwise_map]
  refine ⟨?_, ?_⟩
  · intro l2 hl2
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hl2
    exact swiftpaxos_dist.wild_disj (swiftpaxos_dist.wildPort_any _)
      (swiftpaxos_dist.wildPort_zero _) (swiftpaxos_dist.portOf_any _)
      (swiftpaxos_dist.portOf_zero _)
      (fun e => replica_port_ne_master hw (swiftpaxos_dist.decimalNat_inj e).symm)
  · refine replicaAddrs_nodup.imp_of_mem (fun {w1 w2} h1 h2 hne => ?_)
    exact swiftpaxos_dist.wild_disj (swiftpaxos_dist.wildPort_zero _)
      (swiftpaxos_dist.wildPort_zero _) (swiftpaxos_dist.portOf_zero _)
      (swiftpaxos_dist.portOf_zero _)
      (fun e => replica_port_ne h1 h2 hne (swiftpaxos_dist.decimalNat_inj e).symm)

/-- **No wildcard takes an exact address of the start** (a wildcard takes only its owner's address
among the deployment's, `WF.alone`, and the owners are not exact addresses). -/
theorem swLas_disj : ∀ a ∈ swAddrs, ∀ la ∈ swLas, ¬ lisAccepts la a := by
  intro a ha la hla h
  rcases List.mem_cons.1 hla with rfl | hla
  · exact masterAddr_not_sw (masterLis_alone (swAddrs_sub ha) h ▸ ha)
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hla
    exact replica_not_sw hw (replicaLis_alone hw (swAddrs_sub ha) h ▸ ha)

theorem getD_mem {l : List GoString} {c : Nat} (h : c < l.length) : l.getD c go!"" ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

end addrs

/-! ## The ghost start -/

/-- A list's addresses' tokens, from their validity (`addrTok` is pure). -/
theorem addrToks_of {GF : BundledGFunctors} (l : List GoString) (h : ∀ a ∈ l, addrOk a = true) :
    ⊢ ([∗list] a ∈ l, addrTok (GF := GF) a) := by
  induction l with
  | nil => iapply BigSepL.bigSepL_nil.2; iempintro
  | cons a l ih =>
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · unfold addrTok; ipureintro; exact h a (List.mem_cons_self ..)
    · iapply ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

section ghost
variable [GoGlobalContext] [G : GooseGlobalGS .hasLC netDistGF] [SwiftNetPkgState netDistGF] [SwCfg]

/-- At a valid address, the address unset is the listener at it unset (an exact listener;
dsv-epaxos's). -/
theorem addrUnset_lisUnset (a : GoString) (h : addrOk a = true) :
    addrUnset (GF := netDistGF) a ⊢ lisUnset a := by
  have hl : PartialMap.get? (addrSpace ()) a = some () := by
    rw [gmap_get?_eq]; exact addrSpace_lookup_ok () h
  unfold addrUnset lisUnset
  have key : ∀ {k : GoString} {v : Unit}, PartialMap.get? (Std.delete (addrSpace ()) a) k = some v →
      (iprop(□ True) : IProp netDistGF) ⊢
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

/-- **The ghost start** (see the file header), over the deployment: client `c`'s share for each of
its `nClients` clients, server `i`'s for the master (`i = 0`) and each of its `nReplicas` replicas
(`sp.alloc`'s replica slots from `nReplicas` to 29 are dropped). -/
theorem sw_start [RA : RpcHttpAddr netDistGF] :
    ⊢ regCtx (Gg := G) -∗ ([∗list] a ∈ swStartAddrs, addrUnset a) -∗
      ([∗list] la ∈ swLas, lisUnset la) ={⊤}=∗
      ∃ (γ : SwiftNames netDistGF) (γk : GName),
        common γ ∗ conf.writer γ ∗ cnode.linkInv γ γk ∗
        cnode.sysK γk (examples.swiftnet.swB.init) ∗
        ([∗list] c ∈ List.range nClients, clientNodeShare γ c) ∗
        ([∗list] i ∈ List.range (nReplicas + 1), serverShare γ i) := by
  have hnr := nReplicas_bounds
  have h7 : List.range 34 =
      List.range nReplicas ++ (List.range (34 - nReplicas)).map (nReplicas + ·) := by
    rw [← List.range_add]; congr 1; omega
  rw [show nClients = SwCounts.nc from rfl]
  iintro #Hreg Hs Hl
  -- the ghost names
  imod mono_list_own_alloc (GF := netDistGF) ([] : List Conf) with ⟨%γc, Hc, -⟩
  imod mono_list_own_alloc (GF := netDistGF) ([] : List (List GoString)) with ⟨%γm, Hm, -⟩
  imod ghostVar_alloc (GF := netDistGF) ([] : List (GoString × GoString)) with ⟨%γl, Hlv⟩
  icases (ghostVar_split_half γl 1 _).1 $$ Hlv with ⟨Hl1, Hl2⟩
  imod sp.alloc γc γm γl $$ Hl2 with ⟨%γsp, #Hinv, Hcl, Hreps, Hpt⟩
  imod ghostVar_alloc (GF := netDistGF) (cnode.kpair examples.swiftnet.swB.init) with ⟨%γk, Hkv⟩
  icases (ghostVar_split_half γk 1 _).1 $$ Hkv with ⟨Hk1, Hk2⟩
  imod ghost_map_alloc_empty (GF := netDistGF) (K := Nat) (V := net.rpc.RpcConnNames)
    with ⟨%γw, Hw⟩
  let W₀ : net.rpc.RpcWorld netDistGF := { SS := services γc γm, reg := γw }
  let W : net.rpc.RpcWorld netDistGF := RA.httpW W₀
  let γ : SwiftNames netDistGF := ⟨γc, γm, W, γsp, γl⟩
  have HW : W.SS = services γc γm := RA.httpW_SS W₀
  have hhs : ∀ a, RA.worldHs W a = connectReq defaultRPCPath ∧ RA.worldHsAns W a = connectAns :=
    fun a => ⟨RA.httpW_hs W₀ a, RA.httpW_hsAns W₀ a⟩
  -- the rpc world's connection registry
  imod inv_alloc net.rpc.regN' ⊤ (net.rpc.regInv W) $$ [Hw] with #HregW
  · inext
    unfold net.rpc.regInv
    rw [show W.reg = γw from RA.httpW_reg W₀]
    iexists ∅
    iframe Hw
    iapply BigSepM.bigSepM_empty.2; iempintro
  -- the link invariant
  imod inv_alloc cnode.linkN ⊤ (cnode.linkI γ γk) $$ [Hk2 Hl1] with #Hlink
  · inext
    unfold cnode.linkI
    iexists cnode.kpair examples.swiftnet.swB.init, []
    iframe Hk2 Hl1
    ipureintro
    constructor <;> rfl
  -- the protocols
  unfold swStartAddrs
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hp, Hr⟩
  imod addrs_set_proto ⊤ (protoP γ) (protoQ γ) plainAddrs $$ Hreg Hp with #Hpp
  unfold swLas
  icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨Hml, Hrl⟩
  ihave Hrl : [∗list] la ∈ replicaLis,
      |={⊤}=> lisProto la (sp.inP γ.sp γ.conf γ.mem) (sp.outQ γ.sp γ.conf γ.mem) $$ [Hrl]
  · iapply BigSepL.bigSepL_impl $$ Hrl
    iintro !> %j %la %hla Hu
    iapply lis_set_proto ⊤ la _ _ (replicaLis_ok la (List.mem_of_getElem? hla)) $$ Hreg Hu
  imod BigSepL2.bigSepL_fupd ⊤ _ _ $$ Hrl with #Hrl
  imod RA.rpcLisP_set ⊤ γ.W masterLis _ _ masterLis_ok (fun a _ => hhs a) $$ Hreg HregW Hml
    with #Hml
  ihave Hr : [∗list] a ∈ replicaRpcAddrs,
      |={⊤}=> RA.rpcLisP γ.W a (connectReq defaultRPCPath) connectAns $$ [Hr]
  · iapply BigSepL.bigSepL_impl $$ Hr
    iintro !> %j %a %ha Hu
    have hok : addrOk a = true := replicaRpcAddrs_ok a (List.mem_of_getElem? ha)
    ihave Hu := addrUnset_lisUnset a hok $$ Hu
    iapply RA.rpcLisP_set ⊤ γ.W a _ _ (by simp [listenOk, hok]) (fun a _ => hhs a)
      $$ Hreg HregW Hu
  imod BigSepL2.bigSepL_fupd ⊤ _ _ $$ Hr with #Hr
  ihave #Hcommon : common γ $$ []
  · unfold common
    iframe Hpp Hrl Hinv
    isplitr
    · ipureintro; exact HW
    unfold rpcLis
    iapply BigSepL.bigSepL_cons.2
    isplitl []
    · iexact Hml
    iexact Hr
  -- the shares
  ihave Hcs := sp.clientsStart_split $$ Hcl
  unfold sp.allPNodes
  icases BigSepL.bigSepL_append.1 $$ Hpt with ⟨Hptc, Hptr⟩
  rw [BigSepL.bigSepL_map sp.PNode.cl, BigSepL.bigSepL_map sp.PNode.rep, h7]
  icases BigSepL.bigSepL_append.1 $$ Hreps with ⟨Hreps, -⟩
  icases BigSepL.bigSepL_append.1 $$ Hptr with ⟨Hptr, -⟩
  imodintro
  iexists γ, γk
  unfold cnode.linkInv cnode.sysK
  iframe Hcommon Hlink Hk1
  isplitl [Hc]
  · unfold conf.writer; iexact Hc
  isplitl [Hcs Hptc]
  · ihave H := BigSepL.bigSepL_sep_eqv.2 $$ [Hcs Hptc]
    · iframe Hcs Hptc
    iapply BigSepL.bigSepL_impl $$ H
    iintro !> %j %c %hc ⟨H1, H2⟩
    have hcn : c < nClients := List.mem_range.1 (List.mem_of_getElem? hc)
    unfold clientNodeShare
    iframe H1 H2 Hcommon
    unfold addrTok
    isplitr
    · ipureintro
      exact clientConfAddrs_ok _ (getD_mem (by rw [length_clientConfAddrs]; exact hcn))
    ipureintro
    exact clientStartAddrs_ok _ (getD_mem (by rw [length_clientStartAddrs]; exact hcn))
  · rw [List.range_succ_eq_map]
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hm]
    · unfold serverShare
      simp only [↓reduceIte]
      iframe Hcommon
      isplitr
      · iapply addrToks_of
        intro x hx
        simp only [serverAddrs, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · exact masterAddr_ok
        · exact confAddrs_ok _ (getD_mem (by rw [length_confAddrs]; omega))
      unfold mem.writer; iexact Hm
    rw [BigSepL.bigSepL_map Nat.succ]
    ihave H := BigSepL.bigSepL_sep_eqv.2 $$ [Hreps Hptr]
    · iframe Hreps Hptr
    iapply BigSepL.bigSepL_impl $$ H
    iintro !> %j %k %hk ⟨H1, H2⟩
    have hkn : k < nReplicas := List.mem_range.1 (List.mem_of_getElem? hk)
    unfold serverShare
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
    iframe H1 H2 Hcommon
    iapply addrToks_of
    intro x hx
    simp only [serverAddrs, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, List.mem_cons,
      List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact replicaAddrs_ok _ (getD_mem (by rw [length_replicaAddrs]; exact hkn))
    · exact replicaRpcAddrs_ok _ (getD_mem (by rw [length_replicaRpcAddrs]; exact hkn))
    · exact confAddrs_ok _ (getD_mem (by rw [length_confAddrs]; omega))

end ghost

namespace examples.swiftnet

/-- The libraries' representation choice `l` (a premise of the statement) at the start's net
protocol names `π` (which `SwiftLibs` extends): `l`'s fields with `π` in place of its own. -/
abbrev libsAt (l : SwiftNetPkgState netDistGF) (π : NetProtoGS) : SwiftNetPkgState netDistGF :=
  { toSwiftLibs := { l.toSwiftLibs with toNetProtoGS := π } }

end examples.swiftnet

end Perennial.github_com.imdea_software.swiftpaxos
