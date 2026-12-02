/-
The hraft kit's orchestrator's vocabulary (notes/dsv-hraft.md, S5g):

* the masks of remote's `Check` (`pendN_cluster`, `lintestN_cluster`);
* `drawPre K`: what the orchestrator draws with, from the start: every size's protocol ghost state
  before its receipts (`gprot.alloc_names`'s `opsAuth`, `allocPre`), the clients' state before the
  draw (`clusterPre`) and the frontier's list, empty;
* **`cluster_draw`**: with the draw's token, a credit and two receipts, the orchestrator draws `n`
  (`chosen γc n`, persistent) and closes the draw's invariant in its drawn branch, with every
  server's package of the drawn protocol (`gprot.alloc_init`, `frInv_init`, `clusterQ_linStep`); it
  keeps the drawn protocol's servers (`srvsOf`, for the admin's requests);
* `adminCtx K`: what the admin goroutine calls the servers' API with;
* `orchShare K γp`: the orchestrator's share of the start.
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.ServerShare
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.ModelDefs
public import Hraft.Proof.github_com.hashicorp.raft.gprot.Laws
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.rpctransport.WireLen
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.CodecDefs
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.Check

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.hraftnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.hashicorp.raft github_com.hashicorp.raft.gprot github_com.hashicorp.raft.proto rpctransport

attribute [local instance] GooseGlobalGS.gooseInvGS

/-! ## Masks -/

theorem pendN_cluster : (↑pendN : CoPset) ⊆ ⊤ \ clusterE := by
  unfold clusterE pendN remoteN service.frN escN; solve_ndisj

theorem lintestN_cluster : (↑EtcdGrove.lintest.lintestN : CoPset) ⊆ ⊤ \ (clusterE ∪ ↑pendN) := by
  unfold clusterE pendN remoteN service.frN escN EtcdGrove.lintest.lintestN; solve_ndisj

/-! ## The deployment's servers -/

theorem sidsUpTo_bigSepL {PROP : Type _} [BI PROP] (n : Nat) (P : SID → PROP) :
    ([∗list] i ∈ sidsUpTo n, P i) = [∗list] j ∈ List.range' 1 n, P (sidOf (W64 ((j : Nat) : Int))) := by
  unfold sidsUpTo
  rw [BigSepL.bigSepL_map, List.range'_eq_map_range, BigSepL.bigSepL_map]
  have h : ∀ x : Nat, 1 + x = x + 1 := fun x => Nat.add_comm 1 x
  simp only [h]


/-! ## The admin's requests -/

section pure
variable [GooseExts]

/-- `adminMethods()`'s methods, by kind. -/
def adminMeths : List GoString :=
  [go!"API.AddVoter", go!"API.AddNonvoter", go!"API.DemoteVoter", go!"API.RemoveServer",
    go!"API.LeadershipTransfer", go!"API.Snapshot"]

/-- The admin's request of kind `k` naming server `s` of `ns`: `s`'s ID at its address, or (a
transfer, `k = 4`) the empty ID. -/
def adminReq (ns k s : Nat) (v : AdminArgsV) : Prop :=
  1 ≤ s ∧ s ≤ ns ∧ ns ≤ hraft_dist.maxServers ∧
    (v = ⟨sidOf (W64 (s : Int)), sidOf (W64 (s : Int))⟩ ∨ (k = 4 ∧ v = ⟨[], []⟩))

theorem fStr_le (s : List w8) : (rpctransport.fStr s).length ≤ 9 + s.length :=
  Nat.le_trans (rpctransport.fld_le _ _)
    (by simp only [rpctransport.encStr, List.length_append, u64Le_length]; omega)

theorem encAdminArgs_length (v : AdminArgsV) (h1 : v.id.length ≤ 1000)
    (h2 : v.addr.length ≤ 1000) : (encAdminArgs v).length ≤ net.rpc.maxFrameN := by
  have hF := rpctransport.maxFrameN_eq
  have := fStr_le v.id
  have := fStr_le v.addr
  unfold encAdminArgs rpctransport.tagged rpctransport.encStr rpctransport.strct
  simp only [List.flatten_cons, List.flatten_nil, List.length_append, List.length_cons,
    List.length_nil, u64Le_length, List.append_nil]
  omega

theorem adminReq_length (ns k s : Nat) (v : AdminArgsV) (h : adminReq ns k s v) :
    (encAdminArgs v).length ≤ net.rpc.maxFrameN := by
  obtain ⟨h1, h6, -, hv⟩ := h
  have hl : (sidOf (W64 (s : Int))).length ≤ 21 := sidOf_length_le _
  rcases hv with rfl | ⟨-, rfl⟩
  · exact encAdminArgs_length _ (by show (sidOf _).length ≤ 1000; omega)
      (by show (sidOf _).length ≤ 1000; omega)
  · exact encAdminArgs_length _ (by simp) (by simp)

theorem adminMeths_len (sm : GoString) (h : sm ∈ adminMeths) :
    sm.length + 16 ≤ net.rpc.maxFrameN := by
  rw [rpctransport.maxFrameN_eq]
  simp only [adminMeths, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]

/-- One size's protocol before its receipts (`gprot.alloc_names`'s). -/
def drawPre1 (K : HCluster GF) (m : Nat) : IProp GF := iprop(opsAuth (K.γs m) ∅ ∗ allocPre (K.γs m))

/-- **What the orchestrator draws with**: every size's protocol before its receipts, the clients'
state before the draw, the frontier's list (empty). -/
def drawPre (K : HCluster GF) : IProp GF :=
  iprop(([∗list] m ∈ List.range' 1 K.D.ns, drawPre1 K m) ∗ clusterPre K.g ∗
    monoListAuthOwn (A := proto.Entry) K.fr 1 [])

/-- The drawn protocol's servers. -/
def srvsOf (K : HCluster GF) (n : Nat) : IProp GF :=
  iprop([∗list] j ∈ List.range' 1 K.D.ns, isSrv (K.γs n) (sidOf (W64 ((j : Nat) : Int))))

instance srvsOf_persistent (K : HCluster GF) (n : Nat) : Persistent (srvsOf K n) := by
  unfold srvsOf; infer_instance

/-- **What the admin goroutine calls the servers' API with**: the world's services and the server
addresses, the draw and the drawn protocol's servers. -/
def adminCtx (K : HCluster GF) : IProp GF :=
  iprop(⌜clusterSS K ∧ γsOk K⌝ ∗ ([∗list] a ∈ K.D.srvA, net.rpc.rpcAddr (Gg := hG.goose_globalGS) K.W a) ∗
    ∃ n : Nat, ⌜N0Ok K.D.ns n⌝ ∗ chosen K.γc n ∗ srvsOf K n)

instance adminCtx_persistent (K : HCluster GF) : Persistent (adminCtx K) := by
  unfold adminCtx; infer_instance

/-- (#68 H2b, helper sv) **What a transfer-and-status admin knows**: the servers' API (`clusterAPI`), the
server addresses, the draw and the drawn protocol's servers; no `γsOk` (a leadership transfer and a status
call ask no membership change, so the drawn protocol's configuration may be fixed). -/
def adminCtxT (K : HCluster GF) : IProp GF :=
  iprop(⌜clusterAPI K⌝ ∗ ([∗list] a ∈ K.D.srvA, net.rpc.rpcAddr (Gg := hG.goose_globalGS) K.W a) ∗
    ∃ n : Nat, ⌜N0Ok K.D.ns n⌝ ∗ chosen K.γc n ∗ srvsOf K n)

instance adminCtxT_persistent (K : HCluster GF) : Persistent (adminCtxT K) := by
  unfold adminCtxT; infer_instance

/-- The kit's admin knows what a transfer-and-status admin does. -/
theorem adminCtx_T (K : HCluster GF) : adminCtx K ⊢ adminCtxT K := by
  unfold adminCtx adminCtxT
  iintro ⟨%Hss, #Hra, %n, %hn, #Hc, #Hs⟩
  iframe Hra
  isplitr; · ipureintro; exact clusterSS_api K Hss.1
  iexists n
  iframe Hc Hs
  ipureintro; exact hn

theorem bundles_split (ns : Nat) (γ : GNames) (hs : γ.srvs = sidsUpTo ns) :
    ([∗list] i ∈ γ.srvs, srvBundle (GF := GF) γ i) ⊢
      ([∗list] j ∈ List.range' 1 ns, srvBundle γ (sidOf (W64 ((j : Nat) : Int)))) ∗
      [∗list] j ∈ List.range' 1 ns, isSrv γ (sidOf (W64 ((j : Nat) : Int))) := by
  rw [hs, sidsUpTo_bigSepL]
  iintro H
  iapply BigSepL.bigSepL_sep_eqv.1
  iapply BigSepL.bigSepL_mono (fun _ => ?_) $$ H
  unfold srvBundle
  iintro ⟨#Hv, H⟩
  isplitl
  · iframe Hv H
  · iexact Hv

/-- The first configuration's voters are a valid configuration over the deployment's servers. -/
theorem cfgValid_boot (ns n : Nat) (hn : N0Ok ns n) (hns : ns < 2 ^ 32) :
    cfgValid (sidsUpTo ns) (cfgDec (sidsUpTo ns) (encodeServers (bootSrvs n))) := by
  have hn6 : 1 ≤ n ∧ n ≤ ns := hn
  rw [cfgDec_encode _ _ (srvsOkIn_bootSrvs ns n hn6 hns), srvVoters_bootSrvs]
  refine ⟨?_, sidsUpTo_nodup n (by omega), ?_⟩
  · unfold sidsUpTo
    have : n ≠ 0 := by omega
    simp [this]
  · intro j hj
    unfold sidsUpTo at hj
    simp only [List.mem_map, List.mem_range] at hj
    obtain ⟨k, hk, rfl⟩ := hj
    exact sidOf_mem_sidsUpTo (k + 1) ns ⟨by omega, by omega⟩

/-- (#68 H2b, hook R9) A server's share with its image's quarter and the kit's invariant. -/
theorem srvBundle_of (γ : GNames) (i : SID) :
    (imgQ (GF := GF) γ i (img0 γ.cv γ.g i) ∗ inv (nroot .@ "hraftimg") iprop(∃ m : Img, imgQ γ i m)) ∗
      (isSrv γ i ∗ srvOwn γ i (initSrv γ.cv γ.g i) ∗ durView γ i (1 : Qp).half 0 ∗
        termCouple γ i (initSrv γ.cv γ.g i).term ∗ logCouple γ i (initSrv γ.cv γ.g i).log ∗ cidxCouple γ i 0) ⊢
      srvBundle γ i := by
  unfold srvBundle
  iintro ⟨⟨H7, H8⟩, H1, H2, H3, H4, H5, H6⟩
  iframe

/-- **The draw**: with the draw's token, the protocols before their receipts, two receipts and a
credit, the orchestrator draws `n` for good and hands every server its package of the drawn
protocol (the draw's invariant's drawn branch); it keeps the drawn protocol's servers. -/
theorem cluster_draw [hRB : ReceiptBoundLe GF (2 ^ 62)] (K : HCluster GF) (n : Nat) (hn : N0Ok K.D.ns n)
    (hγ : γsOk K) :
    £ 1 ∗ drawInv K ∗ drawTok K ∗ drawPre K ∗ ⧗ 2 ⊢ |={⊤}=> chosen K.γc n ∗ srvsOf K n := by
  iintro ⟨Hlc, #Hinv, Htok, Hpre, Hr⟩
  obtain ⟨hs, hg, hcv, hfx⟩ := hγ n hn
  unfold drawPre
  icases Hpre with ⟨Hds, Hkp, Hfr⟩
  ihave ⟨Hd, -⟩ := (BigSepL.bigSepL_lookup_acc (range'_get K.D.ns n hn)).1 $$ Hds
  unfold drawPre1
  icases Hd with ⟨Hops, Hap⟩
  have hns : K.D.ns ≤ 255 := K.hD.ns_le
  have hnd : (K.γs n).srvs.Nodup := by rw [hs]; exact sidsUpTo_nodup _ (by omega)
  have hne : ∀ j ∈ (K.γs n).srvs, j ≠ [] := by rw [hs]; exact sidsUpTo_ne_nil _
  have hg1 : (K.γs n).g.term = 1 := by rw [hg]; rfl
  have hgk : (K.γs n).g.kind = kConfig := by rw [hg]; rfl
  have hcvv : cfgValid (K.γs n).srvs ((K.γs n).cv (K.γs n).g.data) := by
    rw [hs, hcv, hg]; exact cfgValid_boot K.D.ns n hn (by omega)
  imod alloc_init (K.γs n) ⊤ hnd hne hg1 hgk hcvv (fun h => by rw [hfx] at h; cases h) $$ [Hap Hr] with ⟨#HI, Hsrvs, Himgs⟩
  · iframe Hap Hr
  imod imgInvs_alloc (K.γs n) ⊤ (K.γs n).srvs $$ Himgs with Himgs
  ihave Hsrvs := BigSepL.bigSepL_sep_eqv.2 $$ [Hsrvs Himgs]
  · iframe
  imod frInv_init (K.γs n) K.g K.fr $$ [HI Hops Hkp Hfr] with #Hfi0
  · iframe HI Hops Hkp Hfr
  ihave #Hfi : service.frInv (K.γs n) (K.fcs n) $$ [Hfi0]
  · unfold HCluster.fcs; iexact Hfi0
  ihave #Hls0 := clusterQ_linStep (K.γs n) K.g K.fr
  ihave #Hls : service.linStep (K.γs n) (K.fcs n) $$ [Hls0]
  · unfold HCluster.fcs; iexact Hls0
  ihave ⟨Hb, #Hsv⟩ := bundles_split K.D.ns (K.γs n) hs $$ [Hsrvs]
  · iapply (BigSepL.bigSepL_mono (l := (K.γs n).srvs) (Φ := fun _ i => iprop((imgQ (K.γs n) i (img0 (K.γs n).cv (K.γs n).g i) ∗
          inv (nroot .@ "hraftimg") iprop(∃ m : Img, imgQ (K.γs n) i m)) ∗ (isSrv (K.γs n) i ∗
        srvOwn (K.γs n) i (initSrv (K.γs n).cv (K.γs n).g i) ∗ durView (K.γs n) i (1 : Qp).half 0 ∗
        termCouple (K.γs n) i (initSrv (K.γs n).cv (K.γs n).g i).term ∗
        logCouple (K.γs n) i (initSrv (K.γs n).cv (K.γs n).g i).log ∗ cidxCouple (K.γs n) i 0)))
      (Ψ := fun _ i => srvBundle (K.γs n) i) (fun {_ i} _ => srvBundle_of (K.γs n) i))
    iexact Hsrvs
  unfold drawInv
  iinv Hinv with ⟨%m, >Ha, Hcase⟩ Hclose
  imod lc_fupd_elim_later $$ Hlc Hcase with Hcase
  icases Hcase with (%Hm | ⟨%n', %Hm, Hd, -, -⟩)
  rotate_left
  · unfold drawTok
    ihave %hv := ghostMapElem_valid_2 _ _ _ _ _ _ $$ Hd Htok
    exfalso
    have := DFrac.valid_op_own hv.1
    simp at this
  subst Hm
  imod ghost_map_insert_persist (GF := GF) (K := Nat) (V := Nat) 0 n (by simp) $$ Ha with ⟨Ha, #Hc⟩
  imod Hclose $$ [Ha Htok Hb] with -
  · inext
    iexists _
    iframe Ha
    iright
    iexists n
    isplitr; · ipureintro; rfl
    iframe Htok Hfi
    iapply (BigSepL.bigSepL_impl (Φ := fun _ j => srvBundle (K.γs n) (sidOf (W64 ((j : Nat) : Int))))) $$ Hb
    imodintro
    iintro %k %j %hk Hj
    ileft
    unfold srvPkg
    iframe HI Hj Hfi Hls
  imodintro
  isplitr
  · unfold chosen; iexact Hc
  · unfold srvsOf; iexact Hsv


/-- What the admin's calls get back: an `AdminReply`'s encoding, when successful. -/
def adminAns : List w8 → GoString → IProp GF :=
  fun rep msg => iprop(⌜msg = [] → ∃ r : AdminReplyV, rep = encAdminReply r⌝)

/-- What a `Status` call gets back: a `StatusReply`'s encoding, when successful. -/
def statusAns : List w8 → GoString → IProp GF :=
  fun rep msg => iprop(⌜msg = [] → ∃ r : StatusReplyV, rep = encStatusReply r⌝)

theorem answers_admin :
    ⊢ answers (fun rep => iprop(∃ r : AdminReplyV, ⌜rep = encAdminReply r⌝))
      (adminAns (GF := GF)) := by
  unfold answers adminAns
  isplitl
  · iintro %rep ⟨%r, %h⟩; ipureintro; intro _; exact ⟨r, h⟩
  · iintro %msg %hmsg; ipureintro; intro h; exact absurd h hmsg

/-- **The admin's request's deposit** at the servers' API (`apiSvcK`), from what the admin knows. -/
theorem admin_dep (K : HCluster GF) (k s : Nat) (hk : k < 6) (v : AdminArgsV)
    (hv : adminReq K.D.ns k s v) :
    adminCtx K ⊢ ∃ M : GoString, ⌜net.rpc.splitSM (adminMeths.getD k go!"") = some (go!"API", M)⌝ ∗
      apiSvcK K M (encAdminArgs v) adminAns := by
  iintro #Hc
  unfold adminCtx
  icases Hc with ⟨%Hss, -, %n, %hn, #Hch, #Hsv⟩
  obtain ⟨hs1, hs6, hns, hv'⟩ := hv
  have hns' : K.D.ns ≤ 255 := hns
  obtain ⟨hsr, -, -, hfx⟩ := Hss.2 n hn
  have hmem : sidOf (W64 (s : Int)) ∈ (K.γs n).srvs := by
    rw [hsr]; exact sidOf_mem_sidsUpTo s _ ⟨hs1, hs6⟩
  have hlen : (K.γs n).srvs.length < 2 ^ 32 := by rw [hsr, sidsUpTo_length]; omega
  have hsl : (sidOf (W64 (s : Int))).length < 2 ^ 63 := by
    have := sidOf_length_le (W64 (s : Int)); omega
  have hne := sidOf_ne_nil (W64 (s : Int))
  have hsv : v = ⟨sidOf (W64 (s : Int)), sidOf (W64 (s : Int))⟩ → addReqW (K.γs n) v ∧ srvReqW (K.γs n) v := by
    rintro rfl; exact ⟨⟨hmem, rfl, ⟨hne, hsl, hlen⟩, hfx⟩, ⟨hmem, ⟨hne, hsl, hlen⟩, hfx⟩⟩
  ihave #Hisrv : isSrv (K.γs n) (sidOf (W64 (s : Int))) $$ []
  · unfold srvsOf
    iapply (BigSepL.bigSepL_lookup (Φ := fun _ (j : Nat) => isSrv (K.γs n) (sidOf (W64 ((j : Nat) : Int))))
      (range'_get K.D.ns s ⟨hs1, hs6⟩)) $$ Hsv
  have hargs : ∀ M : GoString, M ∈ [go!"AddNonvoter", go!"AddVoter", go!"DemoteVoter",
      go!"LeadershipTransfer", go!"RemoveServer", go!"Snapshot", go!"Status"] →
      apiArgsOk M (encAdminArgs v) := by
    intro M hM
    refine ⟨fun h => ?_, fun h => ?_, fun _ => ⟨v, rfl⟩⟩ <;> (subst h; simp at hM)
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl
  · have hv1 := hsv (by rcases hv' with h | ⟨h, _⟩; exact h; omega)
    iexists go!"AddVoter"
    isplitr; · ipureintro; decide
    unfold apiSvcK svcKE
    isplitr; · ipureintro; exact hargs _ (by simp)
    iintro %m #Hm
    ihave %He := chosen_agree K.γc n m $$ [Hch Hm]
    · iframe Hch Hm
    subst He
    imodintro
    unfold apiSvc
    dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
    unfold adminDep
    iexists v
    isplitr; · ipureintro; rfl
    isplitr; · ipureintro; exact hv1.1
    iapply answers_admin
  · have hv1 := hsv (by rcases hv' with h | ⟨h, _⟩; exact h; omega)
    iexists go!"AddNonvoter"
    isplitr; · ipureintro; decide
    unfold apiSvcK svcKE
    isplitr; · ipureintro; exact hargs _ (by simp)
    iintro %m #Hm
    ihave %He := chosen_agree K.γc n m $$ [Hch Hm]
    · iframe Hch Hm
    subst He
    imodintro
    unfold apiSvc
    dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    unfold adminDep
    iexists v
    isplitr; · ipureintro; rfl
    isplitr; · ipureintro; exact hv1.1
    iapply answers_admin
  · have hv1 := hsv (by rcases hv' with h | ⟨h, _⟩; exact h; omega)
    iexists go!"DemoteVoter"
    isplitr; · ipureintro; decide
    unfold apiSvcK svcKE
    isplitr; · ipureintro; exact hargs _ (by simp)
    iintro %m #Hm
    ihave %He := chosen_agree K.γc n m $$ [Hch Hm]
    · iframe Hch Hm
    subst He
    imodintro
    unfold apiSvc
    dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    unfold adminDep
    iexists v
    isplitr; · ipureintro; rfl
    isplitr; · ipureintro; exact hv1.2
    iapply answers_admin
  · have hv1 := hsv (by rcases hv' with h | ⟨h, _⟩; exact h; omega)
    iexists go!"RemoveServer"
    isplitr; · ipureintro; decide
    unfold apiSvcK svcKE
    isplitr; · ipureintro; exact hargs _ (by simp)
    iintro %m #Hm
    ihave %He := chosen_agree K.γc n m $$ [Hch Hm]
    · iframe Hch Hm
    subst He
    imodintro
    unfold apiSvc
    dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_pos rfl]
    unfold adminDep
    iexists v
    isplitr; · ipureintro; rfl
    isplitr; · ipureintro; exact hv1.2
    iapply answers_admin
  · iexists go!"LeadershipTransfer"
    isplitr; · ipureintro; decide
    unfold apiSvcK svcKE
    isplitr; · ipureintro; exact hargs _ (by simp)
    iintro %m #Hm
    ihave %He := chosen_agree K.γc n m $$ [Hch Hm]
    · iframe Hch Hm
    subst He
    imodintro
    unfold apiSvc
    dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_pos rfl]
    unfold adminDep
    iexists v
    isplitr; · ipureintro; rfl
    isplitr
    · unfold transferReqW
      rcases hv' with rfl | ⟨-, rfl⟩
      · iright; iframe Hisrv; ipureintro; rfl
      · ileft; ipureintro; rfl
    iapply answers_admin
  · iexists go!"Snapshot"
    isplitr; · ipureintro; decide
    unfold apiSvcK svcKE
    isplitr; · ipureintro; exact hargs _ (by simp)
    iintro %m #Hm
    ihave %He := chosen_agree K.γc n m $$ [Hch Hm]
    · iframe Hch Hm
    subst He
    imodintro
    unfold apiSvc
    dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    unfold adminDep
    iexists v
    isplitr; · ipureintro; rfl
    isplitr; · itrivial
    iapply answers_admin

/-- (#68 H2b, helper sv) **A leadership transfer's deposit** at the servers' API (`admin_dep`'s kind 4),
from what a transfer-and-status admin knows (no `γsOk`). -/
theorem admin_depT (K : HCluster GF) (s : Nat) (v : AdminArgsV) (hv : adminReq K.D.ns 4 s v) :
    adminCtxT K ⊢ ∃ M : GoString, ⌜net.rpc.splitSM (adminMeths.getD 4 go!"") = some (go!"API", M)⌝ ∗
      apiSvcK K M (encAdminArgs v) adminAns := by
  iintro #Hc
  unfold adminCtxT
  icases Hc with ⟨-, -, %n, %hn, #Hch, #Hsv⟩
  obtain ⟨hs1, hs6, -, hv'⟩ := hv
  ihave #Hisrv : isSrv (K.γs n) (sidOf (W64 (s : Int))) $$ []
  · unfold srvsOf
    iapply (BigSepL.bigSepL_lookup (Φ := fun _ (j : Nat) => isSrv (K.γs n) (sidOf (W64 ((j : Nat) : Int))))
      (range'_get K.D.ns s ⟨hs1, hs6⟩)) $$ Hsv
  iexists go!"LeadershipTransfer"
  isplitr; · ipureintro; decide
  unfold apiSvcK svcKE
  isplitr
  · ipureintro
    refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨v, rfl⟩⟩
  iintro %m #Hm
  ihave %He := chosen_agree K.γc n m $$ [Hch Hm]
  · iframe Hch Hm
  subst He
  imodintro
  unfold apiSvc
  dsimp only
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_pos rfl]
  unfold adminDep
  iexists v
  isplitr; · ipureintro; rfl
  isplitr
  · unfold transferReqW
    rcases hv' with rfl | ⟨-, rfl⟩
    · iright; iframe Hisrv; ipureintro; rfl
    · ileft; ipureintro; rfl
  iapply answers_admin

/-- **A `Status` request's deposit** at the servers' API. -/
theorem status_dep (K : HCluster GF) :
    adminCtxT K ⊢ apiSvcK K go!"Status" (encAdminArgs ⟨[], []⟩) statusAns := by
  iintro #Hc
  unfold adminCtxT
  icases Hc with ⟨-, -, %n, %hn, #Hch, -⟩
  unfold apiSvcK svcKE
  isplitr
  · ipureintro
    refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨_, rfl⟩⟩
  iintro %m #Hm
  imodintro
  unfold apiSvc
  dsimp only
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  iexists ⟨[], []⟩
  isplitr; · ipureintro; rfl
  unfold answers statusAns
  isplitl
  · iintro %rep ⟨%r, %h⟩; ipureintro; intro _; exact ⟨r, h⟩
  · iintro %msg %hmsg; ipureintro; intro h; exact absurd h hmsg

/-- The client addresses' call budgets (remote's `Check`: `MaxOps` operations, `readTries` calls
each). -/
def orchBud : Nat := 3 * 2 ^ 20

/-- **The orchestrator's share of the start**: the configuration addresses' protocols, the world's
services and server addresses, the draw's invariant, token and what it draws with, and remote's:
the client machines' addresses serving the far side's store `regR K.g.st`, the slot map, the
pending library's invariant and state, the client addresses' call units. -/
def orchShare [ρ : RemoteGS] (K : HCluster GF) (γp : PendNames) : IProp GF :=
  iprop(confProtos K.γc K.D ∗ ([∗list] a ∈ K.D.srvA, net.rpc.rpcAddr (Gg := hG.goose_globalGS) K.W a) ∗
    ⌜clusterSS K ∧ γsOk K⌝ ∗ drawInv K ∗ drawTok K ∗ drawPre K ∗
    ([∗list] a ∈ K.D.clients, remoteAddr (Gg := hG.goose_globalGS) (regR K.g.st) a) ∗
    mapCtx (Gg := hG.goose_globalGS) (I := HIn) ∗
    pendCtx (Gg := hG.goose_globalGS) (regR K.g.st) (regS (GF := GF)) γp ∗
    pendLib (Gg := hG.goose_globalGS) (regS (GF := GF)) γp (regS (GF := GF)).M.init ∗
    [∗list] a ∈ K.D.clients, budUnits (Gg := hG.goose_globalGS) a orchBud)

end defs

end github_com.hashicorp.raft.examples.hraftnet
end Perennial
