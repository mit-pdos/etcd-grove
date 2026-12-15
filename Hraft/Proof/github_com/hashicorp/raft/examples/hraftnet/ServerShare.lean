/-
The hraft kit's server machines' share of the deployment (notes/dsv-hraft.md, S5d; coordinator-E, #48
7233410712: the protocol per first-configuration size, the orchestrator's draw).

* `HCluster GF`: the deployment `D` (well formed: `hD`) and its ghost names: the draw `γc` (`Choice.lean`),
  raft's protocol `γs n` per size `n` (1 to `D.ns`), the kit's clients' ghost names `g` and the FSMs' frontier's `fr` (one of each:
  only the drawn protocol gets its frontier, `frInv_init`), the rpc world `W`, and the servers' share
  tokens `sh`. The FSMs' context of the size `n` is `fcs n` (`clusterFC`).
* `clusterSS K`: the world's service specs at the servers' addresses: `RaftRPC` is the drawn protocol's
  `raftSvc` of the address's raft server (wrapped, `svcK`), `API` the drawn protocol's `apiSvc`
  (wrapped so a caller that does not know the draw can call: `svcKE`, coordinator-E's (e1)); nothing
  else.
* `srvPkg K n j`: what server `j` runs raft with in the protocol of size `n`: the protocol's
  invariant and `j`'s share of it (`gprot.alloc_init`'s), the frontier's invariant and its clients'
  law.
* `drawInv K`: the draw, once (`chosen γc n`), with the drawn protocol's frontier invariant (for
  the clients, who learn the draw in a server's answer, `draw_frInv`) and every server's package of
  the drawn protocol, until the server takes it (its `shareTok`).
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.ConfDefs
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.ApiSvc
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Trans
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.ServerDefs
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.service.FsmDefs
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.KitQ

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.hraftnet

open github_com.hashicorp.raft github_com.hashicorp.raft.gprot github_com.hashicorp.raft.proto
open rpctransport service

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- The deployment and its ghost names, for the server machines. -/
structure HCluster (GF : BundledGFunctors) where
  D : hraft_dist.Deployment
  hD : D.WF
  γc : GName
  γs : Nat → GNames
  g : KG
  fr : GName
  W : net.rpc.RpcWorld GF
  sh : GName
  /-- (#68 H2b, helper rf) Every protocol's clients' predicate on commands (`GNames.cp`) holds of the
  commands the kit's clients submit, at most 1000 bytes (`Sys.try`'s premise: Go's `command(c, seq, x)`,
  a byte, an 8-byte id and an 8-byte value): `True` for the kit's own protocols (`alloc_names`' default). -/
  cpLe : ∀ n d, d.length ≤ 1000 → (γs n).cp d

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]

/-- The FSMs' context of the protocol of size `n`: the frontier `fr`, the kit's clients' state. -/
def HCluster.fcs (K : HCluster GF) (n : Nat) : FCtx GF := clusterFC (K.γs n) K.g K.fr

/-- The API's methods' argument bytes are encodings of their argument structs. -/
def apiArgsOk (M : GoString) (bs : List w8) : Prop :=
  (M = go!"Apply" → ∃ v, bs = encApplyArgs v) ∧ (M = go!"Read" → ∃ v, bs = encReadArgs v) ∧
  (M ∈ [go!"AddNonvoter", go!"AddVoter", go!"DemoteVoter", go!"LeadershipTransfer",
      go!"RemoveServer", go!"Snapshot", go!"Status"] → ∃ v, bs = encAdminArgs v)

/-- The API's service spec at the servers' addresses (`svcKE`: the drawn protocol's `apiSvc`). -/
def apiSvcK (K : HCluster GF) : net.rpc.MethodSpec GF :=
  svcKE K.γc apiArgsOk (fun n => apiSvc (K.γs n) (K.fcs n))

/-- The transport's service spec at server `j`'s address (`svcK`: the drawn protocol's `raftSvc`
of `j`'s raft address). -/
def raftSvcK (K : HCluster GF) (j : Nat) : net.rpc.MethodSpec GF :=
  svcK K.γc (fun n => raftSvc (K.γs n) (snapP (K.γs n) (K.fcs n)) (github_com.hashicorp.raft.raftAnn github_com.hashicorp.raft.RaftHooks.trivial) (sidOf (W64 (j : Int))))

/-- **The world's services at the servers' addresses** (`K.D.srvA[j-1]` is server `j`'s):
`RaftRPC` and `API`, nothing else; raw net/rpc (no handshake). -/
def clusterSS (K : HCluster GF) : Prop :=
  ∀ (j : Nat) (svc : GoString), 1 ≤ j → j ≤ K.D.ns →
    K.W.SS (K.D.srvA.getD (j - 1) go!"") svc =
      (if svc = rpctransport.svcName then some (raftSvcK K j)
       else if svc = go!"API" then some (apiSvcK K) else none)

/-- (#68 H2b, helper sv) **The `API` half of `clusterSS`**: the servers' addresses serve the drawn protocol's
API (`apiSvcK`). It is all the clients and the admin use of the world's services, so a deployment whose
servers serve another `RaftRPC` (the traced deployment's, with the tracer's annotations) gives it too. -/
def clusterAPI (K : HCluster GF) : Prop :=
  ∀ (j : Nat), 1 ≤ j → j ≤ K.D.ns → K.W.SS (K.D.srvA.getD (j - 1) go!"") go!"API" = some (apiSvcK K)

theorem clusterSS_api (K : HCluster GF) (h : clusterSS K) : clusterAPI K := by
  intro j h1 h2
  rw [h j go!"API" h1 h2, if_neg (by decide), if_pos rfl]

/-- The protocol of size `n`: the deployment's servers, the first configuration `bootSrvs n`, configuration
changes allowed (`cfgFixed = false`: the kit's admin changes membership). -/
def γsOk (K : HCluster GF) : Prop :=
  ∀ n, N0Ok K.D.ns n → (K.γs n).srvs = sidsUpTo K.D.ns ∧ (K.γs n).g = genesisOf (bootSrvs n) ∧
    (K.γs n).cv = cfgDec (sidsUpTo K.D.ns) ∧ (K.γs n).cfgFixed = false

/-- (#68 H2b, hook R9) **The kit's image invariants**: of each server's two quarters, the kit's goes in an
invariant of its own. -/
theorem imgInvs_alloc (γ : GNames) (E : CoPset) (L : List SID) :
    ([∗list] i ∈ L, imgQ (GF := GF) γ i (img0 γ.cv γ.g i) ∗ imgQ γ i (img0 γ.cv γ.g i)) ⊢ |={E}=>
      [∗list] i ∈ L, imgQ γ i (img0 γ.cv γ.g i) ∗ inv (nroot .@ "hraftimg") iprop(∃ m : Img, imgQ γ i m) := by
  induction L with
  | nil => iintro -; imodintro; iapply BigSepL.bigSepL_nil.2; itrivial
  | cons a l ih =>
    iintro H
    ihave ⟨⟨Hq1, Hq2⟩, H⟩ := BigSepL.bigSepL_cons.1 $$ H
    imod inv_alloc (nroot .@ "hraftimg") E iprop(∃ m : Img, imgQ γ a m) $$ [Hq2] with #Hinv
    · inext; iexists _; iexact Hq2
    imod ih $$ H with H
    imodintro
    iapply BigSepL.bigSepL_cons.2
    iframe; iframe #

/-- Server `j`'s share of the protocol `γ` (`gprot.alloc_init`'s; #68 H2b, hook R9: raft's quarter of its image,
and the kit's quarter in an invariant of its own, `imgLaw_inv`, `imgFree_inv`). -/
def srvBundle (γ : GNames) (i : SID) : IProp GF :=
  iprop(isSrv γ i ∗ srvOwn γ i (initSrv γ.cv γ.g i) ∗ durView γ i (1 : Qp).half 0 ∗
    termCouple γ i (initSrv γ.cv γ.g i).term ∗ logCouple γ i (initSrv γ.cv γ.g i).log ∗
    cidxCouple γ i 0 ∗ imgQ γ i (img0 γ.cv γ.g i) ∗ inv (nroot .@ "hraftimg") iprop(∃ m : Img, imgQ γ i m))

/-- What server `j` runs raft with in the protocol of size `n`. -/
def srvPkg (K : HCluster GF) (n j : Nat) : IProp GF :=
  iprop(Inv (K.γs n) ∗ srvBundle (K.γs n) (sidOf (W64 (j : Int))) ∗ frInv (K.γs n) (K.fcs n) ∗
    linStep (K.γs n) (K.fcs n))

/-- Server `j`'s right to take its package (exclusive; the start gives it to server `j`). -/
def shareTok (K : HCluster GF) (j : Nat) : IProp GF := ghostMapElem (K := Nat) (V := Unit) K.sh j (DFrac.own 1) ()

/-- The orchestrator's right to draw (exclusive; the start gives it to the orchestrator). -/
def drawTok (K : HCluster GF) : IProp GF := ghostMapElem (K := Nat) (V := Unit) K.sh 0 (DFrac.own 1) ()

def drawN : Namespace := nroot.@"hraft.draw"

/-- **The draw's invariant**: no draw yet, or the draw `n` (for good) with the orchestrator's token
and, per server, its package or its token (it took the package). -/
def drawInv (K : HCluster GF) : IProp GF :=
  inv drawN iprop(∃ m : GMap Nat Nat, ghostMapAuth K.γc 1 m ∗
    (⌜m = ∅⌝ ∨ ∃ n : Nat, ⌜m = (∅ : GMap Nat Nat).insert 0 n⌝ ∗ drawTok K ∗
      frInv (K.γs n) (K.fcs n) ∗ [∗list] j ∈ List.range' 1 K.D.ns, (srvPkg K n j ∨ shareTok K j)))

instance drawInv_persistent (K : HCluster GF) : Persistent (drawInv K) := by
  unfold drawInv; infer_instance

/-- **Server `j`'s share of the deployment**: the configuration addresses' protocols, the world's
addresses and services, the draw's invariant and `j`'s token. -/
def srvShare (K : HCluster GF) (j : Nat) : IProp GF :=
  iprop(confProtos K.γc K.D ∗ ([∗list] a ∈ K.D.srvA, net.rpc.rpcAddr (Gg := hG.goose_globalGS) K.W a) ∗
    net.rpc.rpcLisP (Gg := hG.goose_globalGS) K.W (K.D.srvA.getD (j - 1) go!"") [] [] ∗
    ⌜clusterSS K ∧ γsOk K⌝ ∗ drawInv K ∗ shareTok K j)


/-- What net/rpc's first initialization leaves on a server machine: the codec unregistered
(`Register`'s premise), the server's package variables, `log`'s initialization (`Accept`'s). -/
def srvBoot : IProp GF :=
  iprop((∃ γm, sync.isMutex γm (globalAddr net.rpc.codecMu) (net.rpc.codecInv (GF := GF))) ∗ net.rpc.codecUnset ∗
    net.rpc.srvEnv ∗ isPkgInit (PROP := IProp GF) pkg_id.log)


/-! ## The world's specs accept the server's error answers (`errOk`, `Server.Accept`'s `srvServes`) -/

theorem answers_err (ok : List w8 → IProp GF) (Φ : List w8 → GoString → IProp GF) (msg : GoString)
    (h : msg ≠ []) : answers ok Φ ⊢ Φ [] msg := by
  unfold answers
  iintro ⟨-, H⟩
  iapply H $$ %msg
  ipureintro; exact h

theorem raftSvc_errOk (γ : GNames) (snapP : Nat → List w8 → IProp GF) (wan : github_com.hashicorp.raft.proto.SID → github_com.hashicorp.raft.ChanAnn GF) (j : SID) :
    ⊢ net.rpc.errOk (raftSvc (GF := GF) γ snapP wan j) := by
  unfold net.rpc.errOk
  iintro !> %m %args %Φ %msg %Hmsg HS
  have hne := net.rpc.srvErrMsg_ne msg Hmsg
  unfold raftSvc
  by_cases h1 : m = go!"AppendEntries"
  · rw [if_pos h1]
    icases HS with ⟨%v, %snd, %T, %prev, %pt, %ents, %lci, %ss, -, -, -, HA⟩
    imodintro; iapply answers_err _ _ msg hne $$ HA
  rw [if_neg h1]
  by_cases h2 : m = go!"RequestVote"
  · rw [if_pos h2]
    icases HS with ⟨%v, %c, %T, %li, %lt, -, -, -, HA⟩
    imodintro; iapply answers_err _ _ msg hne $$ HA
  rw [if_neg h2]
  by_cases h3 : m = go!"RequestPreVote"
  · rw [if_pos h3]
    icases HS with ⟨%v, %c, %T, %li, %lt, %e, -, -, HA⟩
    imodintro; iapply answers_err _ _ msg hne $$ HA
  rw [if_neg h3]
  by_cases h4 : m = go!"InstallSnapshot"
  · rw [if_pos h4]
    icases HS with ⟨%v, %snd, %T, %s, %st, -, -, -, HA⟩
    imodintro; iapply answers_err _ _ msg hne $$ HA
  rw [if_neg h4]
  by_cases h5 : m = go!"TimeoutNow"
  · rw [if_pos h5]
    icases HS with ⟨%h, %c, -, -, HA⟩
    imodintro; iapply answers_err _ _ msg hne $$ HA
  rw [if_neg h5]
  icases HS with %HF
  exact HF.elim

theorem adminDep_err (W : AdminArgsV → IProp GF) (bs : List w8) (Φ : List w8 → GoString → IProp GF)
    (msg : GoString) (h : msg ≠ []) : adminDep W bs Φ ⊢ Φ [] msg := by
  unfold adminDep
  iintro ⟨%v, -, -, HA⟩
  iapply answers_err _ _ msg h $$ HA

theorem apiSvc_errOk (γ : GNames) (fc : FCtx GF) : ⊢ net.rpc.errOk (apiSvc (GF := GF) γ fc) := by
  unfold net.rpc.errOk
  iintro !> %m %args %Φ %msg %Hmsg HS
  have hne := net.rpc.srvErrMsg_ne msg Hmsg
  unfold apiSvc
  by_cases g0 : m = go!"Apply"
  · rw [if_pos g0]
    icases HS with ⟨%v, %n, -, -, HA⟩
    imodintro; iapply answers_err _ _ msg hne $$ HA
  rw [if_neg g0]
  by_cases g1 : m = go!"Read"
  · rw [if_pos g1]
    icases HS with ⟨%v, %n0, %sc, %Ψ, -, -, -, -, HA⟩
    imodintro; iapply answers_err _ _ msg hne $$ HA
  rw [if_neg g1]
  by_cases g2 : m = go!"AddVoter"
  · rw [if_pos g2]
    imodintro; iapply adminDep_err _ _ _ msg hne $$ HS
  rw [if_neg g2]
  by_cases g3 : m = go!"AddNonvoter"
  · rw [if_pos g3]
    imodintro; iapply adminDep_err _ _ _ msg hne $$ HS
  rw [if_neg g3]
  by_cases g4 : m = go!"DemoteVoter"
  · rw [if_pos g4]
    imodintro; iapply adminDep_err _ _ _ msg hne $$ HS
  rw [if_neg g4]
  by_cases g5 : m = go!"RemoveServer"
  · rw [if_pos g5]
    imodintro; iapply adminDep_err _ _ _ msg hne $$ HS
  rw [if_neg g5]
  by_cases g6 : m = go!"LeadershipTransfer"
  · rw [if_pos g6]
    imodintro; iapply adminDep_err _ _ _ msg hne $$ HS
  rw [if_neg g6]
  by_cases g7 : m = go!"Snapshot"
  · rw [if_pos g7]
    imodintro; iapply adminDep_err _ _ _ msg hne $$ HS
  rw [if_neg g7]
  by_cases g8 : m = go!"Status"
  · rw [if_pos g8]
    icases HS with ⟨%v, -, HA⟩
    imodintro; iapply answers_err _ _ msg hne $$ HA
  rw [if_neg g8]
  icases HS with %HF
  exact HF.elim

/-- The wrapped specs accept error answers, to who knows the draw. -/
theorem svcK_errOk (γc : GName) (Sn : Nat → net.rpc.MethodSpec GF) :
    □ (∀ m, net.rpc.errOk (Sn m)) ⊢ net.rpc.errOk (svcK γc Sn) := by
  iintro #H
  unfold net.rpc.errOk
  iintro !> %M %args %Φ %msg %Hmsg HS
  unfold svcK
  icases HS with ⟨%m, -, HS⟩
  ihave #Hm := H $$ %m
  iapply Hm $$ %M %args %Φ %msg %Hmsg HS

theorem svcKE_errOk (γc : GName) (ok : GoString → List w8 → Prop) (Sn : Nat → net.rpc.MethodSpec GF)
    (n : Nat) : chosen γc n ∗ net.rpc.errOk (Sn n) ⊢ net.rpc.errOk (svcKE γc ok Sn) := by
  iintro ⟨#Hc, #H⟩
  unfold net.rpc.errOk
  iintro !> %M %args %Φ %msg %Hmsg HS
  imod svcKE_elim γc ok Sn n M args Φ $$ [Hc HS] with HS
  · iframe Hc HS
  iapply H $$ %M %args %Φ %msg %Hmsg HS


/-! ## A server takes its package -/

theorem range'_get (n j : Nat) (hj : 1 ≤ j ∧ j ≤ n) : (List.range' 1 n)[j - 1]? = some j := by
  rw [List.getElem?_range' (by omega)]; congr 1; omega

theorem range'_set (n j : Nat) (hj : 1 ≤ j ∧ j ≤ n) :
    (List.range' 1 n).set (j - 1) j = List.range' 1 n := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_set]
  split
  · rename_i h; subst h; rw [if_pos (by simp; omega), range'_get n j hj]
  · rfl

/-- **Server `j`, knowing the draw `n`, takes its package of the drawn protocol** (a later credit:
the package is under the invariant's later). -/
theorem claim_pkg (K : HCluster GF) (n j : Nat) (hj : 1 ≤ j ∧ j ≤ K.D.ns) :
    £ 1 ∗ drawInv K ∗ chosen K.γc n ∗ shareTok K j ⊢ |={⊤}=> srvPkg K n j := by
  iintro ⟨Hlc, #Hinv, #Hc, Htok⟩
  unfold drawInv
  iinv Hinv with ⟨%m, >Ha, Hcase⟩ Hclose
  imod lc_fupd_elim_later $$ Hlc Hcase with Hcase
  unfold chosen
  ihave %Hl := ghost_map_lookup $$ Ha Hc
  icases Hcase with (%Hm | ⟨%n', %Hm, Hd, #Hfi, Hlist⟩)
  · subst Hm
    exfalso
    simp at Hl
  subst Hm
  have hn : n' = n := by
    have := Hl
    rw [show ((∅ : GMap Nat Nat).insert 0 n').lookup 0 = some n' from lookup_insert _ _ _] at this
    exact Option.some.inj this
  subst hn
  ihave ⟨Hj, Hrest⟩ := (BigSepL.bigSepL_lookup_acc (range'_get K.D.ns j hj)).1 $$ Hlist
  icases Hj with (Hp | Ht)
  · imod Hclose $$ [Ha Hd Hrest Htok] with -
    · inext
      iexists _
      iframe Ha
      iright
      iexists n'
      iframe Hd Hfi
      isplitr; · ipureintro; rfl
      ihave H := Hrest $$ %j [Htok]
      · iright; iexact Htok
      rw [range'_set K.D.ns j hj]
      iexact H
    imodintro
    iexact Hp
  · unfold shareTok
    ihave %hv := ghostMapElem_valid_2 _ _ _ _ _ _ $$ Ht Htok
    exfalso
    have := DFrac.valid_op_own hv.1
    simp at this

/-- **Who knows the draw `n` gets the drawn protocol's frontier invariant** (a later credit: it is under
the draw invariant's later). -/
theorem draw_frInv (K : HCluster GF) (n : Nat) :
    £ 1 ∗ drawInv K ∗ chosen K.γc n ⊢ |={⊤}=> frInv (K.γs n) (K.fcs n) := by
  iintro ⟨Hlc, #Hinv, #Hc⟩
  unfold drawInv
  iinv Hinv with ⟨%m, >Ha, Hcase⟩ Hclose
  imod lc_fupd_elim_later $$ Hlc Hcase with Hcase
  unfold chosen
  ihave %Hl := ghost_map_lookup $$ Ha Hc
  icases Hcase with (%Hm | ⟨%n', %Hm, Hd, #Hfi, Hlist⟩)
  · subst Hm
    exfalso
    simp at Hl
  subst Hm
  have hn : n' = n := by
    have := Hl
    rw [show ((∅ : GMap Nat Nat).insert 0 n').lookup 0 = some n' from lookup_insert _ _ _] at this
    exact Option.some.inj this
  subst hn
  imod Hclose $$ [Ha Hd Hlist] with -
  · inext
    iexists _
    iframe Ha
    iright
    iexists n'
    iframe Hd Hfi Hlist
    ipureintro; rfl
  imodintro
  iexact Hfi

end defs

end github_com.hashicorp.raft.examples.hraftnet

end Perennial
