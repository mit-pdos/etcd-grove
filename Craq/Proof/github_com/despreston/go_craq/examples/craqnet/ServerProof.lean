/-
craq's server machines (`craqnet.go`'s `Coordinator`, `Node`, `runNode`) over the deployment
(`Register`): over Net's `SetCodec`, go-craq's packages' specs (`Specs.lean`, taken as theorem
arguments as paxos's `KitProof.lean` does), the bindings' receivers (`Netrpc/BindingsProof.lean`)
and net/rpc over HTTP's server side (Net's `RegisterName.spec_fresh`, `HandleHTTP.spec` and
`http.ListenAndServe.spec_rpc`, proved; the last takes the machine's thread token).

Preconditions from the machine's boot (`rpcBootRes`, `BootLinked.lean`): its codec registry at its
initial state (`codecFresh`: `codecUnset` and `codecMu`'s mutex), its mux at its initial state
(`muxOwner []`), its `DefaultServer` with an owned, empty registry (`defaultSrvFresh`), and its
net/rpc and net/http variables (`rpcEnv`); and the machine's thread bound `threadBound ≤ 2 ^ 31`
(`HandleHTTP`, `ListenAndServe`: net/rpc's server).
-/
module

public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.KitSpecs
public import Craq.Spec.github_com.despreston.go_craq.examples.craqnet.Coordinator
public import Craq.Spec.github_com.despreston.go_craq.examples.craqnet.Node
public import Craq.Spec.github_com.despreston.go_craq.examples.craqnet.WellFormed
public import Net.Spec.net.http.ListenAndServe
public import Net.Proof.net.rpc.HTTPPaths
public import Craq.Proof.github_com.despreston.go_craq.Craq.Specs
public import Craq.Proof.github_com.despreston.go_craq.Craq.Netrpc.BindingsProof
public import Net.Spec.net.rpc.SetCodec
public import Net.Spec.net.rpc.RegisterName
public import Net.Spec.net.rpc.HandleHTTP
public import Proof.math.rand.IntnPos

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.despreston.go_craq.examples.craqnet

open github_com.despreston.go_craq github_com.despreston.go_craq.netrpcP

attribute [local instance] GooseGlobalGS.gooseInvGS

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : github_com.despreston.go_craq.examples.craqnet.Assumptions]
variable [store.Assumptions] [store.kv.Assumptions] [transport.Assumptions]
variable [transport.netrpc.Assumptions] [node.Assumptions] [coordinator.Assumptions]
variable [net.rpc.Assumptions] [π : NetProtoGS]
variable [bvi : go.BasicIntoValInj]

local notation "kpkg" => pkg_id.github_com.despreston.go_craq.examples.craqnet

/-- The coordinator's methods accept the server's error answers. -/
theorem coordSpec_errOk (γ : CraqNames) (ch : List GoString) :
    ⊢ net.rpc.errOk (coordSpec (G := hG.goose_globalGS) γ ch) := by
  unfold net.rpc.errOk
  iintro !> %m %args %Φ %msg %Hmsg HS
  by_cases h1 : m = go!"AddNode"
  · subst h1
    rw [coordSpec_AddNode]
    icases HS with ⟨%a, -, -, ⟨-, HE⟩⟩
    imodintro
    unfold errOk
    iapply HE
    ipureintro; exact net.rpc.srvErrMsg_ne msg Hmsg
  by_cases h2 : m = go!"Write"
  · subst h2
    rw [coordSpec_Write]
    icases HS with ⟨%k, %x, %Q, -, -, ⟨-, HE⟩⟩
    imodintro
    unfold errOk
    iapply HE
    ipureintro; exact net.rpc.srvErrMsg_ne msg Hmsg
  by_cases h3 : m = go!"RemoveNode"
  · subst h3
    rw [coordSpec_RemoveNode]
    icases HS with ⟨%a, -, ⟨-, HE⟩⟩
    imodintro
    iapply HE
  · have hF : coordSpec (G := hG.goose_globalGS) γ ch m args Φ = iprop(False) := by
      unfold coordSpec; simp [h1, h2, h3]
    rw [hF]
    icases HS with ⟨⟩

/-- Node.Read's not-found message is not one of net/rpc's server's own error answers (F3). -/
theorem notFoundMsg_not_srv : ¬ net.rpc.srvErrMsg notFoundMsg := by
  unfold net.rpc.srvErrMsg net.rpc.rdErrMsg net.opErrMsg notFoundMsg
  rintro (⟨sm, h⟩ | ⟨sm, h⟩ | ⟨sm, h⟩ | h | h | h | h | ⟨s1, s2, h⟩) <;>
    (revert h; simp (config := { decide := true }) [List.append_assoc])

/-- **F3, discharged**: the chain node's methods accept the server's own error answers
(`srvErrMsg`): each method's `errOk` (every non-empty message), and Read's other messages, which
exclude its not-found (`notFoundMsg_not_srv`). -/
theorem nodeSpec_errOk (γ : CraqNames) (ch : List GoString) (a : GoString) :
    ⊢ net.rpc.errOk (nodeSpec (G := hG.goose_globalGS) γ ch a) := by
  unfold net.rpc.errOk
  iintro !> %m %args %Φ %msg %Hmsg HS
  have hne : msg ≠ [] := net.rpc.srvErrMsg_ne msg Hmsg
  by_cases h1 : m = go!"Ping"
  · subst h1
    rw [nodeSpec_Ping]
    icases HS with ⟨-, ⟨-, HE⟩⟩
    imodintro
    unfold errOk
    iapply HE
    ipureintro; exact hne
  by_cases h2 : m = go!"Update"
  · subst h2
    rw [nodeSpec_Update]
    icases HS with ⟨%md, %r, -, -, -, ⟨-, HE⟩⟩
    imodintro
    unfold errOk
    iapply HE
    ipureintro; exact hne
  by_cases h3 : m = go!"Write"
  · subst h3
    rw [nodeSpec_Write]
    icases HS with ⟨%k, %x, %v, -, -, ⟨-, HE⟩⟩
    imodintro
    unfold errOk
    iapply HE
    ipureintro; exact hne
  by_cases h4 : m = go!"Commit"
  · subst h4
    rw [nodeSpec_Commit]
    icases HS with ⟨%k, %v, -, -, ⟨-, HE⟩⟩
    imodintro
    unfold errOk
    iapply HE
    ipureintro; exact hne
  by_cases h5 : m = go!"LatestVersion"
  · subst h5
    rw [nodeSpec_LatestVersion]
    icases HS with ⟨%k, %Q, -, -, ⟨-, HE⟩⟩
    imodintro
    unfold errOk
    iapply HE
    ipureintro; exact hne
  by_cases h6 : m = go!"Read"
  · subst h6
    rw [nodeSpec_Read]
    icases HS with ⟨%k, %Q, -, -, HC⟩
    unfold readCont
    icases HC with ⟨-, ⟨-, HE⟩⟩
    imodintro
    iapply HE
    ipureintro
    exact ⟨hne, fun h => notFoundMsg_not_srv (h ▸ Hmsg)⟩
  by_cases h7 : m = go!"FwdPropagate"
  · subst h7
    rw [nodeSpec_Fwd]
    icases HS with ⟨%req, -, ⟨-, HE⟩⟩
    imodintro
    unfold errOk
    iapply HE
    ipureintro; exact hne
  by_cases h8 : m = go!"BackPropagate"
  · subst h8
    rw [nodeSpec_Back]
    icases HS with ⟨%req, %L, -, -, ⟨-, HE⟩⟩
    imodintro
    unfold errOk
    iapply HE
    ipureintro; exact hne
  · have hF : nodeSpec (G := hG.goose_globalGS) γ ch a m args Φ = iprop(False) := by
      unfold nodeSpec; simp [h1, h2, h3, h4, h5, h6, h7, h8]
    rw [hF]
    icases HS with ⟨⟩

/-- The coordinator's registration serves its address. -/
theorem srvServes_coord (cfg : Cfg GF) (γs : GName)
    (hss : cfg.W.SS = craqSS cfg.γ cfg.cAddr cfg.chain) :
    net.rpc.svcReg γs craqCodec go!"RPC" (coordSpec cfg.γ cfg.chain) ⊢
      net.rpc.srvServes γs craqCodec cfg.W cfg.cAddr := by
  iintro #Hreg
  unfold net.rpc.srvServes
  iintro !> %svc %S %Hs
  rw [hss] at Hs
  unfold craqSS at Hs
  by_cases hsvc : svc = go!"RPC"
  · subst hsvc
    simp only [if_true] at Hs
    cases Hs
    iframe Hreg
    iapply coordSpec_errOk
  · simp [hsvc] at Hs

/-- **The coordinator's machine**, `Coordinator(d)`. -/
theorem Coordinator.wp_proof [craq_dist.DeployCfg]
    (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_RegisterName : net.rpc.RegisterName.spec_fresh (GF := GF) (hG := hG))
    (wp_HandleHTTP : net.rpc.HandleHTTP.spec (GF := GF) (hG := hG))
    (wp_SetCodec : net.rpc.SetCodec.spec (GF := GF) (hG := hG))
    (wp_cNew : coordinator.wp_New.spec (GF := GF) (hG := hG))
    (wp_cStart : coordinator.wp_Start.spec (GF := GF) (hG := hG))
    (h_csvc : coordinator.coord_svc.spec (GF := GF) (hG := hG))
    (h_fact : netrpc.factory.spec (GF := GF) (hG := hG))
    (wp_LAS : net.http.ListenAndServe.spec_rpc (GF := GF) (hG := hG)) :
    Coordinator.spec (GF := GF) (hG := hG) := by
  intro cfg v htb hcfg
  have hWF := craq_dist.DeployCfg.cfgWF
  have hlen : cfg.chain.length < 2 ^ 31 - 1 := by
    rw [hcfg.2, craq_dist.Deployment.length_chain]
    have := hWF.nn_le; simp only [craq_dist.maxNodes] at this; omega
  have hok : addrOk cfg.cAddr = true := by
    rw [hcfg.1]; exact hWF.ok _ (by simp [craq_dist.Deployment.addrs])
  wp_start as ⟨#Hd, Hcf, Hmux, #Hre, Hfresh, #Hsenv, #Hctx, Hres, Htok⟩
  ihave #Hd' := Hd
  iunfold craq_dist.deployRepr at Hd'
  icases Hd' with ⟨%Hco, -, -⟩
  iunfold defaultSrvFresh at Hfresh
  icases Hfresh with ⟨%γs, %γf, #Hdsv, Hso⟩
  ihave #Hrpc : isPkgInit (PROP := IProp GF) pkg_id.net.rpc $$ []
  · iPkgInit
  ihave #Hhttp : isPkgInit (PROP := IProp GF) pkg_id.net.http $$ []
  · iPkgInit
  ihave #Hco' : isPkgInit (PROP := IProp GF) pkg_id.github_com.despreston.go_craq.coordinator $$ []
  · iPkgInit
  ihave #Hnr : isPkgInit (PROP := IProp GF) pkg_id.github_com.despreston.go_craq.transport.netrpc $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_WellFormed v _ $$ []
  · iframe #
  rw [decide_eq_true hWF]
  (try iintro -)
  wp_auto
  wp_apply Register.wp_proof wp_SetCodec $$ [Hcf] as #Hcs
  · iframe
  (try wp_auto)
  ihave #Hready : rpcReady $$ []
  · unfold rpcReady; iframe Hrpc Hcs Hre
  ihave #Hfact := h_fact cfg $$ [Hnr Hready Hctx]
  · iframe Hnr Hready Hctx
  wp_apply wp_cNew cfg _ $$ [Hres] as %c #Hc
  · iframe Hctx Hfact Hres
    ipureintro; exact hlen
  (try wp_auto)
  ipersist «cb»
  ihave #Hsvc := h_csvc cfg c $$ [Hco' Hc]
  · iframe Hco' Hc
  ihave #HcB : coordB cfg cb_ptr (ptrIface coordinator.Coordinator.ty c) $$ []
  · unfold coordB
    iframe Hnr Hpkg Hcs Hsvc
    iexact «cb»
  ihave #Hrcv := coordRcv_ok cfg cb_ptr _ $$ HcB
  wp_apply wp_RegisterName γs γf ∅ craqCodec go!"RPC" _ (coordSpec cfg.γ cfg.chain) go!"CoordinatorBinding"
    false (by decide) $$ [Hso] as %err ⟨%Herr, #Hreg, -⟩
  · iframe Hcs Hrcv Hdsv Hso
    ipureintro; simp [GMap.mem_iff]
  subst Herr
  wp_auto
  unfold craqCtx
  icases Hctx with ⟨-, %Hss, Haddrs⟩
  icases BigSepL.bigSepL_cons.1 $$ Haddrs with ⟨#Ha, -⟩
  ihave #Hserves := srvServes_coord cfg γs Hss.1 $$ Hreg
  unfold rpcEnv
  icases Hre with ⟨%Hrb, #Hse, #Hhe, #Hcon⟩
  wp_apply wp_HandleHTTP γs craqCodec cfg.W (fun x => x = cfg.cAddr) [] (by simp) (by simp) $$ [Hmux]
    as ⟨Hmux, #Hmh⟩
  · isplitr
    · ipureintro; exact htb
    isplitr
    · iexact Hhttp
    isplitl [Hmux]
    · iexact Hmux
    isplitr
    · iapply net.rpc.defaultServerO_any $$ Hdsv
    isplitr
    · iintro !> %x %hx
      subst hx
      iframe Hserves
      iapply httpRpcAddr_hs $$ Ha
    isplitr
    · iexact Hse
    isplitr
    · iexact Hcs
    · iexact Hcon
  (try wp_auto)
  wp_apply wp_fork $$ []
  · wp_apply wp_cStart cfg c $$ []
    · iframe Hc
    ipureintro; first | rfl | simp | decide
  (try wp_auto)
  rw [Hco, ← hcfg.1]
  wp_apply (wp_LAS cfg.W (fun x => x = cfg.cAddr) cfg.cAddr net.rpc.defaultRPCPath
      net.rpc.litPattern_rpc net.rpc.defaultRPCPath_short) $$ [Htok] as %e Htok
  · isplitr
    · iexact Hsenv
    isplitr
    · ipureintro; exact ⟨hok, rfl⟩
    isplitr
    · iexact Ha
    isplitr
    · iexact Hmh
    · iexact Htok
  (try wp_auto)
  iapply HΦ $$ Htok

/-- The chain node's registration serves its address (given that its methods accept the
server's error answers: finding F3). -/
theorem srvServes_node (cfg : Cfg GF) (a : GoString) (γs : GName)
    (hss : cfg.W.SS = craqSS cfg.γ cfg.cAddr cfg.chain) (ha : a ∈ cfg.chain) (hac : a ≠ cfg.cAddr) :
    net.rpc.svcReg γs craqCodec go!"RPC" (nodeSpec cfg.γ cfg.chain a) ∗
      net.rpc.errOk (nodeSpec cfg.γ cfg.chain a) ⊢
      net.rpc.srvServes γs craqCodec cfg.W a := by
  iintro ⟨#Hreg, #HE⟩
  unfold net.rpc.srvServes
  iintro !> %svc %S %Hs
  rw [hss] at Hs
  unfold craqSS at Hs
  by_cases hsvc : svc = go!"RPC"
  · subst hsvc
    simp only [if_true, hac, if_false, ha] at Hs
    cases Hs
    iframe Hreg HE
  · simp [hsvc] at Hs

theorem rpcReady_codecSet : rpcReady (hG := hG) ⊢ net.rpc.codecSet craqCodec := by
  unfold rpcReady; iintro ⟨-, #H, -⟩; iexact H

theorem rpcReady_env : rpcReady (hG := hG) ⊢ rpcEnv := by
  unfold rpcReady; iintro ⟨-, -, #H⟩; iexact H

/-- `runNode(d, i, conf)`: chain machine `i`'s node at its address `a`. -/
theorem runNode.wp_proof [craq_dist.DeployCfg]
    (wp_RegisterName : net.rpc.RegisterName.spec_fresh (GF := GF) (hG := hG))
    (wp_HandleHTTP : net.rpc.HandleHTTP.spec (GF := GF) (hG := hG))
    (wp_kvNew : kv.wp_New.spec (GF := GF) (hG := hG))
    (wp_nNew : node.wp_New.spec (GF := GF) (hG := hG))
    (wp_nStart : node.wp_Start.spec (GF := GF) (hG := hG))
    (h_nsvc : node.node_svc.spec (GF := GF) (hG := hG))
    (h_fact : netrpc.factory.spec (GF := GF) (hG := hG))
    (wp_NewCC : netrpc.wp_NewCoordinatorClient.spec (GF := GF) (hG := hG))
    (wp_LAS : net.http.ListenAndServe.spec_rpc (GF := GF) (hG := hG))
    (cfg : Cfg GF) (v : Deployment) (i : Nat) (na : craq_dist.NodeAddrs) (conf : Conf)
    (htb : threadBound GF ≤ 2 ^ 31) (hcfg : cfgOf cfg)
    (hna : craq_dist.DeployCfg.cfgD.nodes[i]? = some na) :
    {{ isPkgInit (PROP := IProp GF) kpkg ∗ craq_dist.deployRepr v craq_dist.DeployCfg.cfgD ∗
        rpcReady ∗ muxOwner [] ∗ defaultSrvFresh ∗ net.http.httpSrvEnv (GF := GF) ∗ craqCtx cfg ∗
        nodeRes cfg na.rpc ∗ joinTicket cfg.γ na.rpc ∗
        net.rpc.errOk (nodeSpec cfg.γ cfg.chain na.rpc) ∗ threadTok }}
      (App (App (App (Val (@! github_com.despreston.go_craq.examples.craqnet.runNode)) (Val #v))
        (Val #(W64 (i : Int)))) (Val #conf))
    {{ RET #(); threadTok }} := by
  have hWF := craq_dist.DeployCfg.cfgWF
  have hin : i < craq_dist.DeployCfg.cfgD.nodes.length := (List.getElem?_eq_some_iff.1 hna).1
  have ha : na.rpc ∈ cfg.chain := by
    rw [hcfg.2]; unfold craq_dist.Deployment.chain
    exact List.mem_map_of_mem (List.mem_of_getElem? hna)
  have hok : addrOk na.rpc = true :=
    hWF.ok _ (craq_dist.Deployment.chain_sub _ _ (hcfg.2 ▸ ha))
  have hnn := hWF.nn_le
  simp only [craq_dist.Deployment.nn, craq_dist.maxNodes] at hnn
  wp_start as ⟨#Hd, #Hready, Hmux, Hfresh, #Hsenv, #Hctx, Hres, Htk, #HE, Htok⟩
  ihave #Hd' := Hd
  iunfold craq_dist.deployRepr at Hd'
  icases Hd' with ⟨%Hco, #Hns, -⟩
  ihave %Hln := ownSlice_len _ _ _ $$ Hns
  rw [List.length_map] at Hln
  iunfold defaultSrvFresh at Hfresh
  icases Hfresh with ⟨%γs, %γf, #Hdsv, Hso⟩
  ihave #Hrpc : isPkgInit (PROP := IProp GF) pkg_id.net.rpc $$ []
  · iPkgInit
  ihave #Hhttp : isPkgInit (PROP := IProp GF) pkg_id.net.http $$ []
  · iPkgInit
  ihave #Hno : isPkgInit (PROP := IProp GF) pkg_id.github_com.despreston.go_craq.node $$ []
  · iPkgInit
  ihave #Hkv : isPkgInit (PROP := IProp GF) pkg_id.github_com.despreston.go_craq.store.kv $$ []
  · iPkgInit
  ihave #Hnr : isPkgInit (PROP := IProp GF) pkg_id.github_com.despreston.go_craq.transport.netrpc $$ []
  · iPkgInit
  wp_auto
  have hb : 0 ≤ sint.Z (W64 (i : Int)) ∧ sint.Z (W64 (i : Int)) < sint.Z v.Nodes'.len := by
    constructor <;> word
  rw [ite_eq_left hb]
  icases ownSlice_elem_acc (sint.Z (W64 (i : Int))) na.val v.Nodes' DFrac.discard
    (craq_dist.DeployCfg.cfgD.nodes.map craq_dist.NodeAddrs.val) hb.1
    (by rw [show (sint.Z (W64 (i : Int))).toNat = i by word, List.getElem?_map, hna]; rfl)
    $$ Hns with ⟨#Hna, -⟩
  icases (NodeAddrs.NodeAddrs_access_load_RPC (GF := GF) _ na.val DFrac.discard).access_strict
    $$ Hna with ⟨Hf, -⟩
  wp_auto
  wp_apply wp_kvNew as %st ⟨%γst, #Hst, Hso'⟩
  (try wp_auto)
  wp_apply wp_NewCC cfg as %cc Hcc
  · iframe Hready Hctx
  (try wp_auto)
  ihave #Hfact := h_fact cfg $$ [Hnr Hready Hctx]
  · iframe Hnr Hready Hctx
  (try rw [show (craq_dist.NodeAddrs.val na).RPC' = na.rpc from rfl])
  rw [Hco, ← hcfg.1]
  wp_apply wp_nNew cfg na.rpc _ γst _ cc $$ [Hres Hso' Hcc] as %n ⟨#Hn, Hnst⟩
  · iframe Hctx Hres Hso' Hcc Hfact Hst
    ipureintro; exact ha
  (try wp_auto)
  ipersist «nb»
  ihave #Hsvc := h_nsvc cfg n na.rpc $$ [Hno Hn]
  · iframe Hno Hn
  ihave #Hcs := rpcReady_codecSet $$ Hready
  ihave #Hre := rpcReady_env $$ Hready
  ihave #HnB : nodeB cfg nb_ptr (ptrIface node.Node.ty n) na.rpc $$ []
  · unfold nodeB
    iframe Hnr Hpkg Hcs Hsvc
    iexact «nb»
  ihave #Hrcv := nodeRcv_ok cfg nb_ptr _ na.rpc $$ HnB
  wp_apply wp_RegisterName γs γf ∅ craqCodec go!"RPC" _ (nodeSpec cfg.γ cfg.chain na.rpc) go!"NodeBinding"
    false (by decide) $$ [Hso] as %err ⟨%Herr, #Hreg, -⟩
  · iframe Hcs Hrcv Hdsv Hso
    ipureintro; simp [GMap.mem_iff]
  subst Herr
  wp_auto
  unfold craqCtx
  icases Hctx with ⟨-, %Hss, Haddrs⟩
  icases BigSepL.bigSepL_cons.1 $$ Haddrs with ⟨-, Haddrs⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ha
  ihave #Ha := BigSepL.bigSepL_lookup hj $$ Haddrs
  have hac : na.rpc ≠ cfg.cAddr := fun h => Hss.2.2.1 (h ▸ ha)
  ihave #Hserves := srvServes_node cfg na.rpc γs Hss.1 ha hac $$ [Hreg HE]
  · iframe Hreg HE
  unfold rpcEnv
  icases Hre with ⟨%Hrb, #Hse, #Hhe, #Hcon⟩
  wp_apply wp_HandleHTTP γs craqCodec cfg.W (fun x => x = na.rpc) [] (by simp) (by simp) $$ [Hmux]
    as ⟨Hmux, #Hmh⟩
  · isplitr
    · ipureintro; exact htb
    isplitr
    · iexact Hhttp
    isplitl [Hmux]
    · iexact Hmux
    isplitr
    · iapply net.rpc.defaultServerO_any $$ Hdsv
    isplitr
    · iintro !> %x %hx
      subst hx
      iframe Hserves
      iapply httpRpcAddr_hs $$ Ha
    isplitr
    · iexact Hse
    isplitr
    · iexact Hcs
    · iexact Hcon
  (try wp_auto)
  ihave #Hrand : isPkgInit (PROP := IProp GF) pkg_id.math.rand $$ []
  · iPkgInit
  wp_apply wp_fork $$ [Hnst Htk «i» «conf» «n»]
  · wp_auto
    wp_func_call
    wp_call
    (try wp_auto)
    wp_apply math.rand.wp_Intn_pos (W64 300 + W64 1) (by decide) as %j -
    repeat (first | wp_auto | (wp_if_destruct))
    all_goals (
      wp_apply time.wp_Sleep
      (try wp_auto)
      wp_apply wp_nStart cfg n na.rpc $$ [Hnst Htk]
      · iframe Hn Hnst Htk
      iintro %err -
      wp_auto
      ipureintro; first | rfl | simp)
  (try wp_auto)
  wp_apply (wp_LAS cfg.W (fun x => x = na.rpc) na.rpc net.rpc.defaultRPCPath
      net.rpc.litPattern_rpc net.rpc.defaultRPCPath_short) $$ [Htok] as %e Htok
  · isplitr
    · iexact Hsenv
    isplitr
    · ipureintro; exact ⟨hok, rfl⟩
    isplitr
    · iexact Ha
    isplitr
    · iexact Hmh
    · iexact Htok
  (try wp_auto)
  iapply HΦ $$ Htok

/-- **A chain machine**, `Node(d, i)`: its codec registered, it waits for the configuration
(`awaitConf` in a goroutine), runs its node (`runNode.wp_proof`), then idles. The nodes' `errOk` (F3,
`HE`; discharged by `nodeSpec_errOk`). -/
theorem Node.wp_proof [craq_dist.DeployCfg]
    (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_RegisterName : net.rpc.RegisterName.spec_fresh (GF := GF) (hG := hG))
    (wp_HandleHTTP : net.rpc.HandleHTTP.spec (GF := GF) (hG := hG))
    (wp_SetCodec : net.rpc.SetCodec.spec (GF := GF) (hG := hG))
    (wp_kvNew : kv.wp_New.spec (GF := GF) (hG := hG))
    (wp_nNew : node.wp_New.spec (GF := GF) (hG := hG))
    (wp_nStart : node.wp_Start.spec (GF := GF) (hG := hG))
    (h_nsvc : node.node_svc.spec (GF := GF) (hG := hG))
    (h_fact : netrpc.factory.spec (GF := GF) (hG := hG))
    (wp_NewCC : netrpc.wp_NewCoordinatorClient.spec (GF := GF) (hG := hG))
    (wp_LAS : net.http.ListenAndServe.spec_rpc (GF := GF) (hG := hG))
    (wp_awaitConf : awaitConf.spec (GF := GF) (hG := hG))
    (HE : ∀ (cfg : Cfg GF) (a : GoString),
      ⊢ net.rpc.errOk (nodeSpec (G := hG.goose_globalGS) cfg.γ cfg.chain a)) :
    Node.spec (GF := GF) (hG := hG) := by
  intro cfg i v htb hcfg hi
  have hWF := craq_dist.DeployCfg.cfgWF
  obtain ⟨na, hna⟩ : ∃ na, craq_dist.DeployCfg.cfgD.nodes[i]? = some na :=
    ⟨_, List.getElem?_eq_getElem hi⟩
  have hga : craq_dist.DeployCfg.cfgD.chain.getD i [] = na.rpc := by
    unfold craq_dist.Deployment.chain
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hna]; rfl
  have hgc : (craq_dist.DeployCfg.cfgD.nodes.map craq_dist.NodeAddrs.conf).getD i [] = na.conf := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hna]; rfl
  rw [hga, hgc]
  have hnn := hWF.nn_le
  simp only [craq_dist.Deployment.nn, craq_dist.maxNodes] at hnn hi
  wp_start as ⟨#Hd, Hcf, Hmux, #Henv, Hdsv, #Hsenv, #Hctx, Hres, Htk, #Hca, Htok⟩
  ihave #Hd' := Hd
  iunfold craq_dist.deployRepr at Hd'
  icases Hd' with ⟨%Hco, #Hns, -⟩
  ihave %Hln := ownSlice_len _ _ _ $$ Hns
  rw [List.length_map] at Hln
  ihave #Hrpc : isPkgInit (PROP := IProp GF) pkg_id.net.rpc $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_WellFormed v _ $$ []
  · iframe #
  rw [decide_eq_true hWF]
  (try iintro -)
  wp_auto
  wp_if_destruct
  · exfalso; word
  wp_apply Register.wp_proof wp_SetCodec $$ [Hcf] as #Hcs
  · iframe
  wp_apply (wp_make_conf_chan (uint.nat (W64 (craq_dist.DeployCfg.cfgD.nodes.length : Int))))
    as %ch ⟨%γch, #Hbag⟩
  have hb : 0 ≤ sint.Z (W64 (i : Int)) ∧ sint.Z (W64 (i : Int)) < sint.Z v.Nodes'.len := by
    constructor <;> word
  rw [ite_eq_left hb]
  icases ownSlice_elem_acc (sint.Z (W64 (i : Int))) na.val v.Nodes' DFrac.discard
    (craq_dist.DeployCfg.cfgD.nodes.map craq_dist.NodeAddrs.val) hb.1
    (by rw [show (sint.Z (W64 (i : Int))).toNat = i by word, List.getElem?_map, hna]; rfl)
    $$ Hns with ⟨#Hna, -⟩
  icases (NodeAddrs.NodeAddrs_access_load_Conf (GF := GF) _ na.val DFrac.discard).access_strict
    $$ Hna with ⟨Hf, -⟩
  wp_auto
  have hlw : v.Nodes'.len = W64 (craq_dist.DeployCfg.cfgD.nodes.length : Int) := by word
  wp_apply wp_fork $$ [Hf]
  · rw [hlw]
    wp_apply wp_awaitConf na.conf _ γch ch $$ [] as %hf
    · iframe #
    exact hf.elim
  wp_apply wp_recv_msg _ γch ch $$ [] as %m Hm
  · iframe #
  (try wp_auto)
  wp_apply runNode.wp_proof wp_RegisterName wp_HandleHTTP wp_kvNew wp_nNew wp_nStart h_nsvc h_fact wp_NewCC
      wp_LAS cfg v i na _ htb hcfg hna $$ [Hmux Hdsv Hres Htk Htok] as Htok
  · iframe Hmux Hdsv Hres Htk Htok
    iframe #
    isplitr
    · unfold rpcReady; iframe #
    iapply HE
  (try wp_auto)
  ihave HI : (True : IProp GF) $$ []
  · itrivial
  wp_for HI
  (try rw [if_pos (by simp)])
  (try wp_auto)
  wp_apply time.wp_Sleep
  wp_for_post
  iframe

end proof

end github_com.despreston.go_craq.examples.craqnet
end Perennial
