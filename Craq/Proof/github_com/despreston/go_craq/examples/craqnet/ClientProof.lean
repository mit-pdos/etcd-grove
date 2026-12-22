/-
The craq kit's client machines and orchestrator (kit.go's `Sys.end`, `Sys.readAt`, `Sys.remove`,
`op`, `newSys`, `Client`, `Orch`; lab `Kit/Op.lean`, `New.lean`, `Client.lean`), in paxos's shape
(`paxosnet/KitProof.lean`): the specs of other packages are theorem arguments, discharged at the
top level (`awaitConf.spec`, `configure.spec`: ConfProof.lean's `wp_awaitConf`, `wp_configure`
applied to the net specs).

* A client machine's `Sys` (`sysOk`): its configuration's fields read-only, its mutex over
  `endedInv` (some count). remote's `newClient` returns the `Sys` made before `ServeClient`
  (`tok sys := ⌜sys = s⌝`; everything else `op` needs is persistent).
* `op`: a put is the coordinator's `Write` (`putReceipt`), a get the `Read` of chain machine
  `readAt(c)` (2..6, an address of the chain: `cfgKit`), whose `notFoundMsg` ServerError is a
  not-found; any other error is `Out{Unknown: true}`. Linearization: `lin_opAU`.
* `newSys`: `awaitConf` in a goroutine, `<-ch` (`msgOk`), `Register()` (ServerProof.lean's
  `wp_Register` over the machine's fresh codec registry `codecFresh`, which with the machine's
  `rpcEnv` gives `rpcReady`),
  `go s.remove(rs)`.
* `Orch`: remote's `Check`, whose premises on the store (`PendDec (kvR γ) kvS`, the outputs'
  bytes injective) are `ModelDefs.lean`'s `kvS_pendDec`, `kvR_encOut_inj` (finding F4: a put's
  success and a get's not found are one output, `got none`).
-/
module

public import Craq.Proof.github_com.despreston.go_craq.Craq.Specs
public import Craq.Proof.github_com.despreston.go_craq.Craq.Netrpc.New
public import Net.Spec.net.rpc.SetCodec
public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.ConfProof
public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.KitSpecs
public import Craq.Spec.github_com.despreston.go_craq.examples.craqnet.Client
public import Craq.Spec.github_com.despreston.go_craq.examples.craqnet.Orch
public import Craq.Spec.github_com.despreston.go_craq.examples.craqnet.WellFormed
public import Craq.Proof.github_com.despreston.go_craq.Craq.LogHyp
public import Perennial.Golang.Theory.Chan.Idioms.Bag
public import Perennial.Proof.time.Link
public import Proof.math.rand.IntnPos
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.Check
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

namespace github_com.despreston.go_craq.examples.craqnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote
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
variable [bvi : go.BasicIntoValInj] [ρ : RemoteGS] [dc : craq_dist.DeployCfg]

local notation "kpkg" => pkg_id.github_com.despreston.go_craq.examples.craqnet

set_option goose.wp.extras true

/-- `s`'s lock invariant: some count of ended operations. -/
def endedInv (s : Loc) : IProp GF :=
  iprop(∃ n : w64, structFieldRef Sys go!"ended" s ↦ n)

/-- `s` is a client machine's `Sys` with the deployment's Go value `dv` and the accepted
configuration `conf` (persistent). -/
def sysOk (s : Loc) (dv : Deployment) (conf : Conf) : IProp GF :=
  iprop(structFieldRef Sys go!"d" s ↦□ dv ∗ craq_dist.deployRepr dv craq_dist.DeployCfg.cfgD ∗
    structFieldRef Conf go!"N" (structFieldRef Sys go!"conf" s) ↦□ conf.N' ∗
    structFieldRef Conf go!"Late" (structFieldRef Sys go!"conf" s) ↦□ conf.Late' ∗
    structFieldRef Conf go!"ReadTail" (structFieldRef Sys go!"conf" s) ↦□ conf.ReadTail' ∗
    ⌜confOk craq_dist.DeployCfg.cfgD.nn conf⌝ ∗
    (∃ γm, sync.isMutex γm (structFieldRef Sys go!"mu" s) (endedInv s)))

instance sysOk_persistent (s : Loc) (dv : Deployment) (conf : Conf) :
    Persistent (sysOk (hG := hG) s dv conf) := by
  unfold sysOk; infer_instance

theorem Sys.end.wp_proof (s : Loc) (dv : Deployment) (conf : Conf) :
    {{ isPkgInit (PROP := IProp GF) kpkg ∗ sysOk s dv conf }}
      (App (Val (s @!! go.GoType.PointerType Sys.ty @!! go!"end")) (Val #()))
    {{ RET #(); True }} := by
  wp_start as #Hs
  unfold sysOk
  icases Hs with ⟨-, -, -, -, -, %Hok, #Hmu⟩
  wp_auto
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hi⟩
  unfold endedInv
  icases Hi with ⟨%n, Hn⟩
  wp_auto
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hn]
  · iexists _; iframe
  iapply HΦ; itrivial

/-- `s.readAt(c)`: a chain node's index, below `N`. -/
theorem Sys.readAt.wp_proof (s : Loc) (dv : Deployment) (conf : Conf) (c : w64) :
    {{ isPkgInit (PROP := IProp GF) kpkg ∗ sysOk s dv conf }}
      (App (Val (s @!! go.GoType.PointerType Sys.ty @!! go!"readAt")) (Val #c))
    {{ (r : w64), RET #r; ⌜uint.Z r < uint.Z conf.N'⌝ }} := by
  wp_start as #Hs
  unfold sysOk
  icases Hs with ⟨-, -, #HN, #HL, #HR, %Hok, #Hmu⟩
  unfold confOk at Hok
  wp_auto
  wp_if_destruct
  · iapply HΦ
    ipureintro
    word
  · have hN : ¬ uint.Z conf.N' = 0 := by have := Hok.2.2.1; word
    simp only [hN, ↓reduceIte]
    wp_auto
    iapply HΦ
    ipureintro
    have hN' : conf.N' ≠ 0#64 := by intro h; rw [h] at hN; exact hN (by decide)
    have hlt : c % conf.N' < conf.N' := BitVec.umod_lt c (by
      rw [BitVec.lt_def]; have : conf.N'.toNat ≠ 0 := fun h => hN' (BitVec.eq_of_toNat_eq h)
      simp; omega)
    word

/-- The output `op` returns, boxed: an output of the store with `Φ` of it, or unknown. -/
def opPost (_γ : CraqNames) (Φ : KOut → IProp GF) (o : Out) : IProp GF :=
  iprop((∃ o' : KOut, ⌜interface.mkOk Out.ty #o = ovK o'⌝ ∗ Φ o') ∨ ⌜o = Out.mk true false []⌝)

/-- Chain node `r` of the run's deployment (`r < N`, `N` the deployment's chain length): its
entry, which is in the chain. -/
theorem node_at (cfg : Cfg GF) (hcfg : cfgOf cfg) (conf : Conf)
    (hok : confOk craq_dist.DeployCfg.cfgD.nn conf) (r : w64) (hr : uint.Z r < uint.Z conf.N') :
    ∃ na, craq_dist.DeployCfg.cfgD.nodes[uint.nat r]? = some na ∧ na.rpc ∈ cfg.chain := by
  have hlt : uint.nat r < craq_dist.DeployCfg.cfgD.nodes.length := by
    have := hok.1; simp only [craq_dist.Deployment.nn] at this; word
  refine ⟨_, List.getElem?_eq_getElem hlt, ?_⟩
  rw [hcfg.2]; unfold craq_dist.Deployment.chain
  exact List.mem_map_of_mem (List.getElem_mem hlt)

/-- `op(s, c, x)`: through the coordinator's `Write` (a put) or chain machine `readAt(c)`'s
`Read` (a get); linearized by `lin_opAU`. -/

theorem op.wp_proof
    (wp_NewNC : netrpc.wp_NewNodeClient.spec (GF := GF))
    (wp_NewCC : netrpc.wp_NewCoordinatorClient.spec (GF := GF))
    (cfg : Cfg GF) (hcfg : cfgOf cfg) (s : Loc) (dv : Deployment) (conf : Conf) (c : w64) (i : KIn)
    (Ψ : KOut → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) kpkg ∗ craqCtx cfg ∗ rpcReady ∗ sysOk s dv conf ∗
        slotUpd (Gg := hG.goose_globalGS) (kvR cfg.γ) i Ψ }}
      (App (App (App (Val (@! github_com.despreston.go_craq.examples.craqnet.op)) (Val #s))
        (Val #c)) (Val #(inOf i)))
    {{ (o : Out), RET #o; opPost cfg.γ Ψ o }} := by
  wp_start as ⟨#Hctx, #Hrdy, #Hs, Hupd⟩
  ihave #Hs' := Hs
  iunfold sysOk at Hs'
  icases Hs' with ⟨#Hsd, #Hd, -, -, -, %Hok, -⟩
  ihave #Hsd2 := Hsd
  icases (Deployment.Deployment_access_load_Nodes (GF := GF) _ dv DFrac.discard).access_strict
    $$ Hsd with ⟨#HdN, -⟩
  icases (Deployment.Deployment_access_load_Coordinator (GF := GF) _ dv DFrac.discard).access_strict
    $$ Hsd2 with ⟨#HdC, -⟩
  ihave #Hd' := Hd
  iunfold craq_dist.deployRepr at Hd'
  icases Hd' with ⟨%Hco, #Hns, -⟩
  ihave %Hln := ownSlice_len _ _ _ $$ Hns
  rw [List.length_map] at Hln
  ihave #Hnp : isPkgInit (PROP := IProp GF) pkg_id.github_com.despreston.go_craq.transport.netrpc $$ []
  · iPkgInit
  obtain ⟨k | ⟨k, x⟩, hi⟩ := i
  · -- a get
    rw [slotUpd_read _ rfl]
    icases Hupd with #Hupd
    ihave HAU := lin_opAU cfg.γ _ Ψ $$ Hupd
    wp_auto
    wp_apply wp_NewNC cfg as %nc Hnc
    · isplitr
      · iexact Hrdy
      · iexact Hctx
    unfold freshNodeClient
    icases Hnc with ⟨%e, %He, Hconn⟩
    subst He
    wp_apply Sys.readAt.wp_proof s dv conf c $$ [] as %r %Hr
    · iframe #
    obtain ⟨na, hna, hmem⟩ := node_at cfg hcfg conf Hok r Hr
    have hNn := Hok.1
    simp only [craq_dist.Deployment.nn] at hNn
    have hb : 0 ≤ sint.Z r ∧ sint.Z r < sint.Z dv.Nodes'.len := by constructor <;> word
    rw [ite_eq_left hb]
    icases ownSlice_elem_acc (sint.Z r) na.val dv.Nodes' DFrac.discard
      (craq_dist.DeployCfg.cfgD.nodes.map craq_dist.NodeAddrs.val) hb.1
      (by rw [show (sint.Z r).toNat = uint.nat r by word, List.getElem?_map, hna]; rfl)
      $$ Hns with ⟨#Hna, -⟩
    icases (NodeAddrs.NodeAddrs_access_load_RPC (GF := GF) _ na.val DFrac.discard).access_strict
      $$ Hna with ⟨Hf, -⟩
    wp_auto
    (try rw [show (craq_dist.NodeAddrs.val na).RPC' = na.rpc from rfl])
    wp_bind (App (Val #(methods e.ty go!"Connect" e.v)) (Val #na.rpc))
    iapply Hconn $$ %na.rpc [] 
    · ipureintro; exact hmem
    inext
    iintro %err Herr
    icases Herr with (⟨%Herr, #Hnc⟩ | #Herr)
    · subst Herr
      wp_auto
      unfold isNodeClient
      icases Hnc with ⟨%e', ⟨%He', -⟩, #Hm⟩
      cases He'
      icases Hm with ⟨-, -, -, -, #HR, -, -, -, #HC⟩
      wp_bind (App (Val #(methods e.ty go!"Read" e.v)) (Val #k))
      iapply HR $$ %_ %_ %_ %hi HAU
      inext
      iintro %k' %vsl %err2 Herr2
      wp_auto
      wp_bind (App (Val #(methods e.ty go!"Close" e.v)) (Val #()))
      iapply HC
      inext
      iintro %err3
      icases Herr2 with (⟨%Herr2, %xv, %σ, Hv, ⟨%o', %Ho', HΨ⟩, %Hσ⟩ |
        ⟨%Herr2, %σ, ⟨%o', %Ho', HΨ⟩, %Hσ⟩ | %Herr2)
      · subst Herr2
        wp_auto
        wp_apply wp_bytes_to_string $$ [Hv] as Hv
        · iexact Hv
        iapply HΦ
        unfold opPost
        ileft
        iexists o'
        iframe HΨ
        ipureintro
        rw [Hσ] at Ho'
        rcases o' with (_ | ⟨w, hw⟩) | _ <;> simp only [liftOut, isPut, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, KvOutput.got.injEq, Option.map_none,
          Option.map_some, reduceCtorEq, Option.some.injEq] at Ho'
        subst Ho'
        rfl
      · subst Herr2
        wp_auto
        iapply HΦ
        unfold opPost
        ileft
        iexists o'
        iframe HΨ
        ipureintro
        rw [Hσ] at Ho'
        rcases o' with (_ | ⟨w, hw⟩) | _ <;> simp only [liftOut, isPut, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, KvOutput.got.injEq, Option.map_none,
          Option.map_some, reduceCtorEq] at Ho'
        rfl
      · obtain ⟨hnil, hnf, hns | ⟨msg, rfl⟩⟩ := Herr2
        · cases err2 with
          | nil => exact absurd rfl hnil
          | ok e2 =>
          have hty := hns e2 rfl
          wp_auto
          simp only [hty, ↓reduceIte, decide_false]
          wp_auto
          iapply HΦ
          unfold opPost
          iright
          ipureintro; rfl
        · have hmsg : msg ≠ notFoundMsg := fun h => hnf (by rw [h])
          wp_auto
          have hmsg' : decide (msg = notFoundMsg) = false := decide_eq_false hmsg
          unfold notFoundMsg at hmsg'
          rw [hmsg']
          wp_auto
          iapply HΦ
          unfold opPost
          iright
          ipureintro; rfl
    · ihave #Herrₐ := models_lab.errPlain_errAny _ $$ Herr
      unfold models_lab.errAny
      icases Herrₐ with ⟨%e2, %He2, -⟩
      subst He2
      wp_auto
      iapply HΦ
      unfold opPost
      iright
      ipureintro; rfl
  · -- a put
    rw [slotUpd_write _ rfl]
    ihave HAU := lin_opAU cfg.γ _ Ψ $$ Hupd
    wp_auto
    wp_apply wp_NewCC cfg as %cc Hcc
    · isplitr
      · iexact Hrdy
      · iexact Hctx
    unfold freshCoordClient
    icases Hcc with ⟨%e, %He, Hconn⟩
    subst He
    (try wp_auto)
    rw [Hco, ← hcfg.1]
    wp_bind (App (Val #(methods e.ty go!"Connect" e.v)) (Val #cfg.cAddr))
    iapply Hconn
    inext
    iintro %err Herr
    icases Herr with (⟨%Herr, #Hcc⟩ | #Herr)
    · subst Herr
      wp_auto
      unfold isCoordClient
      icases Hcc with ⟨%e', %He', #Hm⟩
      cases He'
      icases Hm with ⟨-, #HW, #HC, -⟩
      wp_apply wp_string_to_bytes as %bsl ⟨Hbsl, -⟩
      wp_bind (App (App (Val #(methods e.ty go!"Write" e.v)) (Val #k)) (Val #bsl))
      iapply HW $$ %_ %_ %_ %_ %_ %_ %hi Hbsl HAU
      inext
      iintro %err2 Herr2
      wp_auto
      wp_bind (App (Val #(methods e.ty go!"Close" e.v)) (Val #()))
      iapply HC
      inext
      iintro %err3
      icases Herr2 with (⟨%Herr2, -, HR⟩ | #Herr2)
      · subst Herr2
        wp_auto
        iapply HΦ
        unfold putReceipt opPost
        ileft
        icases HR with ⟨%o', %Ho', HΨ⟩
        iexists o'
        iframe HΨ
        ipureintro
        rcases o' with (_ | v) | _ <;> simp only [liftOut, isPut, Option.isNone_none,
          Option.isNone_some, Bool.and_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          reduceCtorEq, ite_true] at Ho' ⊢
        rfl
      · ihave #Herr2ₐ := models_lab.errPlain_errAny _ $$ Herr2
        unfold models_lab.errAny
        icases Herr2ₐ with ⟨%e2, %He2, -⟩
        subst He2
        wp_auto
        iapply HΦ
        unfold opPost
        iright
        ipureintro; rfl
    · ihave #Herrₐ := models_lab.errPlain_errAny _ $$ Herr
      unfold models_lab.errAny
      icases Herrₐ with ⟨%e2, %He2, -⟩
      subst He2
      wp_auto
      iapply HΦ
      unfold opPost
      iright
      ipureintro; rfl

/-- `s.remove(rs)`: each removal asked of the coordinator (`RemoveNode`, any address). -/
theorem Sys.remove.wp_proof [LogSpecs GF]
    (wp_NewCC : netrpc.wp_NewCoordinatorClient.spec (GF := GF))
    (cfg : Cfg GF) (hcfg : cfgOf cfg) (s : Loc) (dv : Deployment) (conf : Conf) (rs : GoSlice)
    (rl : List removal) :
    {{ isPkgInit (PROP := IProp GF) kpkg ∗ craqCtx cfg ∗ rpcReady ∗ sysOk s dv conf ∗
        rs ↦* rl ∗ ⌜remsOk conf rl⌝ }}
      (App (Val (s @!! go.GoType.PointerType Sys.ty @!! go!"remove")) (Val #rs))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hctx, #Hrdy, #Hs, Hrs, %Hrl⟩
  ihave #Hnp : isPkgInit (PROP := IProp GF) pkg_id.github_com.despreston.go_craq.transport.netrpc $$ []
  · iPkgInit
  ihave #Hlog : (isPkgInit (PROP := IProp GF) pkg_id.log) $$ []
  · iPkgInit
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hrs
  unfold sysOk
  icases Hs with ⟨#Hsd, #Hd, #HN, #HL, #HR, %Hok, #Hmu⟩
  ihave #Hsd2 := Hsd
  icases (Deployment.Deployment_access_load_Nodes (GF := GF) _ dv DFrac.discard).access_strict
    $$ Hsd with ⟨#HdN, -⟩
  icases (Deployment.Deployment_access_load_Coordinator (GF := GF) _ dv DFrac.discard).access_strict
    $$ Hsd2 with ⟨#HdC, -⟩
  ihave #Hd' := Hd
  iunfold craq_dist.deployRepr at Hd'
  icases Hd' with ⟨%Hco, #Hns, -⟩
  ihave %Hln := ownSlice_len _ _ _ $$ Hns
  rw [List.length_map] at Hln
  ihave #Hc2 := Hctx
  iunfold craqCtx at Hc2
  icases Hc2 with ⟨-, %Hss, -⟩
  ihave HI : (∃ (j : w64) (rv : removal),
      "i" ∷ i_ptr ↦ j ∗ "r" ∷ r_ptr ↦ rv ∗ "Hrs" ∷ rs ↦* rl ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z rs.len⌝ : IProp GF) $$ [i r Hrs]
  · iexists W64 0, _
    iframe
    ipureintro; refine ⟨by word, by word⟩
  wp_for HI
  wp_if_destruct
  · simp only [Hj.1, Hif, _root_.and_self, ↓reduceIte]
    list_elem rl (sint.nat j) as e
    wp_apply wp_load_slice_index rs (sint.Z j) rl _ e Hj.1 $$ [Hrs] with Hrs
    · iframe; ipureintro; exact He_lookup
    (try wp_auto)
    ihave %Hrnn := typedPointsto_not_null _ _ _ $$ r
    icases typedPointsto_split _ _ _ $$ r with r
    try simp only [TypedPointsto.typedPointstoDef]
    icases r with ⟨Client, Node, After, -⟩
    ihave HJ : ("Client" ∷ r_ptr.[removal, go!"Client"] ↦ e.Client' ∗
        "Node" ∷ r_ptr.[removal, go!"Node"] ↦ e.Node' ∗
        "After" ∷ r_ptr.[removal, go!"After"] ↦ e.After' : IProp GF) $$ [Client Node After]
    · iframe
    wp_for HJ
    icases Hmu with ⟨%γHmu, #Hmu⟩
    wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hi⟩
    unfold endedInv
    icases Hi with ⟨%n, Hn⟩
    wp_auto
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hn]
    · iexists _; iframe
    wp_if_destruct
    · wp_for_post
      wp_apply wp_digits as %ds -
      wp_bind (App (Val (GoInstruction (CompositeLiteral (go.SliceType (go.InterfaceType [])))))
        (Val (LiteralValueV _)))
      iapply wp_slice_literal (V := GoInterface) (t := go.InterfaceType [])
      wp_auto
      isplitl []
      · ipureintro; rfl
      iintro %args_sl ⟨Hargs, -⟩
      wp_apply LogSpecs.wp_Println _ _ _ $$ [Hargs]
      · iframe
        iapply argOks_of_wf _ (fmt.ArgsWf.cons_string _ _ fmt.ArgsWf.nil)
      iintro -
      wp_auto
      have hre : remOk conf e := Hrl.2 e (List.mem_of_getElem? He_lookup)
      unfold remOk at hre
      wp_apply wp_NewCC cfg as %cc Hcc
      · isplitr
        · iexact Hrdy
        · iexact Hctx
      unfold freshCoordClient
      icases Hcc with ⟨%ec, %He, Hconn⟩
      subst He
      (try wp_auto)
      rw [Hco, ← hcfg.1]
      wp_bind (App (Val #(methods ec.ty go!"Connect" ec.v)) (Val #cfg.cAddr))
      iapply Hconn
      inext
      iintro %err Herr
      icases Herr with (⟨%Herr, #Hcc⟩ | #Herr)
      · subst Herr
        wp_auto
        unfold isCoordClient
        icases Hcc with ⟨%e', %He', #Hm⟩
        cases He'
        icases Hm with ⟨-, -, #HC, #HRN⟩
        obtain ⟨na, hna, hmem⟩ := node_at cfg hcfg conf Hok e.Node' hre.1
        have hNn := Hok.1
        simp only [craq_dist.Deployment.nn] at hNn
        have hb : 0 ≤ sint.Z e.Node' ∧ sint.Z e.Node' < sint.Z dv.Nodes'.len := by
          constructor <;> word
        rw [ite_eq_left hb]
        icases ownSlice_elem_acc (sint.Z e.Node') na.val dv.Nodes' DFrac.discard
          (craq_dist.DeployCfg.cfgD.nodes.map craq_dist.NodeAddrs.val) hb.1
          (by rw [show (sint.Z e.Node').toNat = uint.nat e.Node' by word, List.getElem?_map, hna]; rfl)
          $$ Hns with ⟨#Hna, -⟩
        icases (NodeAddrs.NodeAddrs_access_load_RPC (GF := GF) _ na.val DFrac.discard).access_strict
          $$ Hna with ⟨Hf, -⟩
        wp_auto
        (try rw [show (craq_dist.NodeAddrs.val na).RPC' = na.rpc from rfl])
        wp_bind (App (Val #(methods ec.ty go!"RemoveNode" ec.v)) (Val #na.rpc))
        iapply HRN $$ %_ %_ %(Hss.2.2.2.2 _ hmem)
        inext
        iintro %err4 -
        wp_auto
        wp_bind (App (Val #(methods ec.ty go!"Close" ec.v)) (Val #()))
        iapply HC
        inext
        iintro %err5
        wp_auto
        wp_for_post
        iframe
        iexists j + W64 1, e
        iframe
        isplitl [Client Node After]
        · iapply typedPointsto_combine _ _ _ Hrnn
          simp only [TypedPointsto.typedPointstoDef]
          iframe
        ipureintro; refine ⟨by word, by word⟩
      · ihave #Herrₐ := models_lab.errPlain_errAny _ $$ Herr
        unfold models_lab.errAny
        icases Herrₐ with ⟨%e2, %He2, -⟩
        subst He2
        wp_auto
        wp_for_post
        iframe
        iexists j + W64 1, e
        iframe
        isplitl [Client Node After]
        · iapply typedPointsto_combine _ _ _ Hrnn
          simp only [TypedPointsto.typedPointstoDef]
          iframe
        ipureintro; refine ⟨by word, by word⟩
    · wp_apply time.wp_Sleep
      wp_for_post
      simp only [named]
      iframe
  · (try wp_auto)
    iapply HΦ
    itrivial

/-- `newSys(d, c)`: client machine `c`'s `Sys`, once its configuration arrived; the codec is
registered (`rpcReady`); its removals run in a goroutine. -/
theorem newSys.wp_proof [LogSpecs GF]
    (wp_awaitConf : awaitConf.spec (GF := GF) (hG := hG))
    (wp_SetCodec : net.rpc.SetCodec.spec (GF := GF) (hG := hG))
    (wp_NewCC : netrpc.wp_NewCoordinatorClient.spec (GF := GF))
    (cfg : Cfg GF) (hcfg : cfgOf cfg) (v : Deployment) (c : Nat) (ca : craq_dist.ClientAddrs)
    (hca : craq_dist.DeployCfg.cfgD.clients[c]? = some ca) :
    {{ isPkgInit (PROP := IProp GF) kpkg ∗ craq_dist.deployRepr v craq_dist.DeployCfg.cfgD ∗
        craqCtx cfg ∗ codecFresh ∗ rpcEnv ∗
        addrProto (Gg := hG.goose_globalGS) ca.conf confProto confProto }}
      (App (App (Val (@! github_com.despreston.go_craq.examples.craqnet.newSys)) (Val #v))
        (Val #(W64 (c : Int))))
    {{ (s : Loc), RET #s; ∃ conf, sysOk s v conf ∗ rpcReady }} := by
  have hWF := craq_dist.DeployCfg.cfgWF
  have hcl : c < craq_dist.DeployCfg.cfgD.clients.length := (List.getElem?_eq_some_iff.1 hca).1
  have hnn := hWF.nn_le
  simp only [craq_dist.Deployment.nn, craq_dist.maxNodes] at hnn
  wp_start as ⟨#Hd, #Hctx, Hcf, #Hre, #Ha⟩
  ihave #Hd' := Hd
  iunfold craq_dist.deployRepr at Hd'
  icases Hd' with ⟨%Hco, #Hns, #Hcs⟩
  ihave %Hln := ownSlice_len _ _ _ $$ Hns
  ihave %Hlc := ownSlice_len _ _ _ $$ Hcs
  rw [List.length_map] at Hln Hlc
  wp_auto
  wp_apply (wp_make_conf_chan (uint.nat (W64 (craq_dist.DeployCfg.cfgD.nodes.length : Int))))
    as %ch ⟨%γch, #Hbag⟩
  have hb : 0 ≤ sint.Z (W64 (c : Int)) ∧ sint.Z (W64 (c : Int)) < sint.Z v.Clients'.len := by
    constructor <;> word
  rw [ite_eq_left hb]
  icases ownSlice_elem_acc (sint.Z (W64 (c : Int))) ca.val v.Clients' DFrac.discard
    (craq_dist.DeployCfg.cfgD.clients.map craq_dist.ClientAddrs.val) hb.1
    (by rw [show (sint.Z (W64 (c : Int))).toNat = c by word, List.getElem?_map, hca]; rfl)
    $$ Hcs with ⟨#Hca, -⟩
  icases (ClientAddrs.ClientAddrs_access_load_Conf (GF := GF) _ ca.val DFrac.discard).access_strict
    $$ Hca with ⟨Hf, -⟩
  wp_auto
  have hlw : v.Nodes'.len = W64 (craq_dist.DeployCfg.cfgD.nodes.length : Int) := by word
  wp_apply wp_fork $$ [Hf]
  · rw [hlw]
    wp_apply wp_awaitConf ca.conf _ γch ch $$ [] as %hf
    · iframe #
    exact hf.elim
  wp_apply wp_recv_msg _ γch ch $$ [] as %m Hm
  · iframe #
  wp_apply Register.wp_proof wp_SetCodec $$ [Hcf] as #Hcs'
  · iframe
  iStructNamed «$r0»
  iStructNamed conf
  unfold msgOk
  icases Hm with ⟨%Hcok, %rl, Hrl, %Hrok⟩
  have hcok : confOk craq_dist.DeployCfg.cfgD.nn m.conf' := by
    have h : uint.nat (W64 (craq_dist.DeployCfg.cfgD.nodes.length : Int)) =
        craq_dist.DeployCfg.cfgD.nn := by
      simp only [craq_dist.Deployment.nn]; word
    rw [h] at Hcok; exact Hcok
  ipersist d
  ipersist N
  ipersist Late
  ipersist ReadTail
  iapply fupd_wp
  imod sync.init_Mutex (endedInv «$r0_ptr») ⊤ _ $$ mu [ended] with #Hmu
  · inext; unfold endedInv; iexists _; iexact ended
  imodintro
  ihave #Hsys : sysOk «$r0_ptr» v m.conf' $$ []
  · unfold sysOk
    iframe #
    ipureintro; exact hcok
  ihave #Hrdy : rpcReady $$ []
  · unfold rpcReady
    isplitr
    · iPkgInit
    iframe Hcs' Hre
  wp_apply wp_fork $$ [Hrl]
  · wp_apply Sys.remove.wp_proof wp_NewCC cfg hcfg «$r0_ptr» v m.conf' m.rs' rl $$ [Hrl]
    · iframe #
      iframe
      ipureintro; exact Hrok
    ipureintro; first | rfl | simp
  iapply HΦ
  iexists m.conf'
  iframe #

theorem Client.wp_proof [LogSpecs GF]
    (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_awaitConf : awaitConf.spec (GF := GF) (hG := hG))
    (wp_SetCodec : net.rpc.SetCodec.spec (GF := GF) (hG := hG))
    (wp_NewNC : netrpc.wp_NewNodeClient.spec (GF := GF))
    (wp_NewCC : netrpc.wp_NewCoordinatorClient.spec (GF := GF))
    (wp_Codec : Codec.spec (GF := GF) (hG := hG))
    (wp_ServeClient : github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient.spec
      (GF := GF) (hG := hG) (I := KIn) (O := KOut)) :
    Client.spec (GF := GF) (hG := hG) := by
  intro cfg c v hcfg hc
  have hc' : c < craq_dist.DeployCfg.cfgD.clients.length := hc
  have hWF := craq_dist.DeployCfg.cfgWF
  obtain ⟨ca, hca⟩ : ∃ ca, craq_dist.DeployCfg.cfgD.clients[c]? = some ca :=
    ⟨_, List.getElem?_eq_getElem hc⟩
  have hgc : (craq_dist.DeployCfg.cfgD.clients.map craq_dist.ClientAddrs.conf).getD c [] = ca.conf := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hca]; rfl
  have hgs : craq_dist.DeployCfg.cfgD.serveAddrs.getD c [] = ca.serve := by
    unfold craq_dist.Deployment.serveAddrs
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hca]; rfl
  rw [hgc, hgs]
  wp_start as ⟨#Hd, #Hctx, Hcf, #Hre, #Hcfa, #Hra, #Hmap⟩
  ihave #Hd' := Hd
  iunfold craq_dist.deployRepr at Hd'
  icases Hd' with ⟨%Hco, -, #Hcs⟩
  ihave %Hlc := ownSlice_len _ _ _ $$ Hcs
  rw [List.length_map] at Hlc
  ihave #Hrp : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_WellFormed v _ $$ []
  · iframe #
  rw [decide_eq_true hWF]
  (try iintro -)
  wp_auto
  wp_if_destruct
  · exfalso; simp only [craq_dist.Deployment.nc] at hc; word
  wp_apply newSys.wp_proof wp_awaitConf wp_SetCodec wp_NewCC cfg hcfg v c ca hca $$ [Hcf]
    as %s ⟨%conf, #Hs, #Hrdy⟩
  · iframe; iframe #
  ipersist s
  ipersist c
  ipersist newClient
  ipersist opc
  have hb : 0 ≤ sint.Z (W64 (c : Int)) ∧ sint.Z (W64 (c : Int)) < sint.Z v.Clients'.len := by
    simp only [craq_dist.Deployment.nc] at hc; constructor <;> word
  rw [ite_eq_left hb]
  icases ownSlice_elem_acc (sint.Z (W64 (c : Int))) ca.val v.Clients' DFrac.discard
    (craq_dist.DeployCfg.cfgD.clients.map craq_dist.ClientAddrs.val) hb.1
    (by rw [show (sint.Z (W64 (c : Int))).toNat = c by word, List.getElem?_map, hca]; rfl)
    $$ Hcs with ⟨#Hca, -⟩
  icases (ClientAddrs.ClientAddrs_access_load_Serve (GF := GF) _ ca.val DFrac.discard).access_strict
    $$ Hca with ⟨Hf, -⟩
  wp_auto
  (try rw [show (craq_dist.ClientAddrs.val ca).Serve' = ca.serve from rfl])
  wp_apply (wp_Codec cfg.γ) as %cd #Hcd
  wp_apply attempt.wp_proof as %d -
  wp_apply wp_ServeClient (RBase.svc (Gg := hG.goose_globalGS) (kvR cfg.γ)) _ _ _ _ cd d
    (fun sys => iprop(⌜sys = interface.mkOk (go.GoType.PointerType Sys.ty) #s⌝)) $$ [] as ⟨⟩
  iframe #
  isplit
  · iapply codecOk_wireOk $$ Hcd
  isplit
  · -- the operation
    iapply opMaybe_svcOp
    iapply opMaybe_ofValues
    unfold opMaybeV
    iintro %sys %i %Ψ
    iintro !> %Φr ⟨%Hsys, Hupd, -⟩ HΦr
    subst Hsys
    wp_auto
    rw [ivK_inOf i]
    wp_auto
    wp_apply op.wp_proof wp_NewNC wp_NewCC cfg hcfg s v conf (W64 (c : Int)) i Ψ $$ [Hupd] as %o Ho
    · iframe #
      iframe
    wp_apply Sys.end.wp_proof s v conf $$ []
    · iframe #
    iapply HΦr
    isplitr
    · ipureintro; rfl
    unfold opPost
    icases Ho with (⟨%o', %Ho', HΨ⟩ | %Ho)
    · ileft
      iexists o'
      iframe HΨ
      ipureintro; exact Ho'
    · iright
      ipureintro; subst Ho; rfl
  · -- the client's system: its `Sys`
    iintro %Φr HΦr
    wp_auto
    iapply HΦr
    ipureintro; rfl

/-! ## The orchestrator -/

theorem pendN_craq : (↑pendN : CoPset) ⊆ ⊤ \ craqEop := by
  intro p hp
  have h1 := nclose_subseteq (nroot.@"remote") "pend" p hp
  rw [LawfulSet.mem_diff]
  refine ⟨CoPset.mem_full, ?_⟩
  unfold craqEop craqN craqNodeN
  rw [LawfulSet.mem_union]
  rintro (h | h)
  · exact ndot_ne_disjoint nroot (show "remote" ≠ "craq" by decide) p ⟨h1, h⟩
  · exact ndot_ne_disjoint nroot (show "remote" ≠ "craq_node" by decide) p ⟨h1, h⟩

theorem lintestN_craq :
    (↑EtcdGrove.lintest.lintestN : CoPset) ⊆ ⊤ \ (craqEop ∪ ↑pendN) := by
  intro p hp
  change p ∈ (↑(nroot.@"lintest") : CoPset) at hp
  rw [LawfulSet.mem_diff, LawfulSet.mem_union, not_or]
  refine ⟨CoPset.mem_full, ?_, ?_⟩
  · unfold craqEop craqN craqNodeN
    rw [LawfulSet.mem_union]
    rintro (h | h)
    · exact ndot_ne_disjoint nroot (show "lintest" ≠ "craq" by decide) p ⟨hp, h⟩
    · exact ndot_ne_disjoint nroot (show "lintest" ≠ "craq_node" by decide) p ⟨hp, h⟩
  · intro h
    have h1 := nclose_subseteq (nroot.@"remote") "pend" p h
    exact ndot_ne_disjoint nroot (show "lintest" ≠ "remote" by decide) p ⟨hp, h1⟩

theorem pendCtx_kvS (γ : CraqNames) (γp : PendNames) :
    pendCtx (Gg := hG.goose_globalGS) (kvR γ) (kvS0 (GF := GF)) γp =
      pendCtx (Gg := hG.goose_globalGS) (kvR γ) (kvS (GF := GF)) γp := rfl

theorem pendLib_kvS (γp : PendNames) :
    pendLib (Gg := hG.goose_globalGS) (kvS0 (GF := GF)) γp (kvS0 (GF := GF)).M.init =
      pendLib (Gg := hG.goose_globalGS) (kvS (GF := GF)) γp (kvS (GF := GF)).M.init := rfl

/-- `serveAddrs(d)`: a new slice of the clients' serve addresses. -/
theorem serveAddrs.wp_proof (v : Deployment) (D : craq_dist.Deployment) :
    {{ isPkgInit (PROP := IProp GF) kpkg ∗ craq_dist.deployRepr v D }}
      (App (Val (@! github_com.despreston.go_craq.examples.craqnet.serveAddrs)) (Val #v))
    {{ (sl : GoSlice), RET #sl; sl ↦* D.serveAddrs }} := by
  wp_start as #Hd
  iunfold craq_dist.deployRepr at Hd
  icases Hd with ⟨-, -, #Hc⟩
  ihave %Hlc := ownSlice_len _ _ _ $$ Hc
  rw [List.length_map] at Hlc
  wp_auto
  ihave HI : (∃ (k : Nat) (mv : ClientAddrs) (asl : GoSlice),
      "i" ∷ i_ptr ↦ W64 k ∗ "c" ∷ c_ptr ↦ mv ∗ "Hasp" ∷ as_ptr ↦ asl ∗
      "Has" ∷ asl ↦* (D.clients.take k).map craq_dist.ClientAddrs.serve ∗
      "Hcap" ∷ ownSliceCap GoString asl (DFrac.own 1) ∗
      "%Hk" ∷ ⌜k ≤ D.clients.length⌝ : IProp GF)
    $$ [i c «as»]
  · iexists 0, _, slice.nil
    iframe
    isplitl []
    · simp only [List.take_zero, List.map_nil]
      iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_nil
    ipureintro
    omega
  wp_for HI
  wp_if_destruct
  · have hk : k < D.clients.length := by word
    have hc : sint.Z (W64 (k : Int)) < sint.Z v.Clients'.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨mm, hmm⟩ : ∃ mm, D.clients[k]? = some mm := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply (wp_load_slice_index v.Clients' (sint.Z (W64 (k : Int)))
      (D.clients.map craq_dist.ClientAddrs.val) DFrac.discard mm.val h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk, List.getElem?_map, hmm]; rfl
    wp_apply wp_slice_literal (V := GoString) [mm.serve]
    isplitr
    · ipureintro; rfl
    iintro %csl ⟨Hcsl, -⟩
    wp_apply (wp_slice_append asl _ _ [mm.serve] (DFrac.own 1)) $$ [Has Hcap Hcsl] as %asl2 ⟨Has, Hcap, -⟩
    · iframe
    have hwk : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
      rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]
    wp_for_post
    iframe
    iexists (k + 1), _, asl2
    rw [hwk, List.take_add_one, hmm, Option.toList_some, List.map_append]
    iframe
    ipureintro
    exact hk
  · have hkl : k = D.clients.length := by word
    subst hkl
    rw [List.take_length]
    iapply HΦ
    rw [show D.serveAddrs = D.clients.map craq_dist.ClientAddrs.serve from rfl]
    iexact Has

/-- **Orch**, from `remote.Check`'s spec, with its premises on the store `kvR γ` and its model
`kvS` (`ModelDefs.lean`'s `kvS_pendDec`, `kvR_encOut_inj`). -/
theorem Orch.wp_proof
    (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_configure : configure.spec (GF := GF) (hG := hG))
    (wp_Model : Model.spec (GF := GF) (hG := hG))
    (wp_Codec : Codec.spec (GF := GF) (hG := hG))
    (wp_gens : gens.spec (GF := GF) (hG := hG))
    (wp_Check : github_com.mit_pdos.etcd_grove.examples.lib.remote.Check.spec (GF := GF) (hG := hG)
      (St := St) (I := KIn) (O := KOut)) :
    Orch.spec (GF := GF) (hG := hG) := by
  intro γ γp v hrb
  have hWF := craq_dist.DeployCfg.cfgWF
  have hnc := hWF.nc_le
  have hnc1 := hWF.nc_pos
  have hnn1 := hWF.nn_pos
  simp only [craq_dist.Deployment.nc, craq_dist.Deployment.nn, craq_dist.maxClients] at hnc hnc1 hnn1
  rw [pendCtx_kvS, pendLib_kvS]
  wp_start as ⟨#Hd, #Hra, #Hmap, #Hpend, Hlib, #Hcp, Hbud⟩
  ihave %Hlen := craq_dist.deployRepr_lens v _ $$ Hd
  ihave #Hcc : context.isClosedchanInit (GF := GF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  wp_auto
  wp_apply wp_WellFormed v _ $$ []
  · iframe #
  rw [decide_eq_true hWF]
  (try iintro -)
  wp_auto
  obtain ⟨hl1, hl2, hl3, hl4⟩ := Hlen
  simp only [craq_dist.Deployment.nc, craq_dist.Deployment.nn] at hl1 hl3
  have hN1 : 1 ≤ uint.Z v.Nodes'.len := by word
  have hC1 : 1 ≤ uint.Z v.Clients'.len := by word
  wp_apply choose.wp_proof v.Nodes'.len hN1 as %conf %Hconf
  wp_apply plan.wp_proof _ conf Hconf v.Clients'.len hC1 as %rs ⟨%rl, Hrs, %Hpl⟩
  wp_apply wp_configure v _ _ conf rs rl _ $$ [Hrs] as Hrs
  · iframe #
    iframe
    ipureintro; exact ⟨Hconf, planOk_len Hpl⟩
  wp_apply time.wp_Sleep
  wp_apply wp_Model as %m #Hm
  wp_apply serveAddrs.wp_proof v _ $$ [] as %addrs Haddrs
  · iframe #
  iapply fupd_wp
  imod ownSlice_persist _ _ _ $$ Haddrs with #Haddrs
  imodintro
  wp_apply (wp_Codec γ) as %cd #Hcd
  wp_apply wp_gens v.Clients'.len (by word) as %g #Hg
  ihave #Hrand : isPkgInit (PROP := IProp GF) pkg_id.math.rand $$ []
  · iPkgInit
  wp_apply math.rand.wp_Intn_pos (W64 6) (by decide) as %x %Hx
  wp_apply attempt.wp_proof as %d -
  ihave %Hal := ownSlice_len _ _ _ $$ Haddrs
  rw [craq_dist.Deployment.length_serveAddrs] at Hal
  obtain ⟨hal1, hal2⟩ := Hal
  simp only [craq_dist.Deployment.nc] at hal1
  have hlen' : sint.Z addrs.len < 2 ^ 31 := by word
  have hops : sint.Z (W64 1 + x) ≤ 6 := by word
  have hmul : sint.Z addrs.len * sint.Z (W64 1 + x) < 2 ^ 60 := by
    have h0 : 0 ≤ sint.Z addrs.len := by word
    have := Int.mul_le_mul_of_nonneg_left hops h0
    omega
  ihave #Hm' := EtcdGrove.lintest.isModel_const kvS m $$ Hm
  wp_apply wp_Check (kvR γ) (EtcdGrove.lintest.LinFam.const kvS) (kvR.vals γ).dec γp m addrs
    craq_dist.DeployCfg.cfgD.serveAddrs cd g (W64 1 + x) d
    pendN_craq lintestN_craq (PendDecV.toF (kvS_pendDec γ)) (kvR_encOut_inj γ) (fun st => kvR_timeless γ st) hrb
    hlen' (by word) hmul
    18 (by simp only [readTries]; word) $$ [Hlib Hbud]
  · iframe #
    iframe Hlib Hbud
    iapply (show EtcdGrove.lintest.genSpec (GF := GF) g (fun i => iprop(∃ x : KIn, ⌜i = ivK x⌝)) ⊢
        EtcdGrove.lintest.genSpec (GF := GF) g
          (fun x => iprop(∃ i, (kvR (Gg := hG.goose_globalGS) γ).ivAt x i)) from .rfl)
    iexact Hg
  iapply HΦ
  itrivial

end proof

end github_com.despreston.go_craq.examples.craqnet
end Perennial
