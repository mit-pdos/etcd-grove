/-
Lean-first (no Rocq counterpart).

# #68 H2b: the traced deployment's start (helper tp, 2026-11-30)

What `hraft_antithesis_robust_nocrash`'s start allocates and hands every machine
(`notes/hraft-antithesis-h2-refinement.md` §9, "Helper tp"), over the protocols' part (`Start.lean`, helper mg)
and the machines' vocabulary (`ServerDefs`, `OrchDefs`, `CollDefs`, `DrawDefs`; helper sv):

* **the start's choices** (`antT`): the kit's names `K` (every size's protocol the run's one, `K.γs _ = γg`:
  the configuration fixed, every server a bootstrap voter), the report protocol's context `antAC` (the σ link
  `lkC`), raft's hooks `antHooks` (the tracer's network hooks, **the election hooks** (`LawCh.elect`: the role mirror) and **the image
  hooks** `antAr`/`antCl` under `antN`, `ant_imgLaw`'s), and the rest (each server's report state and role
  ghost too, after helper rp's role protocol), which only the tracer's caller laws constrain, **chosen by the laws'
  prover** (`LawCh`: raft's election hooks `elect`, raft's per-request hooks, the wire's annotations, the request in
  flight, the store wrappers' evidence, the link's mask);
* **the remaining hypothesis** `antSrvLaws.law` (one `Prop`): after the start's names, the laws' prover picks
  `LawCh` (with each server's first request-in-flight content), and from the drawn report protocol's invariant
  and raft's, every server's tracer caller laws (`antRcLaws`: `srvLaws` but raft's image law, proved here by
  `ant_imgLaw`). Helpers rw and rf are proving it;
* **the arm** (`ant_srvArm`, `srvArm`'s proof): raft's arm (`core.raft_arm_at_img`) inside the report
  protocol's invariant, which holds the client's quarter of the image: a bootstrap voter's image is `img0`
  before and after (its stores' term and vote are the bootstrapped ones);
* **the start** (`hraft_ant_start`): remote's and the kit's client state (as the kit's start), the protocols'
  names (`antPre_start`), the rpc world (`antSSOf`: the traced transport's `RaftRPC` and the kit's `API` at the
  server addresses, the report service at the collector's), the listeners, the kit's draw invariant (`drawInv`,
  undrawn), and **the traced draw's invariant** (`antDraw`): its draw (`ant_draw_deploy`, the kit's draw moved
  to the whole cluster with its tokens, `frInv_initE`, `clusterQ_linStep`, the laws) made by whichever machine first
  has two receipts; each machine's claim on it.
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.Start
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.TracerInv
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.ServerDefs
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.OrchDefs
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.Proto.Hooks
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Sync
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.Start

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.antithesis

open EtcdGrove EtcdGrove.HraftTrace EtcdGrove.HraftAnt EtcdGrove.HraftCheck EtcdGrove.HraftSim
  EtcdGrove.HraftCollect
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.hashicorp.raft github_com.hashicorp.raft.gprot github_com.hashicorp.raft.proto
open github_com.hashicorp.raft.examples.hraftnet (HCluster clusterAPI apiSvcK sidOf sidsUpTo bootSrvs chosen srvsOf
  drawInv drawTok shareTok drawN keysMap bigSepM_keysMap seqs0 seqs0_split seqBound_seqs0 rpcLis_set_all
  srvA_idx srvA_getD clients_getD regR regS HIn orchBud clusterPre idInv seqOwn cluster_start clusterFC frInv_initE
  clusterQ_linStep range'_get drawInv_alloc sidsUpTo_nodup sidsUpTo_ne_nil sidsUpTo_length sidOf_mem_sidsUpTo
  srvsOkIn_bootSrvs srvVoters_bootSrvs)
open github_com.hashicorp.raft.examples.hraftnet.rpctransport (raftSvc svcName)

attribute [local instance] GooseGlobalGS.gooseInvGS

/-! ## The start's choices -/

/-- **What the tracer's caller laws' prover chooses** (`antSrvLaws.law`), after the start's names: the facts
raft's election hooks `elect` (helper lcd: the role mirror, the pending observation, the synced flag), raft's per-request hooks (`req`,
`flight`, `done`), the wire's annotations `wa`, the tracer's request-in-flight content `flightR`, each
server's report state `R` and role last reported `roleR` (helper tp, after helper rp's role protocol: the
deployment's `antRV`/`antRoleR` and its role invariant `roleSI` are the prover's to set up), the store
wrappers' evidence `fired` and the σ link's mask (`AntCtx`'s). -/
structure LawCh (GF : BundledGFunctors) [GooseExts] where
  /-- (helper lcd) raft's election hooks (the role mirror, the pending observation, the synced flag) -/
  elect : ElectHooks GF
  req : SID → NetMsg → IProp GF
  flight : SID → NetMsg → IProp GF
  done : SID → NetMsg → SpscNames → Bool → Nat → IProp GF
  wa : SID → ChanAnn GF
  flightR : SID → Loc → IProp GF
  /-- (helper rxd) each server's tracer's null cell's token -/
  cellR : SID → Option SpscNames → IProp GF
  /-- each server's report state (the sink's `R`) and its role last reported (`roleMu`'s content) -/
  R : SID → Nat → IProp GF
  roleR : SID → GoString → IProp GF
  fired : SID → Write → IProp GF
  linkMask : CoPset
  /-- what the prover keeps of its choices, persistent (its laws' premise, `SrvT.ext`) -/
  ext : IProp GF
  /-- (helper lw) per server, what the prover allocates its per-raft-context state from (`SrvT.rcInit`) -/
  rcInit : SID → IProp GF
  /-- (#68 H2b, helper fm) the wire carries nothing about a response channel (`ChanAnn.ch`: the kit's
  transport hands raft's requests on with it, `rpctransport.isTrans`) -/
  wa_ch : ∀ j m γc, ⊢ (wa j).ch m γc
  /-- (#68 H2b, helper hc: F1) the wire's error answers give nothing back (`ChanAnn.back`: the kit's transport
  hands a heartbeat to raft's handler with it, `rpctransport.isTrans`) -/
  wa_back : ∀ j m γc, ⊢ (wa j).back m γc
  /-- (#68 H2b, helper rxa) the response channel's token (`NetHooks.chan`) and the tie of raft's pending-write
  name (`NetHooks.tie`) -/
  chan : SID → NetMsg → SpscNames → IProp GF
  tie : SID → GName → IProp GF
  /-- (#68 H2b, helper he: FC2) the tie of raft's commit index ghost (`NetHooks.tieC`) -/
  tieC : SID → GName → IProp GF

/-- The start's ghost names: raft's protocol `γg`, the report protocol's `γ`, the arm slots `γa`. -/
structure AntNm where
  γg : GNames
  γ : AntNames
  γa : SID → GName

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]
variable [tsem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]

/-- **The deployment's raft hooks**: the tracer's network hooks (`tracerHooks`, no snapshot), the
election hooks `ch.elect`, and the image hooks of `ant_imgLaw` (`antAr`, `antCl`, under
the report protocol's namespace). -/
abbrev antHooks (γ : AntNames) (γa : SID → GName) (ch : LawCh GF) : RaftHooks GF :=
  { tracerHooks γ ch.req ch.flight ch.done ch.chan ch.tie ch.tieC with
    elect := ch.elect
    img := { N := antN, ar := antAr γa, cl := antCl γa, wb := antWb γ, N_disj := by unfold antN; solve_ndisj } }

/-- The report protocol's context of the run (`antCtxOf` at the deployment's checker configuration). -/
abbrev antAC (D : hraft_ant.Deployment) (N : AntNm) (ch : LawCh GF) (h : N.γg.cfgFixed = true) :
    AntCtx GF :=
  antCtxOf N.γ (hraft_ant.checkCfg D) N.γg N.γa ch.fired ch.linkMask h

/-- **The start's choices the servers share** (`SrvT`): the kit's names, the report protocol's context,
the hooks, the wire's annotations, each server's report state (`antRV`), role ghost and request in
flight. -/
abbrev antT (K : HCluster GF) (D : hraft_ant.Deployment) (N : AntNm) (ch : LawCh GF)
    (h : N.γg.cfgFixed = true) : SrvT GF :=
  ⟨K, antAC D N ch h, antHooks N.γ N.γa ch, ch.wa, ch.R, ch.roleR, ch.flightR, ch.cellR, ch.ext, ch.rcInit⟩

/-- **Server `i`'s first tracer state, from the prover** (one-shot): from its tracer's halves of the report
protocol at the draw (its view at `bootV`, its slot idle at `0`, its arm slot empty), the report state at `0`, the
role `follower` reported, no request in flight, (helper lw) and the per-raft-context step's piece `rcInit`; (helper
fa) its half of the FSM position at `0` (the other half is the traced FSM's, `srvPiece`). -/
def chInit (N : AntNm) (ch : LawCh GF) (i : SID) : IProp GF :=
  iprop(viewH N.γ i (HraftSim.bootV N.γg.g) ∗ slotH N.γ i 0 false ∗ armH N.γa i none ∗
      monoNatAuthOwn (N.γ.tk i) (1 : Qp).half 0 ∗ appH N.γ i 0 ∗
      dghostVar (N.γ.tie i) (DFrac.own 1) (none : Option GName) ∗ cellH N.γ i none ∗ frH N.γ i ∗ trX N.γ i ∗
      epX N.γ i -∗
    ch.R i 0 ∗ ch.roleR i go!"follower" ∗ (ch.flightR i null ∗ ch.cellR i none) ∗ ch.rcInit i ∗ ch.elect.role i stFollower ∗
      ch.elect.ready i)

/-- **The tracer's caller laws at server `j`** (`srvLaws` but raft's image law, which `ant_imgLaw` proves). -/
def antRcLaws (T : SrvT GF) (j : w64) : IProp GF :=
  iprop(□ ∀ rc : RCtx GF, ⌜rc.hk = T.hk ∧ rc.ownSS = tracer.noSnapsOwn ∧ rc.snapP = T.snapP ∧ rc.pvd = !T.ac.cfg.preVote⌝ -∗
      ∃ Qb : IProp GF, bootLaw (tcOf T j rc) (bootP T.γ.g) (T.rcInit (sidOf j)) Qb ∗
        (Qb -∗ srvCrashTok rc -∗ srvDurInvRaw T.γ rc (sidOf j) -∗ |={⊤}=> rcLaws T j rc ∗
          rc.hk.elect.pvSt (sidOf j) none ∗ rc.hk.elect.tnSt (sidOf j) false))

instance antRcLaws_persistent (T : SrvT GF) (j : w64) : Persistent (antRcLaws T j) := by
  unfold antRcLaws; infer_instance

theorem srvLaws_split (T : SrvT GF) (j : w64) :
    imgLaw T.γ T.hk tracer.noSnapsOwn (sidOf j) ∗ antRcLaws T j ⊢ srvLaws T j := by
  iintro ⟨#H1, #H2⟩
  unfold srvLaws
  iunfold antRcLaws at H2
  isplitr
  · iexact H1
  · iexact H2

end defs

/-- **The remaining hypothesis** (the tracer's caller laws, helpers rw and rf): at any well-formed
deployment `D`, kit names `K` (its run's protocol `N.γg`, `RunNames`) and start's names `N`, the laws' prover
chooses `LawCh` (a fancy update: it may allocate ghost state, kept persistently in `ch.ext`), with each
server's first tracer state from its halves of the report protocol (`chInit`), and, **at every heap** (the laws
mention heap-local points-to, so they are stated at each machine's heap, not converted from the start's), from the drawn report protocol's invariant and raft's, every server's caller
laws `antRcLaws`. -/
def antSrvLaws.law : Prop :=
  ∀ {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
    [GoGlobalContext] [hG : HeapGS HasLC.hasLC GF] [go.Semantics] [NetProtoGS]
    [github_com.hashicorp.raft.Assumptions] [github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
    [ReceiptBoundLe GF (2 ^ 62)]
    (K : HCluster GF) (D : hraft_ant.Deployment) (N : AntNm) (h : RunNames D N.γg),
    hraft_ant.wellFormed D → D.cluster = K.D → N.γg = K.γs K.D.ns → N.γg.cp = antCp →
    ⊢ |={⊤}=> ∃ ch : LawCh GF, ([∗list] i ∈ N.γg.srvs, chInit (hG := hG) N ch i) ∗ □ ch.ext ∗
      ⌜∀ j o, ch.elect.pvSt j o = pvStA N.γ j o⌝ ∗
      ⌜∀ (Lexts : Exts.LocalGS _ GooseInterp.interps GF) (Lenv : GoString → GoString) (Lheap : NaHeapGS Loc val GF) (Lgs : GoStateGS GF)
          (Lthr : ThreadGS GF) (Lcr : CrashGS GF) (j : Nat), 1 ≤ j → j ≤ K.D.ns →
        (antInv (hG := heapAt (hG := hG) Lexts Lenv Lheap Lgs Lthr Lcr) (antAC (hG := hG) D N ch h.2.2.2) ∗
          gprot.Inv (hG := heapAt (hG := hG) Lexts Lenv Lheap Lgs Lthr Lcr) N.γg ∗ □ ch.ext ⊢
          antRcLaws (hG := heapAt (hG := hG) Lexts Lenv Lheap Lgs Lthr Lcr) (antT (hG := hG) K D N ch h.2.2.2)
            (W64 ((j : Nat) : Int)))⌝

/-! ## Pure facts of the run -/

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

theorem sidsUpTo_get (n j : Nat) (hj : 1 ≤ j ∧ j ≤ n) :
    (sidsUpTo n)[j - 1]? = some (sidOf (W64 (j : Int))) := by
  unfold sidsUpTo
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some]
  congr 3
  omega

/-- The run's first configuration is the whole cluster. -/
theorem runNames_dec (D : hraft_ant.Deployment) (hD : hraft_ant.wellFormed D) (γg : GNames)
    (hγ : RunNames D γg) : γg.cv γg.g.data = γg.srvs := by
  obtain ⟨hs, hg, hcv, -⟩ := hγ
  have hns : D.cluster.ns ≤ 255 := hD.1.ns_le
  have hn0 : 1 ≤ D.cluster.ns ∧ D.cluster.ns ≤ D.cluster.ns := ⟨hD.1.ns_pos, Nat.le_refl _⟩
  rw [hcv, hg, hs]
  show cfgDec (sidsUpTo D.cluster.ns) (encodeServers (bootSrvs D.cluster.ns)) = sidsUpTo D.cluster.ns
  rw [cfgDec_encode _ _ (srvsOkIn_bootSrvs D.cluster.ns D.cluster.ns hn0 (by omega)), srvVoters_bootSrvs]

theorem sstBoot_term : curTermD sstBoot = 1 := by
  have h1 : sstBoot.ints.lookup (go!"CurrentTerm" : List w8) = some (W64 1) := by
    unfold sstBoot; simp
  unfold curTermD; rw [h1]; rfl

theorem sstBoot_cand : candD sstBoot = [] := by
  unfold candD sstBoot; simp

/-- A bootstrap voter's image after the arm: `img0` again. -/
theorem img0_boot (m : Img) (cv : List w8 → List SID) (g : proto.Entry) (i : SID) (hm : m = img0 cv g i)
    (hi : i ∈ cv g.data) : ({ m with ub := curTermD sstBoot, sc := candD sstBoot } : Img) = m := by
  subst hm
  rw [sstBoot_term, sstBoot_cand]
  unfold img0 initSrv
  rw [if_pos hi]

theorem viewToks_boot (i : SID) (g : PEntry) : viewToks i (HraftSim.bootV g) = [] := by
  unfold viewToks HraftSim.bootV
  simp [follower, leader]

end pure

/-! ## The arm, the pieces, the laws -/

section pieces
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]
variable [tsem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

theorem receipt_zero' : ⊢ receipt (GF := GF) 0 := by
  unfold receipt
  iexists []
  isplitr
  · ipureintro; rfl
  · unfold receiptToks; iempintro

/-- **Server `j`'s arm** (`srvArm`), at any heap: raft's arm (`raft_arm_at_img`) inside the report protocol's
invariant, whose σ link holds the client's quarter of `j`'s image; raft's quarter is the bootstrapped image
`img0`, so both quarters are `img0` and stay so (the stores' term and vote are the bootstrapped ones). Generic in
the start's choices `T` (its link `lkC`, its run's protocol), so that the start can state it at every machine's
heap (`srvArmP`). -/
theorem ant_srvArm (T : SrvT GF) (γa : SID → GName) (D : hraft_ant.Deployment) (hD : hraft_ant.wellFormed D)
    (hT : RunNames D T.γ) (hids : T.ac.ids = T.γ.srvs) (hlk : T.ac.lk = lkC T.ac.γ T.ac.γg T.ac.ids γa)
    (j : Nat) (hj : 1 ≤ j ∧ j ≤ D.cluster.ns) :
    antInv T.ac ∗ gprot.Inv T.γ ⊢ srvArm T (W64 (j : Int)) := by
  iintro ⟨#Hai, #HI⟩
  have hdec := runNames_dec D hD T.γ hT
  have hns : D.cluster.ns ≤ 255 := hD.1.ns_le
  have hnd : T.ac.ids.Nodup := by rw [hids, hT.1]; exact sidsUpTo_nodup _ (by omega)
  have hi : sidOf (W64 (j : Int)) ∈ T.ac.ids := by rw [hids, hT.1]; exact sidOf_mem_sidsUpTo j _ hj
  have hin : sidOf (W64 (j : Int)) ∈ T.γ.cv T.γ.g.data := by rw [hdec, ← hids]; exact hi
  unfold srvArm
  iintro %rc0 %dn %hhk Hvac Hdn
  unfold antInv
  imod inv_acc_timeless (E := ⊤) (N := antN) (by simp) $$ Hai with ⟨HX, Hclose⟩
  unfold antBody
  icases HX with ⟨%X, HX⟩
  ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, #Hlb, Hl, Hnodes⟩ := (antAt_lk T.ac γa hlk X).1 $$ HX
  unfold lkC
  icases Hl with ⟨%M, Hq, %hM, Harm⟩
  ihave ⟨Hqi, Hqcl⟩ := sids_acc T.ac.ids hnd (sidOf (W64 (j : Int))) hi
    (fun i => imgQ (GF := GF) T.ac.γg i (M i)) $$ Hq
  imod (raft_arm_at_img T.γ (sidOf (W64 (j : Int))) (E := ⊤ \ ↑antN) (by unfold gprotN antN; solve_ndisj)
      rc0 dn (freshDur T.γ.cv T.γ.g (sidOf (W64 (j : Int))) sstBoot)
      (img0 T.γ.cv T.γ.g (sidOf (W64 (j : Int)))) (M (sidOf (W64 (j : Int)))))
    $$ [HI Hvac Hdn Hqi] with ⟨H1, Hctok, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, Hq', %hMi⟩
  · iframe HI Hvac Hdn Hqi
  ihave Hq := Hqcl $$ %(fun i => imgQ (GF := GF) T.ac.γg i (M i)) %(fun _ _ => rfl) [Hq']
  · simp only
    rw [show (freshDur T.γ.cv T.γ.g (sidOf (W64 (j : Int))) sstBoot).D = sstBoot from rfl,
      img0_boot _ _ _ _ rfl hin, hMi]
    iexact Hq'
  imod Hclose $$ [Hcoll Htok Hcp Hall Hlb Hq Harm Hnodes] with -
  · iexists X
    iapply (antAt_lk T.ac γa hlk X).2
    iframe Hcoll Htok Hcp Hall Hlb Hnodes
    try (isplitr; · ipureintro; exact hp)
    unfold lkC
    iexists M
    iframe Hq Harm
    ipureintro; exact hM
  imodintro
  unfold armedRes
  iframe H1 Hctok H3 H4 H5 H6 H7 H8 H9 H10 H11 H12

/-- **Server `j`'s piece of the draw** (`srvPiece`), from its package of the drawn protocols (`antSrvPkg`) and
the prover's first tracer state (`chInit`). -/
theorem ant_piece (K : HCluster GF) (D : hraft_ant.Deployment) (N : AntNm)
    (ch : LawCh GF) (h : RunNames D N.γg) (j : Nat) :
    antSrvPkg (antAC D N ch h.2.2.2) N.γa (sidOf (W64 (j : Int))) ∗ chInit N ch (sidOf (W64 (j : Int))) ⊢
    srvPiece (antT K D N ch h.2.2.2) (W64 (j : Int)) := by
  iintro ⟨Hpkg, Hini⟩
  unfold antSrvPkg
  icases Hpkg with ⟨#Hisrv, Hown, Hdur, Htc, Hlc, Hcc, Hq, Hv, Hs, Ha, Hbt, Hap, Htie, Hcel, Hfr, Htx, Hepx⟩
  ihave ⟨Hap1, Hap2⟩ := (ghostVar_split_half (N.γ.app (sidOf (W64 (j : Int)))) 1 (0 : Nat)).1 $$ Hap
  unfold chInit
  ihave ⟨HR, Hro, Hfl, HrcI, Hmir, Hrdy⟩ := Hini $$ [Hv Hs Ha Hbt Hap1 Htie Hcel Hfr Htx Hepx]
  · iframe Hv Hs Ha Hbt Htie Hcel Hfr Htx Hepx; unfold appH; iexact Hap1
  ihave Hap2 : appH N.γ (sidOf (W64 (j : Int))) 0 $$ [Hap2]
  · unfold appH; iexact Hap2
  unfold srvPiece
  dsimp only [antT, antAC, antHooks, SrvT.γ]
  iframe Hisrv Hown Hdur Htc Hlc Hcc Hq Hfl HR Hro HrcI Hap2 Hmir Hrdy

/-- **Server `j`'s laws** (`srvLaws`), at any heap: raft's image law (`ant_imgLaw`: the image hooks inside the
report protocol's invariant) and the tracer's caller laws (`antRcLaws`). Generic in `T`, as `ant_srvArm`. -/
theorem ant_srvLaws (T : SrvT GF) (γa : SID → GName) (hids : T.γ.srvs = T.ac.ids)
    (hlk : T.ac.lk = lkC T.ac.γ T.ac.γg T.ac.ids γa) (hN : T.hk.img.N = antN) (har : T.hk.img.ar = antAr γa)
    (hcl : T.hk.img.cl = antCl γa) (hwb : T.hk.img.wb = antWb T.ac.γ)
    (hpv : ∀ j o, T.hk.elect.pvSt j o = pvStA T.ac.γ j o) (k : Nat) (j : w64) (hik : T.ac.ids[k]? = some (sidOf j)) :
    antInv T.ac ∗ gprot.Inv T.γ ∗ antRcLaws T j ⊢ srvLaws T j := by
  iintro ⟨#Hai, #HI, #Hrc⟩
  iapply srvLaws_split
  isplitl []
  · iapply (ant_imgLaw T.ac γa hlk hids sim_madeH sim_sync T.hk hN har hcl hwb hpv
      tracer.noSnapsOwn (fun lat => by unfold tracer.noSnapsOwn; iintro %hl; ipureintro; exact hl) k
      (sidOf j) hik)
    iframe Hai HI
  · iexact Hrc

theorem pkg_isSrv (ac : AntCtx GF) (γa : SID → GName) (i : SID) :
    antSrvPkg ac γa i ⊢ isSrv ac.γg i ∗ antSrvPkg ac γa i := by
  unfold antSrvPkg
  iintro ⟨#H1, H⟩
  iframe H1 H

theorem sids_range' (n : Nat) (F : SID → IProp GF) :
    ([∗list] i ∈ sidsUpTo n, F i) ⊢ [∗list] j ∈ List.range' 1 n, F (sidOf (W64 ((j : Nat) : Int))) := by
  unfold sidsUpTo
  rw [BigSepL.bigSepL_map, List.range'_eq_map_range, BigSepL.bigSepL_map]
  refine BigSepL.bigSepL_mono (fun {k x} _ => ?_)
  show F (sidOf (W64 ((x + 1 : Nat) : Int))) ⊢ F (sidOf (W64 ((1 + x : Nat) : Int)))
  rw [Nat.add_comm]

theorem sids_range'_of (l : List SID) (n : Nat) (hl : l = sidsUpTo n) (F : SID → IProp GF) :
    ([∗list] i ∈ l, F i) ⊢ [∗list] j ∈ List.range' 1 n, F (sidOf (W64 ((j : Nat) : Int))) := by
  subst hl; exact sids_range' n F

end pieces

/-! ## The start -/

section start
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]
variable [tsem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]
variable [csem : github_com.hashicorp.raft.examples.antithesis.collector.Assumptions]

/-- The kit's names of the run: every size's protocol the run's one `γg`. -/
abbrev antK (D : hraft_ant.Deployment) (hD : hraft_ant.wellFormed D) (γg : GNames) (hcp : γg.cp = antCp)
    (γc : GName) (g : hraftnet.KG) (fr : GName) (W : net.rpc.RpcWorld GF) (sh : GName) : HCluster GF :=
  ⟨D.cluster, hD.1, γc, fun _ => γg, g, fr, W, sh, fun _ d hd => by rw [hcp]; exact hd⟩

/-- **The world's services**, of the start's choices `T0`: at server `j`'s address the traced transport's
`RaftRPC` (`raftSvcT`) and the kit's `API`; at the collector's the report service; nothing else. -/
def antSSOf (T0 : SrvT GF) (D : hraft_ant.Deployment) (a svc : GoString) : Option (net.rpc.MethodSpec GF) :=
  if a ∈ T0.K.D.srvA then
    (if svc = svcName then some (raftSvcT T0 (T0.K.D.srvA.idxOf a + 1))
     else if svc = go!"API" then some (apiSvcK T0.K) else none)
  else if a = D.collector then (if svc = go!"Collector" then some (collSvc (antProto T0.ac)) else none)
  else none

theorem antSS_of (T0 T : SrvT GF) (D : hraft_ant.Deployment) (hW : T.K.W.SS = antSSOf T0 D)
    (hD : T0.K.D = T.K.D) (hraft : ∀ j, raftSvcT T0 j = raftSvcT T j) (hapi : apiSvcK T0.K = apiSvcK T.K) :
    antSS T := by
  intro j svc h1 h2
  rw [hW]
  unfold antSSOf
  obtain ⟨hm, hi⟩ := srvA_idx T.K.D T.K.hD.srvA_nodup j ⟨h1, h2⟩
  rw [hD, if_pos hm, hi, hraft, hapi]

theorem collSS_of (T0 : SrvT GF) (D : hraft_ant.Deployment) (W : net.rpc.RpcWorld GF)
    (hW : W.SS = antSSOf T0 D) (hnot : D.collector ∉ T0.K.D.srvA) : collSS (antProto T0.ac) W D.collector := by
  intro svc
  rw [hW]
  unfold antSSOf
  rw [if_neg hnot, if_pos rfl]

/-- What the draw makes known (persistent): raft's invariant, the kit's draw at the whole cluster and its
servers, the FSMs' frontier invariant and law, the report protocol's invariant, the prover's `ext`. -/
def drawPs (T : SrvT GF) : IProp GF :=
  iprop(gprot.Inv T.γ ∗ chosen T.K.γc T.K.D.ns ∗ srvsOf T.K T.K.D.ns ∗ hraftnet.service.frInv T.γ T.fc ∗
    hraftnet.service.linStep T.γ T.fc ∗ antInv T.ac ∗ □ T.ext)

instance drawPs_persistent (T : SrvT GF) : Persistent (drawPs T) := by
  unfold drawPs; infer_instance

/-- The draw's pieces: the collector's (`0`, `collector.New`'s ghost), server `k`'s (`srvPiece`). -/
def drawQ (T : SrvT GF) (D : hraft_ant.Deployment) : Nat → IProp GF := fun k =>
  if k = 0 then (antProto T.ac).G (List.replicate D.cluster.ns (W64 0, W64 0)) { state := init0 (hraft_ant.checkCfg D) }
  else srvPiece T (W64 (k : Int))

/-- The draw's claimants: the collector (`0`) and the servers. -/
abbrev drawKs (n : Nat) : List Nat := 0 :: List.range' 1 n

theorem drawKs_nodup (n : Nat) : (drawKs n).Nodup :=
  List.nodup_cons.2 ⟨by simp [List.mem_range'_1], List.nodup_range'⟩

theorem drawKs_get (n j : Nat) (hj : 1 ≤ j ∧ j ≤ n) : (drawKs n)[j]? = some j := by
  unfold drawKs
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [List.getElem?_cons_succ]
  have := range'_get n (j' + 1) hj
  simpa using this

/-- **The draw** (whichever machine first has a credit and two receipts): raft's invariant and the report
protocol's (`ant_draw_deploy`), the kit's draw moved to the whole cluster (its tokens kept in it), the FSMs'
frontier (`frInv_initE`, `clusterQ_linStep`), the laws, and every piece. -/
theorem ant_drawn (D : hraft_ant.Deployment) (hD : hraft_ant.wellFormed D) (N : AntNm) (ch : LawCh GF)
    (h : RunNames D N.γg) (hcp : N.γg.cp = antCp) (γc : GName) (g : hraftnet.KG) (fr : GName)
    (W : net.rpc.RpcWorld GF) (sh γt : GName) :
    £ 1 ∗ receipt 2 ∗ drawInv (antK D hD N.γg hcp γc g fr W sh) ∗ □ ch.ext ∗
      opsAuth N.γg ∅ ∗ allocPre N.γg ∗
      antPre N.γ N.γa N.γg.srvs (List.replicate D.cluster.ns (W64 0, W64 0)) (init0 (hraft_ant.checkCfg D))
        (HraftSim.bootV N.γg.g) ∗
      ([∗list] i ∈ N.γg.srvs, chInit N ch i) ∗
      clusterPre g ∗ monoListAuthOwn (A := proto.Entry) fr 1 [] ∗ drawTok (antK D hD N.γg hcp γc g fr W sh) ∗
      ([∗list] j ∈ List.range' 1 D.cluster.ns, shareTok (antK D hD N.γg hcp γc g fr W sh) j) ⊢
    |={⊤ \ ↑antDrawN}=> drawnSt (drawPs (antT (antK D hD N.γg hcp γc g fr W sh) D N ch h.2.2.2))
      (drawQ (antT (antK D hD N.γg hcp γc g fr W sh) D N ch h.2.2.2) D) γt (drawKs D.cluster.ns) := by
  iintro ⟨Hlc, Hr, #Hdi, #Hext, Hops, Hpre, Hant, Hini, Hkp, Hfr, Ht0, Htoks⟩
  have hns : D.cluster.ns ≤ 255 := hD.1.ns_le
  imod ant_draw_deploy (⊤ \ ↑antDrawN) D hD N.γg N.γ N.γa ch.fired ch.linkMask h $$ [Hpre Hr Hant]
    with ⟨#HI, #Hai, HG, Hpkgs⟩
  · iframe Hpre Hr Hant
  imod frInv_initE (⊤ \ ↑antDrawN) N.γg g fr $$ [HI Hops Hkp Hfr] with #Hfi
  · iframe HI Hops Hkp Hfr
  ihave #Hls0 := clusterQ_linStep (GF := GF) N.γg g fr
  ihave #Hfi1 := (show hraftnet.service.frInv (GF := GF) N.γg (clusterFC N.γg g fr) ⊢
      hraftnet.service.frInv ((antK D hD N.γg hcp γc g fr W sh).γs D.cluster.ns) ((antK D hD N.γg hcp γc g fr W sh).fcs D.cluster.ns)
    from .rfl) $$ Hfi
  ihave #Hfi2 := (show hraftnet.service.frInv (GF := GF) N.γg (clusterFC N.γg g fr) ⊢
      hraftnet.service.frInv (antT (antK D hD N.γg hcp γc g fr W sh) D N ch h.2.2.2).γ
        (antT (antK D hD N.γg hcp γc g fr W sh) D N ch h.2.2.2).fc from .rfl) $$ Hfi
  ihave #Hls := (show hraftnet.service.linStep (GF := GF) N.γg (clusterFC N.γg g fr) ⊢
      hraftnet.service.linStep (antT (antK D hD N.γg hcp γc g fr W sh) D N ch h.2.2.2).γ
        (antT (antK D hD N.γg hcp γc g fr W sh) D N ch h.2.2.2).fc from .rfl) $$ Hls0
  -- the kit's draw, at the whole cluster
  unfold drawInv
  imod (inv_acc (E := ⊤ \ ↑antDrawN) (N := drawN) (by unfold drawN antDrawN; solve_ndisj)) $$ Hdi
    with ⟨Hbody, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hbody with ⟨%m, Ha, Hcase⟩
  icases Hcase with (%Hm | ⟨%n', %Hm, Hd, -, -⟩)
  rotate_left
  · unfold drawTok
    ihave %hv := ghostMapElem_valid_2 _ _ _ _ _ _ $$ Hd Ht0
    exfalso
    have := DFrac.valid_op_own hv.1
    simp at this
  subst Hm
  imod ghost_map_insert_persist (GF := GF) (K := Nat) (V := Nat) 0 D.cluster.ns (by simp) $$ Ha with ⟨Ha, #Hc⟩
  imod Hclose $$ [Ha Ht0 Htoks] with -
  · inext
    iexists _
    iframe Ha
    iright
    iexists D.cluster.ns
    isplitr; · ipureintro; rfl
    iframe Ht0
    isplitr; · iexact Hfi1
    iapply (BigSepL.bigSepL_impl (Φ := fun _ j => shareTok (GF := GF) (antK D hD N.γg hcp γc g fr W sh) j)) $$ Htoks
    imodintro
    iintro %k %j %_ Ht
    iright; iexact Ht
  -- every server's package, by index
  ihave Hpkgs := sids_range'_of N.γg.srvs D.cluster.ns h.1
    (fun i => antSrvPkg (antAC D N ch h.2.2.2) N.γa i) $$ Hpkgs
  ihave Hini := sids_range'_of N.γg.srvs D.cluster.ns h.1 (fun i => chInit N ch i) $$ Hini
  ihave Hpkgs := BigSepL.bigSepL_mono (fun {_ j} _ => pkg_isSrv (antAC D N ch h.2.2.2) N.γa
    (sidOf (W64 ((j : Nat) : Int)))) $$ Hpkgs
  ihave ⟨#Hsv, Hpkgs⟩ := BigSepL.bigSepL_sep_eqv.1 $$ Hpkgs
  imodintro
  unfold drawnSt
  isplitr
  · imodintro
    unfold drawPs
    iframe HI Hai Hfi2 Hls Hext
    isplitr; · unfold chosen; iexact Hc
    unfold srvsOf; iexact Hsv
  unfold drawKs
  iapply BigSepL.bigSepL_cons.2
  isplitl [HG]
  · ileft
    unfold drawQ
    rw [if_pos rfl]
    iexact HG
  ihave Hall := BigSepL.bigSepL_sep_eqv.2 $$ [Hpkgs Hini]
  · iframe Hpkgs Hini
  iapply (BigSepL.bigSepL_impl) $$ Hall
  imodintro
  iintro %k %j %hk ⟨Hp, Hi⟩
  have hj : 1 ≤ j ∧ j ≤ D.cluster.ns := by
    have := List.mem_of_getElem? hk
    simp only [List.mem_range'_1] at this
    omega
  ileft
  unfold drawQ
  rw [if_neg (by omega)]
  iapply ant_piece (antK D hD N.γg hcp γc g fr W sh) D N ch h j
  iframe Hp Hi

/-- Client machine `c`'s share of the start (`antithesis.Client.spec`'s precondition but its packages' facts,
net/rpc's codec and the deployment's value). -/
def antCliShare [ρ : RemoteGS] (K : HCluster GF) (c : Nat) : IProp GF :=
  iprop(⌜clusterAPI K⌝ ∗ drawInv K ∗ idInv K.g ∗ seqOwn K.g c 1 ∗
    ([∗list] a ∈ K.D.srvA, net.rpc.rpcAddr (Gg := hG.goose_globalGS) K.W a) ∗
    remoteAddr (Gg := hG.goose_globalGS) (regR K.g.st) (K.D.clients.getD c go!"") ∗
    ⌜ρ.bud (K.D.clients.getD c go!"") = some orchBud⌝)

/-- The laws' prover's laws, at the kit's names with another rpc world (they do not depend on it). -/
theorem antRcLaws_W (D : hraft_ant.Deployment) (hD : hraft_ant.wellFormed D) (N : AntNm) (ch : LawCh GF)
    (h : N.γg.cfgFixed = true) (hcp : N.γg.cp = antCp) (γc : GName) (g : hraftnet.KG) (fr : GName)
    (W W' : net.rpc.RpcWorld GF)
    (sh : GName) (j : w64) :
    antRcLaws (antT (antK D hD N.γg hcp γc g fr W sh) D N ch h) j ⊢
      antRcLaws (antT (antK D hD N.γg hcp γc g fr W' sh) D N ch h) j := .rfl

/-- The arm of server `j`, at every heap, of the start's choices. -/
theorem ant_srvArmP (D : hraft_ant.Deployment) (hD : hraft_ant.wellFormed D) (N : AntNm) (ch : LawCh GF)
    (h : RunNames D N.γg) (hcp : N.γg.cp = antCp) (γc : GName) (g : hraftnet.KG) (fr : GName)
    (W : net.rpc.RpcWorld GF) (sh : GName) (j : Nat) (hj : 1 ≤ j ∧ j ≤ D.cluster.ns) :
    srvArmP (antT (antK D hD N.γg hcp γc g fr W sh) D N ch h.2.2.2) (W64 (j : Int)) := by
  intro Lexts Lenv Lheap Lgs Lthr Lcr
  exact ant_srvArm (hG := heapAt Lexts Lenv Lheap Lgs Lthr Lcr) _ N.γa D hD h rfl (by with_unfolding_all rfl) j hj

/-- The laws of server `j`, at every heap, of the start's choices, from the prover's (stated at the kit's names
with the first rpc world `W0`). -/
theorem ant_srvLawsP (D : hraft_ant.Deployment) (hD : hraft_ant.wellFormed D) (N : AntNm) (ch : LawCh GF)
    (h : RunNames D N.γg) (hcp : N.γg.cp = antCp) (γc : GName) (g : hraftnet.KG) (fr : GName)
    (W0 W : net.rpc.RpcWorld GF) (sh : GName) (hpvc : ∀ j o, ch.elect.pvSt j o = pvStA N.γ j o)
    (hrc : ∀ (Lexts : Exts.LocalGS _ GooseInterp.interps GF) (Lenv : GoString → GoString) (Lheap : NaHeapGS Loc val GF) (Lgs : GoStateGS GF)
        (Lthr : ThreadGS GF) (Lcr : CrashGS GF) (j : Nat), 1 ≤ j → j ≤ D.cluster.ns →
      (antInv (hG := heapAt Lexts Lenv Lheap Lgs Lthr Lcr) (antAC (hG := hG) D N ch h.2.2.2) ∗
        gprot.Inv (hG := heapAt Lexts Lenv Lheap Lgs Lthr Lcr) N.γg ∗ □ ch.ext ⊢
        antRcLaws (hG := heapAt Lexts Lenv Lheap Lgs Lthr Lcr) (antT (hG := hG) (antK D hD N.γg hcp γc g fr W0 sh) D N ch h.2.2.2)
          (W64 ((j : Nat) : Int))))
    (j : Nat) (hj : 1 ≤ j ∧ j ≤ D.cluster.ns) :
    srvLawsP (antT (antK D hD N.γg hcp γc g fr W sh) D N ch h.2.2.2) (W64 (j : Int)) := by
  intro Lexts Lenv Lheap Lgs Lthr Lcr
  have h1 : (antInv (hG := heapAt Lexts Lenv Lheap Lgs Lthr Lcr) (antAC (hG := hG) D N ch h.2.2.2) ∗
      gprot.Inv (hG := heapAt Lexts Lenv Lheap Lgs Lthr Lcr) N.γg ∗ □ ch.ext ⊢
      antRcLaws (hG := heapAt Lexts Lenv Lheap Lgs Lthr Lcr) (antT (hG := hG) (antK D hD N.γg hcp γc g fr W sh) D N ch h.2.2.2)
        (W64 ((j : Nat) : Int))) := (hrc Lexts Lenv Lheap Lgs Lthr Lcr j hj.1 hj.2).trans .rfl
  iintro ⟨#Hai, #HI, #Hext⟩
  iapply (ant_srvLaws (hG := heapAt Lexts Lenv Lheap Lgs Lthr Lcr) _ N.γa rfl (by with_unfolding_all rfl) rfl (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) (by with_unfolding_all rfl) (fun j o => by have := hpvc j o; with_unfolding_all exact this) (j - 1) (W64 (j : Int))
    (by show N.γg.srvs[j - 1]? = _; rw [h.1]; exact sidsUpTo_get _ j hj))
  iframe Hai HI
  iapply h1
  iframe Hai HI Hext

set_option maxHeartbeats 400000 in
/-- **The traced deployment's start**, at a well-formed deployment `D`, given the tracer's caller laws
(`antSrvLaws.law`): remote's and the kit's client state, the protocols' names, the rpc world, the
listeners, the kit's draw invariant and the traced draw's, and every machine's share. -/
theorem hraft_ant_start (HL : antSrvLaws.law) (D : hraft_ant.Deployment) (hD : hraft_ant.wellFormed D) :
    ⊢ regCtx (Gg := hG.goose_globalGS) -∗
      ([∗list] a ∈ D.cluster.addrs ++ [D.collector], addrUnset (Gg := hG.goose_globalGS) a) ={⊤}=∗
      ∃ (ρ : RemoteGS) (K : HCluster GF) (γp : PendNames) (T : SrvT GF), ⌜K.D = D.cluster ∧ T.K = K⌝ ∗
        orchShare (ρ := ρ) K γp ∗
        ([∗list] c ∈ List.range D.cluster.nc, antCliShare (ρ := ρ) K c) ∗
        ([∗list] j ∈ List.range' 1 D.cluster.ns, antSrvShare T D j) ∗
        collShare (antProto T.ac) T.K.W D := by
  iintro #Hreg Hs
  have hKD : D.cluster.WF := hD.1
  have hns : D.cluster.ns ≤ 255 := hKD.ns_le
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hs, Hcol⟩
  unfold hraft_dist.Deployment.addrs
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hs, Hsc⟩
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hsv, -⟩
  -- remote's and the kit's clients' state
  imod mapCtx_alloc (Gg := hG.goose_globalGS) (I := HIn) ⊤ D.cluster.clients orchBud hKD.clients_nodup
    with ⟨%ρ, %Hρ, #Hmap, Hunits⟩
  imod cluster_start (GF := GF) D.cluster.nc (seqs0 D.cluster.nc) hKD.nc_le (seqBound_seqs0 D.cluster.nc)
    with ⟨%g, -, Hkp, Hst, #Hid, Hseqs⟩
  have hv : ghostVar (GF := GF) (A := hraftnet.service.Reg) g.st (1 : Qp).half [] ⊢
      (regR (GF := GF) (Gg := hG.goose_globalGS) g.st).sysState
        (regR (GF := GF) (Gg := hG.goose_globalGS) g.st).B.init := .rfl
  ihave Hst := hv $$ Hst
  haveI : ∀ st, Timeless ((regR (GF := GF) (Gg := hG.goose_globalGS) g.st).sysState st) :=
    fun st => by unfold regR; infer_instance
  imod pend_alloc (Gg := hG.goose_globalGS) (regR g.st) ⊤ (regS (GF := GF)) rfl $$ Hst
    with ⟨%γp, #Hpend, Hlib⟩
  -- the protocols' names, the roles reported
  imod antPre_start (GF := GF) D hD with ⟨%γg, %γ, %γa, %hγ, %hcp, Hops, Hpre, Hant⟩
  have hnd : γg.srvs.Nodup := by rw [hγ.1]; exact sidsUpTo_nodup _ (by omega)
  -- the kit's draw's names, the share tokens, the traced draw's tokens, the rpc world's connections
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Nat) with ⟨%γc, Hc⟩
  imod mono_list_own_alloc (GF := GF) (A := proto.Entry) [] with ⟨%fr, Hfr, -⟩
  imod ghost_map_alloc (GF := GF) (keysMap (drawKs D.cluster.ns) ()) with ⟨%sh, -, Htoks⟩
  ihave Htoks := bigSepM_keysMap (fun k x => ghostMapElem (GF := GF) (K := Nat) (V := Unit) sh k
    (DFrac.own 1) x) () _ (drawKs_nodup _) $$ Htoks
  icases BigSepL.bigSepL_cons.1 $$ Htoks with ⟨Ht0, Htoks⟩
  imod ghost_map_alloc (GF := GF) (keysMap (drawKs D.cluster.ns) ()) with ⟨%γt, -, Hdts⟩
  ihave Hdts := bigSepM_keysMap (fun k x => ghostMapElem (GF := GF) (K := Nat) (V := Unit) γt k
    (DFrac.own 1) x) () _ (drawKs_nodup _) $$ Hdts
  icases BigSepL.bigSepL_cons.1 $$ Hdts with ⟨Hdt0, Hdts⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := net.rpc.RpcConnNames) with ⟨%γw, Hw⟩
  -- the laws' prover's choices
  imod (HL (antK D hD γg hcp γc g fr ⟨fun _ _ => none, γw, fun _ => [], fun _ => []⟩ sh) D ⟨γg, γ, γa⟩ hγ hD
    rfl rfl hcp) with ⟨%ch, Hfl, #Hext, %hpvc, %hrc⟩
  have hfx : γg.cfgFixed = true := hγ.2.2.2
  -- the rpc world
  obtain ⟨SS, hSS⟩ : ∃ SS, antSSOf (antT (antK D hD γg hcp γc g fr ⟨fun _ _ => none, γw, fun _ => [], fun _ => []⟩ sh) D
      ⟨γg, γ, γa⟩ ch hfx) D = SS := ⟨_, rfl⟩
  have hss : antSS (antT (antK D hD γg hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh) D ⟨γg, γ, γa⟩ ch hfx) :=
    antSS_of _ _ D hSS.symm rfl (fun _ => rfl) rfl
  have hnotc : D.collector ∉ D.cluster.srvA := fun hm => hD.2.2.2 (by
    unfold hraft_dist.Deployment.addrs; exact List.mem_append_left _ (List.mem_append_left _ hm))
  have hcss : collSS (antProto (antAC D ⟨γg, γ, γa⟩ ch hfx)) ⟨SS, γw, fun _ => [], fun _ => []⟩ D.collector :=
    collSS_of (antT (antK D hD γg hcp γc g fr ⟨fun _ _ => none, γw, fun _ => [], fun _ => []⟩ sh) D
      ⟨γg, γ, γa⟩ ch hfx) D ⟨SS, γw, fun _ => [], fun _ => []⟩ hSS.symm hnotc
  imod inv_alloc net.rpc.regN' ⊤ (net.rpc.regInv (Gg := hG.goose_globalGS)
      (⟨SS, γw, fun _ => [], fun _ => []⟩ : net.rpc.RpcWorld GF)) $$ [Hw] with #HregW
  · inext
    unfold net.rpc.regInv
    iexists ∅
    isplitl [Hw]
    · iexact Hw
    iapply BigSepM.bigSepM_empty.2; iempintro
  have hsok : ∀ a ∈ D.cluster.srvA, addrOk a = true ∧ listenOk a = true := fun a ha =>
    ⟨hKD.srvA_ok a ha, by simp [listenOk, hKD.srvA_ok a ha]⟩
  imod rpcLis_set_all (G := hG.goose_globalGS) (⟨SS, γw, fun _ => [], fun _ => []⟩ : net.rpc.RpcWorld GF)
    (fun _ => ⟨rfl, rfl⟩) D.cluster.srvA hsok $$ Hreg HregW Hsv with #Hlis
  have hcok : ∀ a ∈ [D.collector], addrOk a = true ∧ listenOk a = true := by
    intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact ⟨hD.2.2.1, by simp [listenOk, hD.2.2.1]⟩
  imod rpcLis_set_all (G := hG.goose_globalGS) (⟨SS, γw, fun _ => [], fun _ => []⟩ : net.rpc.RpcWorld GF)
    (fun _ => ⟨rfl, rfl⟩) [D.collector] hcok $$ Hreg HregW Hcol with #Hlc
  ihave ⟨#Hlcol, -⟩ := BigSepL.bigSepL_cons.1 $$ Hlc
  ihave #Hra : [∗list] a ∈ D.cluster.srvA, net.rpc.rpcAddr (Gg := hG.goose_globalGS)
      (⟨SS, γw, fun _ => [], fun _ => []⟩ : net.rpc.RpcWorld GF) a $$ []
  · iapply (BigSepL.bigSepL_mono (Φ := fun _ a => net.rpc.rpcLisP (Gg := hG.goose_globalGS)
        (⟨SS, γw, fun _ => [], fun _ => []⟩ : net.rpc.RpcWorld GF) a [] [])
      (Ψ := fun _ a => net.rpc.rpcAddr (Gg := hG.goose_globalGS)
        (⟨SS, γw, fun _ => [], fun _ => []⟩ : net.rpc.RpcWorld GF) a)
      (fun {k a} hk => net.rpc.rpcLisP_addrOk _ a [] []
        (hsok a (List.mem_of_getElem? hk)).1)) $$ Hlis
  ihave #Hrac : net.rpc.rpcAddr (Gg := hG.goose_globalGS)
      (⟨SS, γw, fun _ => [], fun _ => []⟩ : net.rpc.RpcWorld GF) D.collector $$ [Hlcol]
  · unfold net.rpc.rpcAddr
    iapply (net.rpc.rpcLisP_addrOk (Gg := hG.goose_globalGS)
        (⟨SS, γw, fun _ => [], fun _ => []⟩ : net.rpc.RpcWorld GF) D.collector [] [] hD.2.2.1)
    iexact Hlcol
  imod addrs_set_proto (Gg := hG.goose_globalGS) ⊤
    (fun a => reqP (Gg := hG.goose_globalGS) (RBase.svc (regR (Gg := hG.goose_globalGS) g.st)) a)
    (fun _ => repP (Gg := hG.goose_globalGS) (RBase.svc (regR (Gg := hG.goose_globalGS) g.st))) D.cluster.clients
    $$ Hreg Hsc with #Hpc
  ihave #Hrem : [∗list] a ∈ D.cluster.clients, remoteAddr (Gg := hG.goose_globalGS) (regR g.st) a $$ [Hpc]
  · unfold remoteAddr svcAddr; iexact Hpc
  imod drawInv_alloc (antK D hD γg hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh) $$ [Hc] with #Hdi
  · iexact Hc
  ihave Hseqs := seqs0_split g D.cluster.nc $$ Hseqs
  -- the traced draw's invariant
  imod inv_alloc antDrawN ⊤ iprop((£ 1 ∗ ⧗ 2 -∗ |={⊤ \ ↑antDrawN}=>
      drawnSt (drawPs (antT (antK D hD γg hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh) D ⟨γg, γ, γa⟩ ch hfx))
        (drawQ (antT (antK D hD γg hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh) D ⟨γg, γ, γa⟩ ch hfx) D)
        γt (drawKs D.cluster.ns)) ∨
      drawnSt (drawPs (antT (antK D hD γg hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh) D ⟨γg, γ, γa⟩ ch hfx))
        (drawQ (antT (antK D hD γg hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh) D ⟨γg, γ, γa⟩ ch hfx) D)
        γt (drawKs D.cluster.ns))
    $$ [Hops Hpre Hant Hfl Hkp Hfr Ht0 Htoks] with #Hdraw
  · inext
    ileft
    iintro ⟨Hlc1, Hr⟩
    iapply (ant_drawn D hD ⟨γg, γ, γa⟩ ch hγ hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh γt)
    iframe Hlc1 Hr Hdi Hext Hops Hpre Hant Hfl Hkp Hfr
    isplitl [Ht0]; · unfold drawTok; iexact Ht0
    unfold shareTok; iexact Htoks
  ihave #Hdraw' : antDraw (drawPs (antT (antK D hD γg hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh) D
      ⟨γg, γ, γa⟩ ch hfx))
      (drawQ (antT (antK D hD γg hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh) D ⟨γg, γ, γa⟩ ch hfx) D)
      γt (drawKs D.cluster.ns) $$ [Hdraw]
  · unfold antDraw; iexact Hdraw
  imodintro
  iexists ρ, antK D hD γg hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh, γp,
    antT (antK D hD γg hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh) D ⟨γg, γ, γa⟩ ch hfx
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  -- the orchestrator
  isplitl [Hlib Hunits]
  · unfold orchShare adminShare
    iframe Hra Hrem Hmap Hpend Hlib Hunits
    isplitr; · ipureintro; exact antSS_api _ hss
    have hm : (iprop(□ drawPs (antT (antK D hD γg hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh) D ⟨γg, γ, γa⟩ ch hfx)) : IProp GF) ⊢
        iprop(chosen γc D.cluster.ns ∗ srvsOf (antK D hD γg hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh) D.cluster.ns) := by
      iintro #Hp
      unfold drawPs
      icases Hp with ⟨-, #Hch, #Hsv, -⟩
      iframe Hch Hsv
    iapply drawClaim_mono _ _ hm
    iapply antDraw_claimP $$ Hdraw'
  -- the clients
  isplitl [Hseqs]
  · iapply (BigSepL.bigSepL_impl (Φ := fun _ c => seqOwn (GF := GF) g c 1)) $$ Hseqs
    imodintro
    iintro %k %c %hk Hn
    have hc : c < D.cluster.nc := by
      have := List.mem_of_getElem? hk
      simpa using this
    unfold antCliShare
    iframe Hdi Hid Hra Hn
    isplitr; · ipureintro; exact antSS_api _ hss
    isplitr
    · iapply BigSepL.bigSepL_lookup (clients_getD D.cluster c hc) $$ Hrem
    ipureintro
    rw [Hρ, if_pos (List.mem_of_getElem? (clients_getD D.cluster c hc))]
  -- the servers
  isplitl [Hdts]
  · iapply (BigSepL.bigSepL_impl (Φ := fun _ j => ghostMapElem (GF := GF) (K := Nat) (V := Unit) γt j
      (DFrac.own 1) ())) $$ Hdts
    imodintro
    iintro %k %j %hk Ht
    have hj : 1 ≤ j ∧ j ≤ D.cluster.ns := by
      have := List.mem_of_getElem? hk
      simp only [List.mem_range'_1] at this
      omega
    unfold antSrvShare
    isplitr
    · ipureintro
      exact ⟨hss, ⟨rfl, hγ.1, hγ.2.1, hγ.2.2.1, hγ.2.2.2⟩, rfl, hcss,
        ant_srvArmP D hD ⟨γg, γ, γa⟩ ch hγ hcp γc g fr _ sh j hj,
        ant_srvLawsP D hD ⟨γg, γ, γa⟩ ch hγ hcp γc g fr _ _ sh hpvc hrc j hj,
        by simp [antT, antAC, antCtxOf, hraft_ant.checkCfg, EtcdGrove.HraftCheck.newConfig], ch.wa_ch, ch.wa_back, rfl⟩
    iframe Hra Hrac
    isplitr
    · iapply (BigSepL.bigSepL_lookup (Φ := fun _ a => net.rpc.rpcLisP (Gg := hG.goose_globalGS)
        (⟨SS, γw, fun _ => [], fun _ => []⟩ : net.rpc.RpcWorld GF) a [] [])
        (srvA_getD D.cluster j hj)) $$ Hlis
    ihave Hcl := antDraw_claim _ _ γt (drawKs D.cluster.ns) j j (drawKs_get _ j hj) $$ [Ht]
    · iframe Hdraw'; unfold drawTk; iexact Ht
    iapply (drawClaim_mono _ _ ?_) $$ Hcl
    iintro ⟨#Hp, Hq⟩
    unfold drawQ
    rw [if_neg (by omega)]
    iframe Hq
    unfold drawPs
    icases Hp with ⟨#HI, #Hch, -, #Hfi, #Hls, #Hai, #Hext⟩
    imodintro; unfold srvPs; iframe HI Hch Hfi Hls Hai Hext
  -- the collector
  unfold collShare
  iframe Hlcol
  isplitr
  · ipureintro; exact ⟨antProto_laws_of _ simLaws, hcss⟩
  ihave Hcl := antDraw_claim _ _ γt (drawKs D.cluster.ns) 0 0 rfl $$ [Hdt0]
  · iframe Hdraw'; unfold drawTk; iexact Hdt0
  iapply (drawClaim_mono _ _ ?_) $$ Hcl
  iintro ⟨-, Hq⟩
  unfold drawQ
  rw [if_pos rfl]
  iexact Hq

end start


end github_com.hashicorp.raft.examples.antithesis
end Perennial
