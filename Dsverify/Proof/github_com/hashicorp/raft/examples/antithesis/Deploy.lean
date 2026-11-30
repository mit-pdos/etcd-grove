/-
Lean-first (no Rocq counterpart).

# #68 H2b: the traced deployment's start (helper tp, 2026-11-30)

What `hraft_antithesis_robust_nocrash`'s start allocates and hands every machine
(`notes/hraft-antithesis-h2-refinement.md` §9, "Helper tp"), over the protocols' part (`Start.lean`, helper mg)
and the machines' vocabulary (`ServerDefs`, `OrchDefs`, `CollDefs`, `DrawDefs`; helper sv):

* **the start's choices** (`antT`): the kit's names `K` (every size's protocol the run's one, `K.γs _ = γg`:
  the configuration fixed, every server a bootstrap voter), the report protocol's context `antAC` (the σ link
  `lkC`), raft's hooks `antHooks` (the tracer's network hooks, **the role mirror** `antMirror` and **the image
  hooks** `antAr`/`antCl` under `antN`, `ant_imgLaw`'s), each server's report state `antRV` with its role
  ghost (`antRoleR`); and the rest, which only the tracer's caller laws constrain, **chosen by the laws'
  prover** (`LawCh`: the leader facts `LF`, raft's per-request hooks, the wire's annotations, the request in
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
  to the whole cluster with its tokens, `frInv_initE`, `kitQ_linStep`, the laws) made by whichever machine first
  has two receipts; each machine's claim on it.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Start
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerInv
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.ServerDefs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.OrchDefs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Proto.Hooks
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Sync
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.Start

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
open github_com.hashicorp.raft.examples.hraftnet (HK kitAPI apiSvcK sidOf sidsUpTo bootSrvs chosen srvsOf
  drawInv drawTok shareTok drawN keysMap bigSepM_keysMap seqs0 seqs0_split seqBound_seqs0 rpcLis_set_all
  srvA_idx srvA_getD clients_getD regR regS HIn orchBud kitPre idInv seqOwn kit_start kitFC frInv_initE
  kitQ_linStep range'_get drawInv_alloc sidsUpTo_nodup sidsUpTo_ne_nil sidsUpTo_length sidOf_mem_sidsUpTo
  srvsOkIn_bootSrvs srvVoters_bootSrvs)
open github_com.hashicorp.raft.examples.hraftnet.rpctransport (raftSvc svcName)

attribute [local instance] GooseGlobalGS.gooseInvGS

/-! ## The start's choices -/

/-- **What the tracer's caller laws' prover chooses** (`antSrvLaws.law`), after the start's names: the facts
`LF` raft's election gives the role mirror at `Leader` (`antMirror`), raft's per-request hooks (`req`,
`flight`, `done`), the wire's annotations `wa`, the tracer's request-in-flight content `flightR`, the store
wrappers' evidence `fired` and the σ link's mask (`AntCtx`'s). -/
structure LawCh (GF : BundledGFunctors) [GooseExts] where
  LF : SID → IProp GF
  req : SID → NetMsg → IProp GF
  flight : SID → NetMsg → IProp GF
  done : SID → NetMsg → Bool → Nat → IProp GF
  wa : SID → ChanAnn GF
  flightR : SID → Loc → IProp GF
  fired : SID → Write → IProp GF
  linkMask : CoPset

/-- The start's ghost names: raft's protocol `γg`, the report protocol's `γ`, the arm slots `γa`, the roles
reported `γr`. -/
structure AntNm where
  γg : GNames
  γ : AntNames
  γa : SID → GName
  γr : SID → GName

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]
variable [tsem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]

/-- **The deployment's raft hooks**: the tracer's network hooks (`tracerHooks`, no snapshot), the role
mirror `antMirror` over the prover's `LF`, and the image hooks of `ant_imgLaw` (`antAr`, `antCl`, under
the report protocol's namespace). -/
abbrev antHooks (γ : AntNames) (γa : SID → GName) (ch : LawCh GF) : RaftHooks GF :=
  { tracerHooks γ ch.req ch.flight ch.done with
    elect := { role := antMirror ch.LF }
    img := { N := antN, ar := antAr γa, cl := antCl γa, N_disj := by unfold antN; solve_ndisj } }

/-- The report protocol's context of the run (`antCtxOf` at the deployment's checker configuration). -/
abbrev antAC (D : hraft_ant.Deployment) (N : AntNm) (ch : LawCh GF) (h : N.γg.cfgFixed = true) :
    AntCtx GF :=
  antCtxOf N.γ (hraft_ant.checkCfg D) N.γg N.γa ch.fired ch.linkMask h

/-- **The start's choices the servers share** (`SrvT`): the kit's names, the report protocol's context,
the hooks, the wire's annotations, each server's report state (`antRV`), role ghost and request in
flight. -/
abbrev antT (K : HK GF) (D : hraft_ant.Deployment) (N : AntNm) (ch : LawCh GF)
    (h : N.γg.cfgFixed = true) : SrvT GF :=
  ⟨K, antAC D N ch h, antHooks N.γ N.γa ch, ch.wa, antRV (antAC D N ch h) N.γa N.γr, antRoleR N.γr,
    ch.flightR⟩

/-- **The tracer's caller laws at server `j`** (`srvLaws` but raft's image law, which `ant_imgLaw` proves). -/
def antRcLaws (T : SrvT GF) (j : w64) : IProp GF :=
  iprop(□ ∀ rc : RCtx GF, ⌜rc.hk = T.hk ∧ rc.ownSS = tracer.noSnapsOwn ∧ rc.snapP = T.snapP⌝ -∗
      ⌜respLaw rc (sidOf j) ∧ roleLaw T.γ rc (sidOf j)⌝ ∗
      syncLaw (tcOf T j rc) ∗ obsLaw (tcOf T j rc) ∗ bootLaw (tcOf T j rc) rc.ownL rc.ownS ∗
      applyLaw (tcOf T j rc) rc.fsmOwn ∗ txLaws (tcOf T j rc) T.wa ∗ rxLaws (tcOf T j rc) T.wa ∗
      stWriteLaw (tcOf T j rc) (stWin T.γ rc (sidOf j)) (fun op => rc.hk.img.ar (sidOf j) op.w)
        (fun op => rc.hk.img.cl (sidOf j) op.w) ∗
      logWriteLaw (tcOf T j rc) (logWin T.γ rc (sidOf j)) (fun op => rc.hk.img.ar (sidOf j) op.w)
        (fun op => rc.hk.img.cl (sidOf j) op.w) ∗
      logDelLaw (tcOf T j rc) (logWin T.γ rc (sidOf j)) (fun op => rc.hk.img.ar (sidOf j) op.w)
        (fun op => rc.hk.img.cl (sidOf j) op.w))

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
chooses `LawCh` (a fancy update: it may allocate ghost state), with each server's first request-in-flight
content `flightR i null`, and from the drawn report protocol's invariant and raft's, every server's caller
laws `antRcLaws`. -/
def antSrvLaws.law : Prop :=
  ∀ {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
    [GoGlobalContext] [hG : HeapGS HasLC.hasLC GF] [go.Semantics] [NetProtoGS]
    [github_com.hashicorp.raft.Assumptions] [github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
    [ReceiptBoundLe GF (2 ^ 62)]
    (K : HK GF) (D : hraft_ant.Deployment) (N : AntNm) (h : RunNames D N.γg),
    hraft_ant.wellFormed D → D.kit = K.D → N.γg = K.γs K.D.ns →
    ⊢ |={⊤}=> ∃ ch : LawCh GF, ([∗list] i ∈ N.γg.srvs, ch.flightR i null) ∗
      □ (antInv (antAC D N ch h.2.2.2) ∗ gprot.Inv N.γg -∗
        [∗list] j ∈ List.range' 1 K.D.ns, antRcLaws (antT K D N ch h.2.2.2) (W64 ((j : Nat) : Int)))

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
  have hns : D.kit.ns ≤ 255 := hD.1.ns_le
  have hn0 : 1 ≤ D.kit.ns ∧ D.kit.ns ≤ D.kit.ns := ⟨hD.1.ns_pos, Nat.le_refl _⟩
  rw [hcv, hg, hs]
  show cfgDec (sidsUpTo D.kit.ns) (encodeServers (bootSrvs D.kit.ns)) = sidsUpTo D.kit.ns
  rw [cfgDec_encode _ _ (srvsOkIn_bootSrvs D.kit.ns D.kit.ns hn0 (by omega)), srvVoters_bootSrvs]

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

/-- **Server `j`'s arm** (`srvArm`): raft's arm (`raft_arm_at_img`) inside the report protocol's invariant,
whose σ link holds the client's quarter of `j`'s image; raft's quarter is the bootstrapped image `img0`, so
both quarters are `img0` and stay so (the stores' term and vote are the bootstrapped ones). -/
theorem ant_srvArm (K : HK GF) (D : hraft_ant.Deployment) (hD : hraft_ant.wellFormed D) (N : AntNm)
    (ch : LawCh GF) (h : RunNames D N.γg) (j : Nat) (hj : 1 ≤ j ∧ j ≤ D.kit.ns) :
    antInv (antAC D N ch h.2.2.2) ∗ gprot.Inv N.γg ⊢ srvArm (antT K D N ch h.2.2.2) (W64 (j : Int)) := by
  iintro ⟨#Hai, #HI⟩
  have hdec := runNames_dec D hD N.γg h
  have hns : D.kit.ns ≤ 255 := hD.1.ns_le
  have hnd : N.γg.srvs.Nodup := by rw [h.1]; exact sidsUpTo_nodup _ (by omega)
  have hi : sidOf (W64 (j : Int)) ∈ N.γg.srvs := by rw [h.1]; exact sidOf_mem_sidsUpTo j _ hj
  have hin : sidOf (W64 (j : Int)) ∈ N.γg.cv N.γg.g.data := by rw [hdec]; exact hi
  unfold srvArm
  iintro %rc0 %dn %hhk Hvac Hdn
  unfold antInv
  imod inv_acc_timeless (E := ⊤) (N := antN) (by simp) $$ Hai with ⟨HX, Hclose⟩
  unfold antBody
  icases HX with ⟨%X, HX⟩
  ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, #Hlb, Hl, Hnodes⟩ :=
    (antAt_lk (antAC D N ch h.2.2.2) N.γa rfl X).1 $$ HX
  unfold lkC
  icases Hl with ⟨⟨%M, Hq, %hM⟩, Harm⟩
  ihave ⟨Hqi, Hqcl⟩ := sids_acc N.γg.srvs hnd (sidOf (W64 (j : Int))) hi
    (fun i => imgQ (GF := GF) N.γg i (M i)) $$ Hq
  imod (raft_arm_at_img N.γg (sidOf (W64 (j : Int))) (E := ⊤ \ ↑antN) (by unfold gprotN antN; solve_ndisj)
      rc0 dn (freshDur N.γg.cv N.γg.g (sidOf (W64 (j : Int))) sstBoot)
      (img0 N.γg.cv N.γg.g (sidOf (W64 (j : Int)))) (M (sidOf (W64 (j : Int)))))
    $$ [HI Hvac Hdn Hqi] with ⟨H1, -, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, Hq', %hMi⟩
  · iframe HI Hvac Hdn Hqi
  ihave Hq := Hqcl $$ %(fun i => imgQ (GF := GF) N.γg i (M i)) %(fun _ _ => rfl) [Hq']
  · simp only
    rw [show (freshDur N.γg.cv N.γg.g (sidOf (W64 (j : Int))) sstBoot).D = sstBoot from rfl,
      img0_boot _ _ _ _ rfl hin, hMi]
    iexact Hq'
  imod Hclose $$ [Hcoll Htok Hcp Hall Hlb Hq Harm Hnodes] with -
  · iexists X
    iapply (antAt_lk (antAC D N ch h.2.2.2) N.γa rfl X).2
    iframe Hcoll Htok Hcp Hall Hlb Hnodes
    try (isplitr; · ipureintro; exact hp)
    unfold lkC
    isplitl [Hq]
    · iexists M
      isplitl [Hq]; · iexact Hq
      ipureintro; exact hM
    iexact Harm
  imodintro
  unfold armedRes
  iframe H1 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12

/-- **Server `j`'s piece of the draw** (`srvPiece`), from its package of the drawn protocols (`antSrvPkg`),
its role ghost (both halves at `follower`), its first request-in-flight content, and the invariants. -/
theorem ant_piece (K : HK GF) (D : hraft_ant.Deployment) (hD : hraft_ant.wellFormed D) (N : AntNm)
    (ch : LawCh GF) (h : RunNames D N.γg) (j : Nat) (hj : 1 ≤ j ∧ j ≤ D.kit.ns) :
    antInv (antAC D N ch h.2.2.2) ∗ gprot.Inv N.γg ∗
      antSrvPkg (antAC D N ch h.2.2.2) N.γa (sidOf (W64 (j : Int))) ∗
      (roleG N.γr (sidOf (W64 (j : Int))) follower ∗ roleG N.γr (sidOf (W64 (j : Int))) follower) ∗
      ch.flightR (sidOf (W64 (j : Int))) null ⊢
    srvPiece (antT K D N ch h.2.2.2) (W64 (j : Int)) := by
  iintro ⟨#Hai, #HI, Hpkg, ⟨Hr1, Hr2⟩, Hfl⟩
  ihave Harm := ant_srvArm K D hD N ch h j hj $$ [Hai HI]
  · iframe Hai HI
  ihave H0 := receipt_zero' (GF := GF)
  unfold antSrvPkg
  icases Hpkg with ⟨#Hisrv, Hown, Hdur, Htc, Hlc, Hcc, Hq, Hv, Hs, Ha⟩
  unfold srvPiece
  dsimp only [antT, antAC, antHooks, SrvT.γ]
  iframe Hisrv Hown Hdur Htc Hlc Hcc Hq Harm Hfl
  isplitl [Hv Hs Ha Hr1 H0]
  · unfold antRV
    iexists HraftSim.bootV N.γg.g
    unfold idleTok
    iframe Hs Hv Ha H0
    isplitl [Hr1]
    · iapply (show roleG (GF := GF) N.γr (sidOf (W64 (j : Int))) follower ⊢
        roleG N.γr (sidOf (W64 (j : Int))) (HraftSim.bootV N.γg.g).role from .rfl) $$ Hr1
    isplitr; · ipureintro; rfl
    rw [viewToks_boot]
    unfold tokSet
    iintro !> %t %ht
    simp at ht
  isplitl [Hr2]
  · unfold antRoleR
    iapply (show roleG (GF := GF) N.γr (sidOf (W64 (j : Int))) follower ⊢
        roleG N.γr (sidOf (W64 (j : Int))) go!"follower" from .rfl) $$ Hr2
  unfold antMirror
  isplitr
  · ipureintro; unfold stFollower; word
  iintro !> %hl
  exfalso; revert hl; unfold stFollower stLeader; decide

end pieces

end github_com.hashicorp.raft.examples.antithesis
end Perennial
