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

/-- **Server `j`'s laws** (`srvLaws`): raft's image law (`ant_imgLaw`: the image hooks inside the report
protocol's invariant) and the tracer's caller laws (`antRcLaws`, the prover's). -/
theorem ant_srvLaws (K : HK GF) (D : hraft_ant.Deployment) (N : AntNm) (ch : LawCh GF)
    (h : RunNames D N.γg) (j : Nat) (hj : 1 ≤ j ∧ j ≤ D.kit.ns) :
    antInv (antAC D N ch h.2.2.2) ∗ gprot.Inv N.γg ∗ antRcLaws (antT K D N ch h.2.2.2) (W64 (j : Int)) ⊢
      srvLaws (antT K D N ch h.2.2.2) (W64 (j : Int)) := by
  iintro ⟨#Hai, #HI, #Hrc⟩
  iapply srvLaws_split
  isplitl []
  · iapply (ant_imgLaw (antAC D N ch h.2.2.2) N.γa rfl rfl sim_madeH sim_sync (antHooks N.γ N.γa ch) rfl rfl rfl
      tracer.noSnapsOwn (fun lat => by unfold tracer.noSnapsOwn; iintro %hl; ipureintro; exact hl) (j - 1)
      (sidOf (W64 (j : Int))) (by show N.γg.srvs[j - 1]? = _; rw [h.1]; exact sidsUpTo_get _ j hj))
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

/-- The roles reported, both halves at `follower`, per server. -/
theorem roleGs_alloc (vs : List SID) (hnd : vs.Nodup) :
    ⊢ |==> ∃ γr : SID → GName,
      [∗list] i ∈ vs, (roleG (GF := GF) γr i follower ∗ roleG γr i follower) := by
  induction vs with
  | nil =>
    iexists (fun _ => 0)
    imodintro
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
  | cons j rest ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hj, hrest⟩ := hnd
    imod ghostVar_alloc (GF := GF) follower with ⟨%a, Ha⟩
    imod (ih hrest) with ⟨%N, HN⟩
    iexists (fun y => if y = j then a else N y)
    imodintro
    iapply BigSepL.bigSepL_cons.2
    isplitl [Ha]
    · simp only [roleG, ↓reduceIte]
      iapply (ghostVar_split_half a 1 follower).1 $$ Ha
    · iapply bigSepL_congr_mem rest (fun i => iprop(roleG (GF := GF) N i follower ∗ roleG N i follower)) _ ?_ $$ HN
      intro i hi
      have : i ≠ j := fun h => hj (h ▸ hi)
      simp only [roleG, if_neg this]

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
    (γc : GName) (g : hraftnet.KG) (fr : GName) (W : net.rpc.RpcWorld GF) (sh : GName) : HK GF :=
  ⟨D.kit, hD.1, γc, fun _ => γg, g, fr, W, sh, fun _ d hd => by rw [hcp]; exact hd⟩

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
servers, the FSMs' frontier invariant and law, the report protocol's invariant, every server's laws. -/
def drawPs (T : SrvT GF) : IProp GF :=
  iprop(gprot.Inv T.γ ∗ chosen T.K.γc T.K.D.ns ∗ srvsOf T.K T.K.D.ns ∗ hraftnet.service.frInv T.γ T.fc ∗
    hraftnet.service.linStep T.γ T.fc ∗ antInv T.ac ∗
    [∗list] j ∈ List.range' 1 T.K.D.ns, srvLaws T (W64 ((j : Nat) : Int)))

instance drawPs_persistent (T : SrvT GF) : Persistent (drawPs T) := by
  unfold drawPs; infer_instance

/-- The draw's pieces: the collector's (`0`, `collector.New`'s ghost), server `k`'s (`srvPiece`). -/
def drawQ (T : SrvT GF) (D : hraft_ant.Deployment) : Nat → IProp GF := fun k =>
  if k = 0 then (antProto T.ac).G (List.replicate D.kit.ns (W64 0, W64 0)) { state := init0 (hraft_ant.checkCfg D) }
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
frontier (`frInv_initE`, `kitQ_linStep`), the laws, and every piece. -/
theorem ant_drawn (D : hraft_ant.Deployment) (hD : hraft_ant.wellFormed D) (N : AntNm) (ch : LawCh GF)
    (h : RunNames D N.γg) (hcp : N.γg.cp = antCp) (γc : GName) (g : hraftnet.KG) (fr : GName)
    (W : net.rpc.RpcWorld GF) (sh γt : GName) :
    £ 1 ∗ receipt 2 ∗ drawInv (antK D hD N.γg hcp γc g fr W sh) ∗
      □ (antInv (antAC D N ch h.2.2.2) ∗ gprot.Inv N.γg -∗
        [∗list] j ∈ List.range' 1 D.kit.ns,
          antRcLaws (antT (antK D hD N.γg hcp γc g fr W sh) D N ch h.2.2.2) (W64 ((j : Nat) : Int))) ∗
      opsAuth N.γg ∅ ∗ allocPre N.γg ∗
      antPre N.γ N.γa N.γg.srvs (List.replicate D.kit.ns (W64 0, W64 0)) (init0 (hraft_ant.checkCfg D))
        (HraftSim.bootV N.γg.g) ∗
      ([∗list] i ∈ N.γg.srvs, (roleG N.γr i follower ∗ roleG N.γr i follower)) ∗
      ([∗list] i ∈ N.γg.srvs, ch.flightR i null) ∗
      kitPre g ∗ monoListAuthOwn (A := proto.Entry) fr 1 [] ∗ drawTok (antK D hD N.γg hcp γc g fr W sh) ∗
      ([∗list] j ∈ List.range' 1 D.kit.ns, shareTok (antK D hD N.γg hcp γc g fr W sh) j) ⊢
    |={⊤ \ ↑antDrawN}=> drawnSt (drawPs (antT (antK D hD N.γg hcp γc g fr W sh) D N ch h.2.2.2))
      (drawQ (antT (antK D hD N.γg hcp γc g fr W sh) D N ch h.2.2.2) D) γt (drawKs D.kit.ns) := by
  iintro ⟨Hlc, Hr, #Hdi, #Hlw, Hops, Hpre, Hant, Hroles, Hfl, Hkp, Hfr, Ht0, Htoks⟩
  have hns : D.kit.ns ≤ 255 := hD.1.ns_le
  imod ant_draw_deploy (⊤ \ ↑antDrawN) D hD N.γg N.γ N.γa ch.fired ch.linkMask h $$ [Hpre Hr Hant]
    with ⟨#HI, #Hai, HG, Hpkgs⟩
  · iframe Hpre Hr Hant
  imod frInv_initE (⊤ \ ↑antDrawN) N.γg g fr $$ [HI Hops Hkp Hfr] with #Hfi
  · iframe HI Hops Hkp Hfr
  ihave #Hls0 := kitQ_linStep (GF := GF) N.γg g fr
  ihave #Hfi1 := (show hraftnet.service.frInv (GF := GF) N.γg (kitFC N.γg g fr) ⊢
      hraftnet.service.frInv ((antK D hD N.γg hcp γc g fr W sh).γs D.kit.ns) ((antK D hD N.γg hcp γc g fr W sh).fcs D.kit.ns)
    from .rfl) $$ Hfi
  ihave #Hfi2 := (show hraftnet.service.frInv (GF := GF) N.γg (kitFC N.γg g fr) ⊢
      hraftnet.service.frInv (antT (antK D hD N.γg hcp γc g fr W sh) D N ch h.2.2.2).γ
        (antT (antK D hD N.γg hcp γc g fr W sh) D N ch h.2.2.2).fc from .rfl) $$ Hfi
  ihave #Hls := (show hraftnet.service.linStep (GF := GF) N.γg (kitFC N.γg g fr) ⊢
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
  imod ghost_map_insert_persist (GF := GF) (K := Nat) (V := Nat) 0 D.kit.ns (by simp) $$ Ha with ⟨Ha, #Hc⟩
  imod Hclose $$ [Ha Ht0 Htoks] with -
  · inext
    iexists _
    iframe Ha
    iright
    iexists D.kit.ns
    isplitr; · ipureintro; rfl
    iframe Ht0
    isplitr; · iexact Hfi1
    iapply (BigSepL.bigSepL_impl (Φ := fun _ j => shareTok (GF := GF) (antK D hD N.γg hcp γc g fr W sh) j)) $$ Htoks
    imodintro
    iintro %k %j %_ Ht
    iright; iexact Ht
  ihave #Hlaws := Hlw $$ [Hai HI]
  · iframe Hai HI
  -- every server's package, by index
  ihave Hpkgs := sids_range'_of N.γg.srvs D.kit.ns h.1
    (fun i => antSrvPkg (antAC D N ch h.2.2.2) N.γa i) $$ Hpkgs
  ihave Hroles := sids_range'_of N.γg.srvs D.kit.ns h.1
    (fun i => iprop(roleG (GF := GF) N.γr i follower ∗ roleG N.γr i follower)) $$ Hroles
  ihave Hfl := sids_range'_of N.γg.srvs D.kit.ns h.1 (fun i => ch.flightR i null) $$ Hfl
  ihave Hpkgs := BigSepL.bigSepL_mono (fun {_ j} _ => pkg_isSrv (antAC D N ch h.2.2.2) N.γa
    (sidOf (W64 ((j : Nat) : Int)))) $$ Hpkgs
  ihave ⟨#Hsv, Hpkgs⟩ := BigSepL.bigSepL_sep_eqv.1 $$ Hpkgs
  imodintro
  unfold drawnSt
  isplitr
  · imodintro
    unfold drawPs
    iframe HI Hai Hfi2 Hls
    isplitr; · unfold chosen; iexact Hc
    isplitr; · unfold srvsOf; iexact Hsv
    iapply (BigSepL.bigSepL_impl (Φ := fun _ j => antRcLaws (GF := GF)
      (antT (antK D hD N.γg hcp γc g fr W sh) D N ch h.2.2.2) (W64 ((j : Nat) : Int)))) $$ Hlaws
    imodintro
    iintro %k %j %hk #Hj
    have hj : 1 ≤ j ∧ j ≤ D.kit.ns := by
      have := List.mem_of_getElem? hk
      simp only [List.mem_range'_1] at this
      omega
    iapply ant_srvLaws (antK D hD N.γg hcp γc g fr W sh) D N ch h j hj
    iframe Hai HI Hj
  unfold drawKs
  iapply BigSepL.bigSepL_cons.2
  isplitl [HG]
  · ileft
    unfold drawQ
    rw [if_pos rfl]
    iexact HG
  ihave Hall := BigSepL.bigSepL_sep_eqv.2 $$ [Hpkgs Hroles]
  · iframe Hpkgs Hroles
  ihave Hall := BigSepL.bigSepL_sep_eqv.2 $$ [Hall Hfl]
  · iframe Hall Hfl
  iapply (BigSepL.bigSepL_impl) $$ Hall
  imodintro
  iintro %k %j %hk ⟨⟨Hp, Hro⟩, Hf⟩
  have hj : 1 ≤ j ∧ j ≤ D.kit.ns := by
    have := List.mem_of_getElem? hk
    simp only [List.mem_range'_1] at this
    omega
  ileft
  unfold drawQ
  rw [if_neg (by omega)]
  iapply ant_piece (antK D hD N.γg hcp γc g fr W sh) D hD N ch h j hj
  iframe Hai HI Hp Hro Hf

/-- Client machine `c`'s share of the start (`antithesis.Client.spec`'s precondition but its packages' facts,
net/rpc's codec and the deployment's value). -/
def antCliShare [ρ : RemoteGS] (K : HK GF) (c : Nat) : IProp GF :=
  iprop(⌜kitAPI K⌝ ∗ drawInv K ∗ idInv K.g ∗ seqOwn K.g c 1 ∗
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

set_option maxHeartbeats 400000 in
/-- **The traced deployment's start**, at a well-formed deployment `D`, given the tracer's caller laws
(`antSrvLaws.law`): remote's and the kit's client state, the protocols' names, the rpc world, the
listeners, the kit's draw invariant and the traced draw's, and every machine's share. -/
theorem hraft_ant_start (HL : antSrvLaws.law) (D : hraft_ant.Deployment) (hD : hraft_ant.wellFormed D) :
    ⊢ regCtx (Gg := hG.goose_globalGS) -∗
      ([∗list] a ∈ D.kit.addrs ++ [D.collector], addrUnset (Gg := hG.goose_globalGS) a) ={⊤}=∗
      ∃ (ρ : RemoteGS) (K : HK GF) (γp : PendNames) (T : SrvT GF), ⌜K.D = D.kit ∧ T.K = K⌝ ∗
        orchShare (ρ := ρ) K γp ∗
        ([∗list] c ∈ List.range D.kit.nc, antCliShare (ρ := ρ) K c) ∗
        ([∗list] j ∈ List.range' 1 D.kit.ns, antSrvShare T D j) ∗
        collShare (antProto T.ac) T.K.W D := by
  iintro #Hreg Hs
  have hKD : D.kit.WF := hD.1
  have hns : D.kit.ns ≤ 255 := hKD.ns_le
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hs, Hcol⟩
  unfold hraft_dist.Deployment.addrs
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hs, Hsc⟩
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hsv, -⟩
  -- remote's and the kit's clients' state
  imod mapCtx_alloc (Gg := hG.goose_globalGS) (I := HIn) ⊤ D.kit.clients orchBud hKD.clients_nodup
    with ⟨%ρ, %Hρ, #Hmap, Hunits⟩
  imod kit_start (GF := GF) D.kit.nc (seqs0 D.kit.nc) hKD.nc_le (seqBound_seqs0 D.kit.nc)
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
  imod roleGs_alloc (GF := GF) γg.srvs hnd with ⟨%γr, Hroles⟩
  -- the kit's draw's names, the share tokens, the traced draw's tokens, the rpc world's connections
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Nat) with ⟨%γc, Hc⟩
  imod mono_list_own_alloc (GF := GF) (A := proto.Entry) [] with ⟨%fr, Hfr, -⟩
  imod ghost_map_alloc (GF := GF) (keysMap (drawKs D.kit.ns) ()) with ⟨%sh, -, Htoks⟩
  ihave Htoks := bigSepM_keysMap (fun k x => ghostMapElem (GF := GF) (K := Nat) (V := Unit) sh k
    (DFrac.own 1) x) () _ (drawKs_nodup _) $$ Htoks
  icases BigSepL.bigSepL_cons.1 $$ Htoks with ⟨Ht0, Htoks⟩
  imod ghost_map_alloc (GF := GF) (keysMap (drawKs D.kit.ns) ()) with ⟨%γt, -, Hdts⟩
  ihave Hdts := bigSepM_keysMap (fun k x => ghostMapElem (GF := GF) (K := Nat) (V := Unit) γt k
    (DFrac.own 1) x) () _ (drawKs_nodup _) $$ Hdts
  icases BigSepL.bigSepL_cons.1 $$ Hdts with ⟨Hdt0, Hdts⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := net.rpc.RpcConnNames) with ⟨%γw, Hw⟩
  -- the laws' prover's choices
  imod (HL (antK D hD γg hcp γc g fr ⟨fun _ _ => none, γw, fun _ => [], fun _ => []⟩ sh) D ⟨γg, γ, γa, γr⟩ hγ hD
    rfl rfl) with ⟨%ch, Hfl, #Hlw0⟩
  have hfx : γg.cfgFixed = true := hγ.2.2.2
  -- the rpc world
  obtain ⟨SS, hSS⟩ : ∃ SS, antSSOf (antT (antK D hD γg hcp γc g fr ⟨fun _ _ => none, γw, fun _ => [], fun _ => []⟩ sh) D
      ⟨γg, γ, γa, γr⟩ ch hfx) D = SS := ⟨_, rfl⟩
  have hss : antSS (antT (antK D hD γg hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh) D ⟨γg, γ, γa, γr⟩ ch hfx) :=
    antSS_of _ _ D hSS.symm rfl (fun _ => rfl) rfl
  have hnotc : D.collector ∉ D.kit.srvA := fun hm => hD.2.2.2 (by
    unfold hraft_dist.Deployment.addrs; exact List.mem_append_left _ (List.mem_append_left _ hm))
  have hcss : collSS (antProto (antAC D ⟨γg, γ, γa, γr⟩ ch hfx)) ⟨SS, γw, fun _ => [], fun _ => []⟩ D.collector :=
    collSS_of (antT (antK D hD γg hcp γc g fr ⟨fun _ _ => none, γw, fun _ => [], fun _ => []⟩ sh) D
      ⟨γg, γ, γa, γr⟩ ch hfx) D ⟨SS, γw, fun _ => [], fun _ => []⟩ hSS.symm hnotc
  ihave #Hlw : □ (antInv (antAC D ⟨γg, γ, γa, γr⟩ ch hfx) ∗ gprot.Inv γg -∗
      [∗list] j ∈ List.range' 1 D.kit.ns,
        antRcLaws (antT (antK D hD γg hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh) D ⟨γg, γ, γa, γr⟩ ch hfx)
          (W64 ((j : Nat) : Int))) $$ [Hlw0]
  · iintro !> Hx
    ihave Hl := Hlw0 $$ Hx
    iapply (BigSepL.bigSepL_mono (fun {_ j} _ => antRcLaws_W D hD ⟨γg, γ, γa, γr⟩ ch hfx hcp γc g fr _
      ⟨SS, γw, fun _ => [], fun _ => []⟩ sh (W64 ((j : Nat) : Int)))) $$ Hl
  imod inv_alloc net.rpc.regN' ⊤ (net.rpc.regInv (Gg := hG.goose_globalGS)
      (⟨SS, γw, fun _ => [], fun _ => []⟩ : net.rpc.RpcWorld GF)) $$ [Hw] with #HregW
  · inext
    unfold net.rpc.regInv
    iexists ∅
    isplitl [Hw]
    · iexact Hw
    iapply BigSepM.bigSepM_empty.2; iempintro
  have hsok : ∀ a ∈ D.kit.srvA, addrOk a = true ∧ listenOk a = true := fun a ha =>
    ⟨hKD.srvA_ok a ha, by simp [listenOk, hKD.srvA_ok a ha]⟩
  imod rpcLis_set_all (G := hG.goose_globalGS) (⟨SS, γw, fun _ => [], fun _ => []⟩ : net.rpc.RpcWorld GF)
    (fun _ => ⟨rfl, rfl⟩) D.kit.srvA hsok $$ Hreg HregW Hsv with #Hlis
  have hcok : ∀ a ∈ [D.collector], addrOk a = true ∧ listenOk a = true := by
    intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact ⟨hD.2.2.1, by simp [listenOk, hD.2.2.1]⟩
  imod rpcLis_set_all (G := hG.goose_globalGS) (⟨SS, γw, fun _ => [], fun _ => []⟩ : net.rpc.RpcWorld GF)
    (fun _ => ⟨rfl, rfl⟩) [D.collector] hcok $$ Hreg HregW Hcol with #Hlc
  ihave ⟨#Hlcol, -⟩ := BigSepL.bigSepL_cons.1 $$ Hlc
  ihave #Hra : [∗list] a ∈ D.kit.srvA, net.rpc.rpcAddr (Gg := hG.goose_globalGS)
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
    (fun _ => repP (Gg := hG.goose_globalGS) (RBase.svc (regR (Gg := hG.goose_globalGS) g.st))) D.kit.clients
    $$ Hreg Hsc with #Hpc
  ihave #Hrem : [∗list] a ∈ D.kit.clients, remoteAddr (Gg := hG.goose_globalGS) (regR g.st) a $$ [Hpc]
  · unfold remoteAddr svcAddr; iexact Hpc
  imod drawInv_alloc (antK D hD γg hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh) $$ [Hc] with #Hdi
  · iexact Hc
  ihave Hseqs := seqs0_split g D.kit.nc $$ Hseqs
  -- the traced draw's invariant
  imod inv_alloc antDrawN ⊤ iprop((£ 1 ∗ ⧗ 2 -∗ |={⊤ \ ↑antDrawN}=>
      drawnSt (drawPs (antT (antK D hD γg hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh) D ⟨γg, γ, γa, γr⟩ ch hfx))
        (drawQ (antT (antK D hD γg hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh) D ⟨γg, γ, γa, γr⟩ ch hfx) D)
        γt (drawKs D.kit.ns)) ∨
      drawnSt (drawPs (antT (antK D hD γg hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh) D ⟨γg, γ, γa, γr⟩ ch hfx))
        (drawQ (antT (antK D hD γg hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh) D ⟨γg, γ, γa, γr⟩ ch hfx) D)
        γt (drawKs D.kit.ns))
    $$ [Hops Hpre Hant Hroles Hfl Hkp Hfr Ht0 Htoks] with #Hdraw
  · inext
    ileft
    iintro ⟨Hlc1, Hr⟩
    iapply (ant_drawn D hD ⟨γg, γ, γa, γr⟩ ch hγ hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh γt)
    iframe Hlc1 Hr Hdi Hlw Hops Hpre Hant Hroles Hfl Hkp Hfr
    isplitl [Ht0]; · unfold drawTok; iexact Ht0
    unfold shareTok; iexact Htoks
  ihave #Hdraw' : antDraw (drawPs (antT (antK D hD γg hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh) D
      ⟨γg, γ, γa, γr⟩ ch hfx))
      (drawQ (antT (antK D hD γg hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh) D ⟨γg, γ, γa, γr⟩ ch hfx) D)
      γt (drawKs D.kit.ns) $$ [Hdraw]
  · unfold antDraw; iexact Hdraw
  imodintro
  iexists ρ, antK D hD γg hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh, γp,
    antT (antK D hD γg hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh) D ⟨γg, γ, γa, γr⟩ ch hfx
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  -- the orchestrator
  isplitl [Hlib Hunits]
  · unfold orchShare adminShare
    iframe Hra Hrem Hmap Hpend Hlib Hunits
    isplitr; · ipureintro; exact antSS_api _ hss
    have hm : (iprop(□ drawPs (antT (antK D hD γg hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh) D ⟨γg, γ, γa, γr⟩ ch hfx)) : IProp GF) ⊢
        iprop(chosen γc D.kit.ns ∗ srvsOf (antK D hD γg hcp γc g fr ⟨SS, γw, fun _ => [], fun _ => []⟩ sh) D.kit.ns) := by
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
    have hc : c < D.kit.nc := by
      have := List.mem_of_getElem? hk
      simpa using this
    unfold antCliShare
    iframe Hdi Hid Hra Hn
    isplitr; · ipureintro; exact antSS_api _ hss
    isplitr
    · iapply BigSepL.bigSepL_lookup (clients_getD D.kit c hc) $$ Hrem
    ipureintro
    rw [Hρ, if_pos (List.mem_of_getElem? (clients_getD D.kit c hc))]
  -- the servers
  isplitl [Hdts]
  · iapply (BigSepL.bigSepL_impl (Φ := fun _ j => ghostMapElem (GF := GF) (K := Nat) (V := Unit) γt j
      (DFrac.own 1) ())) $$ Hdts
    imodintro
    iintro %k %j %hk Ht
    have hj : 1 ≤ j ∧ j ≤ D.kit.ns := by
      have := List.mem_of_getElem? hk
      simp only [List.mem_range'_1] at this
      omega
    unfold antSrvShare
    isplitr
    · ipureintro
      exact ⟨hss, ⟨rfl, hγ.1, hγ.2.1, hγ.2.2.1, hγ.2.2.2⟩, rfl, hcss⟩
    iframe Hra Hrac
    isplitr
    · iapply (BigSepL.bigSepL_lookup (Φ := fun _ a => net.rpc.rpcLisP (Gg := hG.goose_globalGS)
        (⟨SS, γw, fun _ => [], fun _ => []⟩ : net.rpc.RpcWorld GF) a [] [])
        (srvA_getD D.kit j hj)) $$ Hlis
    ihave Hcl := antDraw_claim _ _ γt (drawKs D.kit.ns) j j (drawKs_get _ j hj) $$ [Ht]
    · iframe Hdraw'; unfold drawTk; iexact Ht
    iapply (drawClaim_mono _ _ ?_) $$ Hcl
    iintro ⟨#Hp, Hq⟩
    unfold drawQ
    rw [if_neg (by omega)]
    iframe Hq
    unfold drawPs
    icases Hp with ⟨#HI, #Hch, -, #Hfi, #Hls, -, #Hlaws⟩
    isplitr
    · imodintro; unfold srvPs; iframe HI Hch Hfi Hls
    iapply (BigSepL.bigSepL_lookup (range'_get D.kit.ns j hj)) $$ Hlaws
  -- the collector
  unfold collShare
  iframe Hlcol
  isplitr
  · ipureintro; exact ⟨antProto_laws_of _ simLaws, hcss⟩
  ihave Hcl := antDraw_claim _ _ γt (drawKs D.kit.ns) 0 0 rfl $$ [Hdt0]
  · iframe Hdraw'; unfold drawTk; iexact Hdt0
  iapply (drawClaim_mono _ _ ?_) $$ Hcl
  iintro ⟨-, Hq⟩
  unfold drawQ
  rw [if_pos rfl]
  iexact Hq

end start


end github_com.hashicorp.raft.examples.antithesis
end Perennial
