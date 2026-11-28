/-
Lean-first (no Rocq counterpart). #33 parity B2: the pieces `node.readIndex`'s B2 proof needs beyond the
other input calls' (`node__readIndex.lean`'s B1 `nodeOwn_read_open`, `readreq_hstep`; `HarnessReport`'s
`report_updG`), over the B2 vocabulary:
- `report_auGB2`, `report_updGB2`: `report_auB2`/`report_updB2` with the view after the report a
  function of raft's facts at it, which the caller gets (the `readreq` view records the committed length);
- `raftFacts_peekB2`: some raft facts of the run's invariant (persistent), for a `ReadIndex` whose
  `readreq` was not recorded (the node died at its `emit`);
- `readreq_hstepD`: the `readreq` report's Sim step (`antSim_readreqD_in` at `mskB2`);
- `nodeOwnB2_read_open`: `nodeOwnB2_idle_open` with the kill fields out (`emit`'s) and the reads.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.IdleOpenB2
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.CarryD

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]

/-- `report_updB2`'s atomic update (`report_au`'s, under B2). -/
theorem report_auGB2 (h_vu : view_update.law (GF := GF))
    (c : Loc) (γ : AntNamesB2) (j : Fin γ.R.N) (q : Qp) (v : AntSim.NodeView) (v' : AntSim.RaftFacts → AntSim.NodeView)
    (ev : AntCheck.Event) (net₀ add : List Msg) (xnet₀ xadd : List XMsg)
    (Q : AntSim.RaftFacts → AntSim.RaftFacts → Prop) (Φ : IProp GF)
    (hnums : ev.NumsOk) (hchg : ev.ChgOk 0)
    (hstep : ∀ (evs : List AntCheck.Event) (S : AntCheck.State) (V : Fin γ.R.N → AntSim.NodeView)
      (net : List Msg) (xnet : List XMsg) (G0 G : AntSim.RaftFacts),
      AntSim.SimPreD γ.R γ.dec S V net xnet evs G0 → (∀ i : Fin γ.R.N, (V i).r.full ∈ G0.logs) →
      Q G0 G → V j = v → net₀ <+: net → xnet₀ <+: xnet →
      AntSim.SimStepD γ.R γ.dec evs G ev (AntSim.setV V j (v' G)) (net ++ add) (xnet ++ xadd) ∧
        AntSim.RaftLaws G ∧ ∀ i : Fin γ.R.N, (AntSim.setV V j (v' G) i).r.full ∈ G.logs) :
    iprop(antClusterB2 (GF := GF) c γ ∗ sentLb γ.toAntNames net₀ ∗ xsentLb γ.toAntNames xnet₀ ∗
        □ factsExt γ.toAntNames Q) ∗
        iprop(viewFrag γ.toAntNames j v ∗ runLive γ q ∗
          (∀ G : AntSim.RaftFacts, raftFactsOwn γ.raft.raftNames G -∗ viewFrag γ.toAntNames j (v' G) -∗ runLive γ q -∗
            (∃ (net : List Msg) (xnet : List XMsg), sentLb γ.toAntNames net ∗ xsentLb γ.toAntNames xnet ∗
              ⌜net₀ <+: net ∧ (∀ m ∈ add, m ∈ net) ∧ xnet₀ <+: xnet ∧ ∀ x ∈ xadd, x ∈ xnet⌝) -∗ Φ)) ⊢
      AU <{ ∃∃ evs, recAuth (GF := GF) γ.strm evs }> @ ⊤, ∅
        <{ recAuth γ.strm (evs ++ [ev]) ∗ ⌜Stream.Fits GF (evs ++ [ev])⌝, COMM Φ }> := by
  refine sep_and.trans (aupd_intro ?_)
  iintro ⟨⟨#Hc, #Hlb, #Hxlb, #Hext⟩, ⟨Hv, Hl, HΦ⟩⟩
  ihave #Hc' := Hc
  iunfold antClusterB2 at Hc'
  icases Hc' with ⟨%cfg, %r, %ns, %stop, -, -, -, -, -, -, -, -, -, -, -, #Hinv, %Hrf, -⟩
  iunfold sentLb at Hlb
  iunfold xsentLb at Hxlb
  unfold atomic_acc
  iinv Hinv with >Hi Hclose
  iunfold antInvB2 at Hi
  icases Hi with (Hi | Hover)
  · iunfold antOpenB2 at Hi
    icases Hi with ⟨%evs, %S, %V, %net, %xnet, %G0, Hstr, Hviews, Hnet, Hxnet, %Hpure, #HF0⟩
    iunfold factsExt at Hext
    imod Hext $$ %G0 %Hpure.2.1 HF0 with ⟨%G, #HF, %HQ⟩
    ihave %Hpre := mono_list_auth_lb_valid (GF := GF) γ.sent 1 net net₀ $$ Hnet Hlb
    ihave %Hxpre := mono_list_auth_lb_valid (GF := GF) γ.xsent 1 xnet xnet₀ $$ Hxnet Hxlb
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    iexists ⟨evs, ⟨⟩⟩
    simp only [Std.Tele.app]
    unfold recAuth
    iframe Hstr
    isplit
    · iintro Hstr
      imod Hmask with -
      imod Hclose $$ [Hstr Hviews Hnet Hxnet] with -
      · inext
        iunfold antInvB2
        ileft
        iunfold antOpenB2
        iexists evs, S, V, net, xnet, G0
        iframe Hstr Hviews Hnet Hxnet HF0
        ipureintro; exact Hpure
      imodintro
      iframe Hv Hl HΦ
    · iintro %y ⟨Hstr, %Hfit⟩
      imod Hmask with -
      imod h_vu (⊤ \ ↑antN) γ.toAntNames j V v (v' G) $$ [Hv Hviews] with ⟨%HVj, Hv, Hviews⟩
      · iframe Hv Hviews
      obtain ⟨hR, hL0, hG0, hlogs0⟩ := Hpure
      obtain ⟨⟨S', hP', hA', hG'⟩, hL, hlogs⟩ :=
        hstep evs S V net xnet G0 G ⟨hR.1, hR.2.1, hL0, hG0⟩ hlogs0 HQ HVj Hpre.2 Hxpre.2
      have hR' := antRunD_snoc GF hR hP' hA' hnums hchg Hfit Hrf
      imod monoListAuthOwn_update_app (GF := GF) (γ := γ.sent) add $$ Hnet with ⟨Hnet, #Hlb'⟩
      imod monoListAuthOwn_update_app (GF := GF) (γ := γ.xsent) xadd $$ Hxnet with ⟨Hxnet, #Hxlb'⟩
      imod Hclose $$ [Hstr Hviews Hnet Hxnet] with -
      · inext
        iunfold antInvB2
        ileft
        iunfold antOpenB2
        iexists evs ++ [ev], S', AntSim.setV V j (v' G), net ++ add, xnet ++ xadd, G
        iframe Hstr Hviews Hnet Hxnet HF
        ipureintro; exact ⟨hR', hL, hG', hlogs⟩
      imodintro
      iapply HΦ $$ %G HF Hv Hl
      iexists net ++ add, xnet ++ xadd
      iunfold sentLb
      iunfold xsentLb
      iframe Hlb' Hxlb'
      ipureintro
      exact ⟨Hpre.2.trans (List.prefix_append _ _), fun m hm => List.mem_append_right _ hm,
        Hxpre.2.trans (List.prefix_append _ _), fun x hx => List.mem_append_right _ hx⟩
  · iexfalso
    iapply runLive_excl γ q
    iframe Hl Hover

/-- **A report's update under B2** (`report_upd`'s): with the report's B2 Sim step `hstep` (a
`StmtsB2` statement at the invariant's state), its numbers and names unchanged, its receipt, node
`j`'s view fragment and a share `q` of the run's liveness, `reports γ.strm [ev] Φ`: at the commit the
view is `v'`, the messages `add`, `xadd` sent, and the caller gets new lower bounds of the sent
lists. -/
theorem report_updGB2 (h_vu : view_update.law (GF := GF))
    (c : Loc) (γ : AntNamesB2) (j : Fin γ.R.N) (q : Qp) (v : AntSim.NodeView) (v' : AntSim.RaftFacts → AntSim.NodeView)
    (ev : AntCheck.Event) (net₀ add : List Msg) (xnet₀ xadd : List XMsg)
    (Q : AntSim.RaftFacts → AntSim.RaftFacts → Prop) (Φ : IProp GF)
    (hnums : ev.NumsOk) (hchg : ev.ChgOk 0)
    (hstep : ∀ (evs : List AntCheck.Event) (S : AntCheck.State) (V : Fin γ.R.N → AntSim.NodeView)
      (net : List Msg) (xnet : List XMsg) (G0 G : AntSim.RaftFacts),
      AntSim.SimPreD γ.R γ.dec S V net xnet evs G0 → (∀ i : Fin γ.R.N, (V i).r.full ∈ G0.logs) →
      Q G0 G → V j = v → net₀ <+: net → xnet₀ <+: xnet →
      AntSim.SimStepD γ.R γ.dec evs G ev (AntSim.setV V j (v' G)) (net ++ add) (xnet ++ xadd) ∧
        AntSim.RaftLaws G ∧ ∀ i : Fin γ.R.N, (AntSim.setV V j (v' G) i).r.full ∈ G.logs) :
    antClusterB2 (GF := GF) c γ ∗ sentLb γ.toAntNames net₀ ∗ xsentLb γ.toAntNames xnet₀ ∗
        □ factsExt γ.toAntNames Q ∗ ⧗ ev.weight ∗ viewFrag γ.toAntNames j v ∗ runLive γ q ∗
        (∀ G : AntSim.RaftFacts, raftFactsOwn γ.raft.raftNames G -∗ viewFrag γ.toAntNames j (v' G) -∗ runLive γ q -∗
          (∃ (net : List Msg) (xnet : List XMsg), sentLb γ.toAntNames net ∗ xsentLb γ.toAntNames xnet ∗
            ⌜net₀ <+: net ∧ (∀ m ∈ add, m ∈ net) ∧ xnet₀ <+: xnet ∧ ∀ x ∈ xadd, x ∈ xnet⌝) -∗ Φ) ⊢
      reports γ.strm [ev] Φ := by
  simp only [reports]
  iintro ⟨#Hc, #Hlb, #Hxlb, #Hext, Hr, Hv, Hl, HΦ⟩
  iframe Hr
  iapply report_auGB2 h_vu c γ j q v v' ev net₀ add xnet₀ xadd Q Φ hnums hchg hstep
  iframe Hc Hlb Hxlb Hext Hv Hl HΦ



theorem rsViewB2_ofB1' {md : H.Mode} {rs : RNState} {v : AntSim.NodeView} (h : RsView rs v) :
    RsViewB2 md rs v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h3, h4, h6, h7, fun _ => ⟨h1, h2, h5, h8⟩⟩

/-- `readsOwn` reads only the view's reads, which noting an input keeps. -/
theorem readsOwn_noteInput_e (γ : AntNames) (w : AntSim.NodeView) (inp : AntSim.Input) :
    readsOwn (GF := GF) γ w ⊢ readsOwn γ (w.noteInput inp) := by
  unfold readsOwn AntSim.NodeView.noteInput
  exact .rfl

/-- **Some raft facts of the run's invariant** (persistent; the liveness share rules out the over arm). -/
theorem raftFacts_peekB2 (c : Loc) (γ : AntNamesB2) (q : Qp) :
    antClusterB2 (GF := GF) c γ ∗ runLive γ q ⊢
      |={⊤}=> (∃ G : AntSim.RaftFacts, raftFactsOwn γ.raft.raftNames G) ∗ runLive γ q := by
  iintro ⟨#Hc, Hl⟩
  ihave #Hc' := Hc
  iunfold antClusterB2 at Hc'
  icases Hc' with ⟨%cfg, %r, %ns, %stop, -, -, -, -, -, -, -, -, -, -, -, #Hinv, -⟩
  iinv Hinv with >Hi Hclose
  iunfold antInvB2 at Hi
  icases Hi with (Hi | Hover)
  · iunfold antOpenB2 at Hi
    icases Hi with ⟨%evs, %S, %V, %net, %xnet, %G0, Hstr, Hviews, Hnet, Hxnet, %Hpure, #HF0⟩
    imod Hclose $$ [Hstr Hviews Hnet Hxnet] with -
    · inext
      iunfold antInvB2
      ileft
      iunfold antOpenB2
      iexists evs, S, V, net, xnet, G0
      iframe Hstr Hviews Hnet Hxnet HF0
      ipureintro; exact Hpure
    imodintro
    iframe Hl
    iexists G0
    iexact HF0
  · iexfalso
    iapply runLive_excl γ q
    iframe Hl Hover

/-- **A live node between inputs, opened for a read** (`nodeOwnB2_idle_open` with its kill fields out,
for `emit`, and the view's reads' requests, `readsOwn`): the loop head after the input `inp` at the
view with any reads `rd`, given their requests, at the kill fields after (dead: nothing more kept). -/
theorem nodeOwnB2_read_open (hbp : rnBudget_persistent.law (GF := GF)) (c : Loc) (γ : AntNamesB2)
    (j : Fin γ.R.N) (n : Loc) (v : AntSim.NodeView)
    (has : γ.mode.Async' = false) (hbt : γ.mode.Batch' = false) :
    nodeOwnB2HD (GF := GF) c γ j n v .idle none false ⊢
      ∃ (rn : Loc) (rs : RNState) (fuse : w64),
        killOwn n false fuse ∗ n.[H.node, go!"rn"] ↦ rn ∗
        rawNode γ.raft.raftNames γ.R.md rn (AntSim.nodeId j) rs v.r [] v.r.p.log.length ∗
        rnTermLB γ.raft rs.tc ∗ □ rnBudget γ.raft ∗
        n.[H.node, go!"cause"] ↦ (null : Loc) ∗ viewFrag γ.toAntNames j v ∗ readsOwn γ.toAntNames v ∗
        ⌜RsView rs v ∧ v.Idle ∧ PIdle rs v.r.p ∧ ViewNormal v ∧ rs.k = γ.R.k j ∧ v.mems = [] ∧
          v.parts = [] ∧ (γ.mode.Restarts' = false → fuse = W64 0)⌝ ∗
        (∀ (rd : List (AntCheck.Str × Nat)) (dead' : Bool) (fuse' : w64) (rs' : RNState) (r₁ : RState)
            (ip' : Nat) (inp : AntSim.Input) (net₀ : List Msg) (xnet₀ : List XMsg) (xs₁ : List XMsg)
            (cl : Loc),
          killOwn n dead' fuse' -∗ ⌜γ.mode.Restarts' = false → dead' = false ∧ fuse' = W64 0⌝ -∗
          n.[H.node, go!"rn"] ↦ rn -∗
          rawNode γ.raft.raftNames γ.R.md rn (AntSim.nodeId j) rs' r₁ [] ip' -∗
          ⌜rs'.storage = rs.storage ∧ rs'.dur = rs.dur ∧ rs'.k = rs.k ∧ uint.Z rs.tc ≤ uint.Z rs'.tc ∧
            RsView rs' ({ v with reads := rd }.noteInput inp) ∧
            AntSim.ReachIn AntSim.mskB2 γ.R γ.dec (AdmFold γ.dec γ.R.c0) net₀ xnet₀ j
              ({ v with reads := rd }.noteInput inp) r₁ ∧
            ip' = lcpLen v.r.p.log r₁.p.log ∧ ByOkB2 inp.byE ∧
            ViewNormal ({ v with reads := rd }.noteInput inp)⌝ -∗
          rnTermLB γ.raft rs'.tc -∗
          n.[H.node, go!"cause"] ↦ cl -∗ viewFrag γ.toAntNames j ({ v with reads := rd }.noteInput inp) -∗
          sentLb γ.toAntNames net₀ -∗ xsentLb γ.toAntNames xnet₀ -∗
          causeOwn γ.toAntNames j ({ v with reads := rd }.noteInput inp) cl -∗
          readsOwn γ.toAntNames { v with reads := rd } -∗
          nodeOwnB2 c γ j n ({ v with reads := rd }.noteInput inp) (.loop net₀ xnet₀ r₁ xs₁)) := by
  haveI := hbp γ.raft
  unfold nodeOwnB2HD
  iintro ⟨%d, %rn, %ms, %hsl, %cl, %csl, %role, %applied, %fuse, %dk, #Hd, Hrn, Hms, Hrole, Hhs,
    Hcause, Happ, Hconf, Hk, Hv, Hdisk, %Hpure, %si, %rs, %qs, %ip, %r, %x, %g, %D, %hn, Hstor, %Hsto,
    Hraw, Hgv, Hdg, Htlb, #Hbud, %Hsh, Hmem, #Hhsro, Hrest⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  icases Hrest with ⟨Hslot, %Hrv, #Hcs, #Hrq, %Hc0, %Hph⟩
  obtain ⟨hI, rfl, rfl, hP, hqi, hdk⟩ := Hph
  obtain ⟨rfl, rfl⟩ := hqi ⟨hbt, has⟩
  obtain ⟨hhn, hdkv, hparts⟩ := hdk has
  icases nodeMemB2_mems_nil γ j n v x g rs.phs rs.dur D has hbt $$ Hmem with ⟨%Hmn, Hmem⟩
  icases nodeMemB2_D γ j n v x g rs.phs rs.dur D has $$ Hmem with ⟨%HDd, Hmem⟩
  iexists rn, rs, fuse
  iframe Hk Hrn Hraw Htlb Hcause Hv Hrq
  isplitr
  · iexact Hbud
  isplitr
  · ipureintro
    exact ⟨rsView_of_b2 Hrv.1 has, hI, hP hbt, Hpure.1, Hrv.2.2.2.2, Hmn, hparts,
      fun h => (Hpure.2.2 h).2⟩
  iintro %rd %dead' %fuse' %rs' %r₁ %ip' %inp %net₀ %xnet₀ %xs₁ %cl' Hk %Hkr Hrn Hraw %Hf Htc Hcause Hv
    Hlb Hxlb Hco #Hrq'
  obtain ⟨hsto, hdur, hk, htc, hrv, hR, hip, hby, hN'⟩ := Hf
  ihave Hmem := nodeMemB2_view γ j n v ({ v with reads := rd }.noteInput inp) x g rs.phs rs'.phs rs.dur D
    rs'.dur D false none has hbt (fun _ => ⟨Hmn, by rw [hdur]; exact HDd⟩) $$ Hmem
  unfold nodeOwnB2 nodeOwnB2H nodeOwnB2HD
  iexists dead', d, rn, ms, hsl, cl', csl, role, applied, fuse', dk
  iframe Hd Hrn Hms Hrole Hhs Hcause Happ Hconf Hk Hv Hdisk
  isplitr
  · ipureintro; exact ⟨hN', Or.inr (Hpure.2.1.resolve_left (by simp)), Hkr⟩
  iexists si, rs', [], ip', r₁, x, g, D, hn
  iframe Hstor Hraw Hgv Hdg Htc Hbud Hhsro
  isplitr
  · ipureintro; rw [hsto]; exact Hsto
  isplitr
  · ipureintro; exact ⟨Hsh.1, Int.le_trans Hsh.2 htc⟩
  cases dead'
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iframe Hmem Hslot Hcs Hlb Hxlb Hco
    isplitr
    · ipureintro
      exact ⟨rsViewB2_ofB1' hrv, Hrv.2.1, Hrv.2.2.1, Hrv.2.2.2.1,
        by rw [hk]; exact Hrv.2.2.2.2⟩
    isplitr
    · iapply readsOwn_noteInput_e; iexact Hrq'
    ipureintro
    exact ⟨Hc0, trivial, by rw [has]; exact hR, fun _ => ⟨trivial, hip, hhn, hdkv, hparts⟩, hby⟩
  · simp only [↓reduceIte]
    isplitl [Hmem]
    · iapply nodeMemB2_kill; iexact Hmem
    · ipureintro; trivial

/-- **The `readreq` report's Sim step under B2** (`report_updGB2`'s `hstep`, raft's facts kept):
`antSim_readreqD_in` at `mskB2`. -/
theorem readreq_hstepD (γ : AntNamesB2) (j : Fin γ.R.N) (v : AntSim.NodeView) (ctx : List w8)
    (hmr : ModeRun γ.scope γ.mode γ.R) (hb2 : DrainB2 γ.scope γ.mode) (has : γ.mode.Async' = false)
    (hI : v.Idle) :
    ∀ (evs : List AntCheck.Event) (S : AntCheck.State) (V : Fin γ.R.N → AntSim.NodeView)
      (net : List Msg) (xnet : List XMsg) (G0 G : AntSim.RaftFacts),
      AntSim.SimPreD γ.R γ.dec S V net xnet evs G0 → (∀ i : Fin γ.R.N, (V i).r.full ∈ G0.logs) →
      G = G0 → V j = v → ([] : List Msg) <+: net → ([] : List XMsg) <+: xnet →
      AntSim.SimStepD γ.R γ.dec evs G (AntSim.evReadReq (AntSim.nodeId j) ctx)
          (AntSim.setV V j { v with reads := AntSim.readsAsk v.reads (ctx, G.committed.length) })
          (net ++ []) (xnet ++ []) ∧
        AntSim.RaftLaws G ∧ ∀ i : Fin γ.R.N,
          (AntSim.setV V j { v with reads := AntSim.readsAsk v.reads (ctx, G.committed.length) } i).r.full ∈
            G.logs := by
  intro evs S V net xnet G0 G hpre hlogs hQ hVj _ _
  subst hQ hVj
  simp only [List.append_nil]
  have hbat : γ.R.drv.batch = false := by rw [hmr.2.2.2.2.2]; exact hb2.2.2.2.2.2.2
  refine ⟨AntSim.antSim_readreqD_in AntSim.mskB2
    (by simp [LE.le, AntSim.SimMask.Le, AntSim.RnMode.Le, AntSim.NodeK.Le, AntSim.BLe])
    γ.R γ.dec S V net xnet evs G j ctx
    (inMask_b2_run (dec := γ.dec) hmr hb2 has hb2.2.2.2.2.1 S V net xnet hpre.2.1) hbat hpre hI,
    hpre.2.2.1, ?_⟩
  intro i
  unfold AntSim.setV
  by_cases h : i = j
  · subst h; simp only [ite_true]; exact hlogs i
  · simp only [h, ite_false]; exact hlogs i

end proof

end AntHarness
end EtcdGrove
end Perennial
