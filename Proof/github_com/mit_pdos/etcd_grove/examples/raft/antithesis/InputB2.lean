/-
Lean-first (no Rocq counterpart). #33 parity B2: **a node taking an input** under B2 (`HarnessInput.lean`'s
`view_input`, over `antInvB2` and `AntSimD`):
- `antSimD_input`: `QuietIn.input` over `AntSimD` (a sync, unbatched node with no queued `mem` and no
  split part: B1's `nodeOk_quiet` at the run with the driver modes off, as `AntSim.antSim_noReadyD_in`);
- `view_inputB2`: the view notes the input, in an update of the run's invariant (its liveness share
  rules out the over arm), with lower bounds of the sent lists that have the input's message;
- `nodeOwnB2_killSet`: the kill fields of a node between inputs taken out, and put back with the
  flag set or the fuse changed (`Cluster.handle`'s `inKill`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.QuietD
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.PlusG
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessReportB2
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.RunInMaskB2
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2Loop

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section pure
variable [GooseExts]

open AntSim in
/-- **An input noted over the B2 relation** (`QuietIn.input` over `AntSimD`): node `n` between inputs,
sync and unbatched, no queued `mem`, no split part; the input admitted by `msk ≤ mskB2`, its message
sent to `n`. -/
theorem antSimD_input (msk : SimMask) (hmsk : msk ≤ mskB2) (R : RunCfg) (dec : CCDec)
    (S : AntCheck.State) (V : Fin R.N → NodeView) (net : List Msg) (xnet : List XMsg) (n : Fin R.N)
    (inp : Input) (Adm : List EntryM → CCState → Prop)
    (hin : InMask msk R net xnet) (hs : AntSimD R dec S V net xnet) (ha : R.md.async = false)
    (hb : R.drv.batch = false) (hm : (V n).mems = []) (hparts : (V n).parts = [])
    (hinp : inp.InMask msk) (hI : (V n).Idle) (hd : ∀ m, inp = .recv m → m ∈ net ∧ m.dst = nodeId n)
    (hdx : ∀ x, inp = .recvX x → x ∈ xnet ∧ x.dst = nodeId n) :
    AntSimD R dec S (setV V n ((V n).noteInput inp)) net xnet := by
  obtain ⟨hsh, hbd, hn, hxn, hno⟩ := hs
  have hv := hno n
  have hu : (V n).undo ≠ none → (V n).made = false :=
    hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha hb
  have hqn : S.queue[n.val]! = [] := by
    have hqi : QueueIs S n (V n) := hv.2.2.2.2.1
    unfold QueueIs at hqi; rw [hqi, hm]; rfl
  have hd' : (V n).dur = durOf (V n).r := by
    have := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hparts
    rw [hm] at this; exact this
  have hjo := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfD : NodeFactsD R n (V n) := hv.2.2.2.2.2.2.2.1
  have hcl0 : CandLt (V n).ps := hfD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlt0 : LogTermsLe (V n).ps := hfD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsm0 : SelfMatchLe (nodeId n) (V n).ps (V n).qs := hfD.selfMatch
  have huf := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqn' : (stripU n S).queue[n.val]! = [] := hqn
  have hv' := nodeOk_liftC (R := R.syncOff) hqn' (nodeOkD_syncOff ha hb hm hparts hd' hu (nodeOkD_stripU hb hv))
  have hq : QuietIn msk.b1Of R.syncOff dec Adm net xnet n (V n) ((V n).noteInput inp) :=
    .input _ inp (by cases inp <;> exact hinp) hI hd hdx
  have h1 := nodeOk_unliftC (R := R.syncOff) hqn'
    (nodeOk_quiet (SimMask.b1Of_le hmsk) hin.syncOff hsh.1
      (netOkD_toB1L ha hsh.2.2.2.2.2.1 (netOkD_stripU n hn)) hv' hq)
  have h2 : NodeOkD R dec S net n ((V n).noteInput inp) := nodeOkD_unstripU hb
    (nodeOk_syncOffD' ha hb hm rfl rfl hparts ((hjo.1 ha).1) ((hjo.1 ha).2) huf hbd.1 hcl0 hlt0 hsm0
      hfD.bootLen h1)
  refine ⟨hsh, hbd, hn, hxn, fun j => ?_⟩
  unfold setV
  by_cases hj : j = n
  · subst hj; simp only [↓reduceIte]; exact h2
  · simp only [hj, ↓reduceIte]; exact hno j

end pure

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]

/-- **The view notes an input under B2** (`view_input`'s, over `antInvB2`): node `j`'s view between
inputs, no queued `mem`, no split part, the input's message (if any) sent to it; the run's invariant
opened in an update, its view halves moved to `v.noteInput inp` (`view_update`), the relation
re-proved (`antSimD_input` at `mskB2`, `inMask_b2_run`), and lower bounds of the sent lists taken,
which have the input's message. The liveness share `runLive γ q` rules out the over arm. -/
theorem view_inputB2 (h_vu : view_update.law (GF := GF)) (c : Loc) (γ : AntNamesB2) (j : Fin γ.R.N)
    (q : Qp) (v : AntSim.NodeView) (inp : AntSim.Input)
    (hinp : inp.InMask AntSim.mskB2) (hI : v.Idle) (hm : v.mems = []) (hp : v.parts = [])
    (hd : ∀ m, inp = .recv m → m.dst = AntSim.nodeId j)
    (hdx : ∀ x, inp = .recvX x → x.dst = AntSim.nodeId j) :
    antClusterB2 (GF := GF) c γ ∗ □ (∀ m, ⌜inp = .recv m⌝ -∗ sentW γ.toAntNames m) ∗
        □ (∀ x, ⌜inp = .recvX x⌝ -∗ xsentW γ.toAntNames x) ∗ viewFrag γ.toAntNames j v ∗ runLive γ q ⊢
      |={⊤}=> ∃ (net₀ : List Msg) (xnet₀ : List XMsg), viewFrag γ.toAntNames j (v.noteInput inp) ∗
        runLive γ q ∗ sentLb γ.toAntNames net₀ ∗ xsentLb γ.toAntNames xnet₀ ∗
        ⌜(∀ m, inp = .recv m → m ∈ net₀) ∧ (∀ x, inp = .recvX x → x ∈ xnet₀)⌝ := by
  iintro ⟨#Hc, #Hs, #Hsx, Hv, Hl⟩
  ihave #Hc' := Hc
  iunfold antClusterB2 at Hc'
  icases Hc' with ⟨%cfg, %r, %ns, %stop, -, -, %Hmode, -, -, -, -, -, -, -, -, #Hinv, -, -, -, -, -, -,
    %Hb2⟩
  have has : γ.mode.Async' = false := by
    cases h : γ.mode.Async'
    · rfl
    · have := Hmode.1.2.2.2.2.2.2.2.2.1 h; rw [Hb2.2.2.2.2.2.1] at this; cases this
  have hsync : γ.R.md.async = false ∧ γ.R.drv.batch = false := by
    rw [Hmode.2.2.2.2.2.1, Hmode.2.2.2.2.2.2]
    exact ⟨has, Hb2.2.2.2.2.2.2⟩
  iinv Hinv with >Hi Hclose
  iunfold antInvB2 at Hi
  icases Hi with (Hi | Hover)
  · iunfold antOpenB2 at Hi
    icases Hi with ⟨%evs, %S, %V, %net, %xnet, %G0, Hstr, Hviews, Hnet, Hxnet, %Hpure, #HF0⟩
    ihave %Hmem : ⌜∀ m, inp = .recv m → m ∈ net⌝ $$ [Hnet]
    · by_cases hr : ∃ m, inp = .recv m
      · obtain ⟨m, rfl⟩ := hr
        ihave #Hsm := Hs $$ %m %rfl
        iunfold sentW at Hsm
        icases Hsm with ⟨%i, #Hidx⟩
        ihave %Hlk := mono_list_auth_idx_lookup (GF := GF) γ.sent 1 net i m $$ Hnet Hidx
        ipureintro
        intro m' hm'
        cases hm'
        exact List.mem_of_getElem? Hlk
      · ipureintro; intro m' hm'; exact absurd ⟨m', hm'⟩ hr
    ihave %Hxmem : ⌜∀ x, inp = .recvX x → x ∈ xnet⌝ $$ [Hxnet]
    · by_cases hr : ∃ x, inp = .recvX x
      · obtain ⟨x, rfl⟩ := hr
        ihave #Hsm := Hsx $$ %x %rfl
        iunfold xsentW at Hsm
        icases Hsm with ⟨%i, #Hidx⟩
        ihave %Hlk := mono_list_auth_idx_lookup (GF := GF) γ.xsent 1 xnet i x $$ Hxnet Hidx
        ipureintro
        intro x' hx'
        cases hx'
        exact List.mem_of_getElem? Hlk
      · ipureintro; intro x' hx'; exact absurd ⟨x', hx'⟩ hr
    ihave #Hlb := monoListLbOwn_get (GF := GF) γ.sent 1 net $$ Hnet
    ihave #Hxlb := monoListLbOwn_get (GF := GF) γ.xsent 1 xnet $$ Hxnet
    imod h_vu (⊤ \ ↑antN) γ.toAntNames j V v (v.noteInput inp) $$ [Hv Hviews] with
      ⟨%HVj, Hv, Hviews⟩
    · iframe Hv Hviews
    obtain ⟨⟨hP, hA, hB, hCB, hC⟩, hL, hG0, hlogs⟩ := Hpure
    have hin := inMask_b2_run (dec := γ.dec) Hmode.2 Hb2 has Hb2.2.2.2.2.1 S V net xnet hA
    subst HVj
    have hA' := antSimD_input AntSim.mskB2
      (by simp [LE.le, AntSim.SimMask.Le, AntSim.RnMode.Le, AntSim.NodeK.Le, AntSim.BLe]) γ.R γ.dec S V net xnet j inp (AntSim.admOf G0)
      hin hA hsync.1 hsync.2 hm hp hinp hI (fun m h => ⟨Hmem m h, hd m h⟩)
      (fun x h => ⟨Hxmem x h, hdx x h⟩)
    imod Hclose $$ [Hstr Hviews Hnet Hxnet] with -
    · inext
      iunfold antInvB2
      ileft
      iunfold antOpenB2
      iexists evs, S, AntSim.setV V j ((V j).noteInput inp), net, xnet, G0
      iframe Hstr Hviews Hnet Hxnet HF0
      ipureintro
      refine ⟨⟨hP, hA', hB, hCB, hC⟩, hL, AntSim.globalOkV_congr hG0 (AntSim.diskVote_setV rfl rfl), ?_⟩
      intro i
      unfold AntSim.setV
      split
      · exact hlogs j
      · exact hlogs i
    imodintro
    iexists net, xnet
    iunfold sentLb
    iunfold xsentLb
    iframe Hv Hl Hlb Hxlb
    ipureintro; exact ⟨Hmem, Hxmem⟩
  · iexfalso
    iapply runLive_excl γ q
    iframe Hl Hover

/-- **The kill fields of a node between inputs** (`Cluster.handle`'s `inKill`, restarts on): taken out
of its state, and put back with the kill flag set (`b = true`: dead from here on, `nodeMemB2_kill`) or
kept (`b = false`), at any fuse. -/
theorem nodeOwnB2_killSet (c : Loc) (γ : AntNamesB2) (j : Fin γ.R.N) (n : Loc) (v : AntSim.NodeView)
    (hre : γ.mode.Restarts' = true) :
    nodeOwnB2 (GF := GF) c γ j n v .idle ⊢ ∃ (dead : Bool) (fuse : w64), killOwn n dead fuse ∗
      (∀ (b : Bool) (fuse' : w64), killOwn n (dead || b) fuse' -∗ nodeOwnB2 c γ j n v .idle) := by
  unfold nodeOwnB2 nodeOwnB2H nodeOwnB2HD
  iintro ⟨%dead, %d, %rn, %ms, %hsl, %cl, %csl, %role, %applied, %fuse, %dk, #Hd, Hrn, Hms, Hrole, Hhs,
    Hcause, Happ, Hconf, Hk, Hv, Hdisk, %Hpure, %si, %rs, %qs, %ip, %r, %x, %g, %D, %hn, Hstor, %Hsto,
    Hraw, Hgv, Hdg, Htlb, Hbud, %Hsh, Hmem, #Hhsro, Hrest⟩
  iexists dead, fuse
  iframe Hk
  iintro %b %fuse' Hk
  iexists (dead || b), d, rn, ms, hsl, cl, csl, role, applied, fuse', dk
  iframe Hd Hrn Hms Hrole Hhs Hcause Happ Hconf Hk Hv Hdisk
  isplitr
  · ipureintro
    exact ⟨Hpure.1, Hpure.2.1, fun h => absurd (hre.symm.trans h) (by decide)⟩
  iexists si, rs, qs, ip, r, x, g, D, hn
  iframe Hstor Hraw Hgv Hdg Htlb Hbud Hhsro
  isplitr
  · ipureintro; exact Hsto
  isplitr
  · ipureintro; exact Hsh
  cases dead <;> cases b
  · simp only [Bool.or_false]
    iframe Hmem Hrest
  · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    isplitl [Hmem]
    · iapply nodeMemB2_kill; iexact Hmem
    · ipureintro; trivial
  · simp only [Bool.or_false]
    iframe Hmem Hrest
  · simp only [Bool.or_true]
    iframe Hmem Hrest

end laws

end AntHarness
end EtcdGrove
end Perennial
