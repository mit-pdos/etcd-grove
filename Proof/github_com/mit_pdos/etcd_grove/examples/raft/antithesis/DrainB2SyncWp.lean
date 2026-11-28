/-
Lean-first (no Rocq counterpart). #33 parity B2, driver group E (the synchronous `node.drain`): pieces
of `drainSyncB2.stmt`'s proof (`DrainB2Sync.lean`) that do not depend on the vote-before-enter design
(the Sim's restated `antSim_readyS_in`, lead decision, round 27): the silent branch's view step
(`view_silentB2`, `view_quietPB2`'s over `AntSim.antSim_silentD_in`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2Sync
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2Quiet
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.QuietD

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

/-- **A synchronous `Ready` the harness does not report, in the run's invariant**
(`antSim_silentD_in`; not a `-parallel` leader's): at a view with no `mem` record and no split write,
reached from the sent lists' lower bounds, the view moves to the drain phase (`drainOf`); raft's facts
grow to the `Ready`'s (`factsExt`). -/
theorem view_silentB2 (h_vu : view_update.law (GF := GF)) (msk : AntSim.SimMask)
    (hmsk : msk ≤ AntSim.mskB2) (c : Loc) (γ : AntNamesB2) (j : Fin γ.R.N) (q : Qp)
    (v : AntSim.NodeView) (r₁ : RState) (rd : AntSim.ReadyD) (net₀ : List Msg) (xnet₀ : List XMsg)
    {Adm : List EntryM → CCState → Prop}
    (hinm : ∀ S V net xnet, AntSim.AntSimD γ.R γ.dec S V net xnet → AntSim.InMask msk γ.R net xnet)
    (has : γ.R.md.async = false) (hbt : γ.R.drv.batch = false)
    (hm : v.mems = []) (hparts : v.parts = [])
    (hreach : AntSim.ReachIn msk γ.R γ.dec Adm net₀ xnet₀ j v r₁)
    (hout : AntSim.ReadyOutP γ.R j v r₁ rd) (hnp : ¬ (γ.R.drv.parallel = true ∧ rd.role = .leader))
    (hsnap : rd.snap = none)
    (hrep : ¬ AntSim.Reported v rd) :
    antClusterB2 (GF := GF) c γ ∗ sentLb γ.toAntNames net₀ ∗ xsentLb γ.toAntNames xnet₀ ∗
        □ factsExt γ.toAntNames (fun G0 G => FactsLe γ.R G0 G ∧ AntSim.RaftLaws G ∧
          AntSim.ReadyFacts G (AntSim.nodeId j) r₁) ∗
        viewFrag γ.toAntNames j v ∗ runLive γ q ⊢
      |={⊤}=> viewFrag γ.toAntNames j (v.drainOf r₁ rd) ∗ runLive γ q := by
  iintro ⟨#Hc, #Hlb, #Hxlb, #Hext, Hv, Hl⟩
  ihave #Hc' := Hc
  iunfold antClusterB2 at Hc'
  icases Hc' with ⟨%cfg, %r, %ns, %stop, -, -, -, -, -, -, -, -, -, -, -, #Hinv, %Hrf, -⟩
  iunfold sentLb at Hlb
  iunfold xsentLb at Hxlb
  iinv Hinv with >Hi Hclose
  iunfold antInvB2 at Hi
  icases Hi with (Hi | Hover)
  · iunfold antOpenB2 at Hi
    icases Hi with ⟨%evs, %S, %V, %net, %xnet, %G0, Hstr, Hviews, Hnet, Hxnet, %Hpure, #HF0⟩
    iunfold factsExt at Hext
    imod Hext $$ %G0 %Hpure.2.1 HF0 with ⟨%G, #HF, %HQ⟩
    ihave %Hpre := mono_list_auth_lb_valid (GF := GF) γ.sent 1 net net₀ $$ Hnet Hlb
    ihave %Hxpre := mono_list_auth_lb_valid (GF := GF) γ.xsent 1 xnet xnet₀ $$ Hxnet Hxlb
    imod h_vu (⊤ \ ↑antN) γ.toAntNames j V v (v.drainOf r₁ rd) $$ [Hv Hviews] with
      ⟨%HVj, Hv, Hviews⟩
    · iframe Hv Hviews
    obtain ⟨⟨hP, hA, hB, hCB, hC⟩, -, hG0, hlogs⟩ := Hpure
    obtain ⟨hle, hL, hRF⟩ := HQ
    have hin := hinm S V net xnet hA
    subst HVj
    have hA' := AntSim.antSim_silentD_in msk hmsk γ.R γ.dec S V net xnet G j r₁ rd Adm hin hA hL
      (globalOk_mono hG0 hle) has hbt hm hparts (hreach.mono Hpre.2 Hxpre.2) hout hnp hsnap
      hrep hRF
    imod Hclose $$ [Hstr Hviews Hnet Hxnet] with -
    · inext
      iunfold antInvB2
      ileft
      iunfold antOpenB2
      iexists evs, S, AntSim.setV V j ((V j).drainOf r₁ rd), net, xnet, G
      iframe Hstr Hviews Hnet Hxnet HF
      ipureintro
      refine ⟨⟨hP, hA', hB, hCB, hC⟩, hL, AntSim.globalOkV_congr (globalOk_mono hG0 hle) (AntSim.diskVote_setV rfl rfl), ?_⟩
      intro i
      unfold AntSim.setV
      split
      · exact hRF.1
      · exact hle.2.2.2.1 _ (hlogs i)
    imodintro
    iframe Hv Hl
  · iexfalso
    iapply runLive_excl γ q
    iframe Hl Hover

end proof

end AntHarness
end EtcdGrove
end Perennial
