/-
Lean-first (no Rocq counterpart). #33 parity B2, driver group E: **helpers shared by the
synchronous drain's write proofs** (`node.parallel`'s and `drainSyncB2`'s; moved out of
`node__parallel`, a proof module, so that `DrainB2SyncWp` can use them): `RsView`/`ViewNormal`
congruences, `ReachIn`'s empty committed entries, a `Ready`'s entries against the disk
(`saveOk_ready`, `ready_drop`), and `parCauseRep` (`reportCause` at the head of a report, kill-aware).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.b2i
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.withByRole
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2ParWriteWp
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2Quiet
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2Holds
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2Loop
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB1Ext
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.MemView
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.RunInMaskB2
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2ParPre
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2ParReqWp
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2Shape

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- `RsView` reads only the view's disk, delivered and unreported committed entries, raft state and
pre-vote flag. -/
theorem rsView_congr {rs : RNState} {v v' : AntSim.NodeView} (h : RsView rs v)
    (hd : v'.dur = v.dur) (hdl : v'.delivered = v.delivered) (hce : v'.ce = v.ce) (hr : v'.r = v.r)
    (hpre : v'.pre = v.pre) : RsView rs v' := by
  unfold RsView AntSim.roleS AntSim.NodeView.ps at *
  rw [hd, hdl, hce, hr, hpre]; exact h

/-- B1's `RsView` is `RsViewB2`'s. -/
theorem rsViewB2_of {md : H.Mode} {rs : RNState} {v : AntSim.NodeView} (h : RsView rs v) :
    RsViewB2 md rs v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h3, h4, h6, h7, fun _ => ⟨h1, h2, h5, h8⟩⟩

/-- `ViewNormal` reads only the view's full log and cause. -/
theorem viewNormal_congr {v v' : AntSim.NodeView} (h : ViewNormal v) (hr : v'.r.full = v.r.full)
    (hc : v'.cause = v.cause) : ViewNormal v' := by
  unfold ViewNormal at *
  rw [hr, hc]; exact h

instance hsNew_decP (h : HardStateM) : Decidable (HsNew h) := by unfold HsNew; infer_instance

/-- `ReachIn` starts from a view with no committed entries left to report. -/
theorem reachIn_ce {msk : AntSim.SimMask} {R : AntSim.RunCfg} {dec : CCDec}
    {Adm : List EntryM → CCState → Prop} {net : List Msg} {xnet : List XMsg} {n : Fin R.N}
    {v : AntSim.NodeView} {r₁ : RState} (h : AntSim.ReachIn msk R dec Adm net xnet n v r₁) :
    v.ce = [] := by
  cases h with
  | stay hI _ => exact hI.2.2.2.1
  | input inp r₁ h0 hI h1 h2 h3 h4 h5 h6 => exact hI.2.2.2.1
  | advance r₁ h1 h2 h3 h4 h5 h6 h7 => exact h3

/-- The view after `parallel`'s `mem` report (`memHstepD`'s), or after a quiet `Ready` (`w = false`,
the view's `told`: `quietPView`). -/
abbrev parMemV (v : AntSim.NodeView) (r₁ : RState) (rd : AntSim.ReadyD) (w : Bool) : AntSim.NodeView :=
  { (v.drainOf r₁ rd) with
    pend := rd.msgs.filter AntSim.isReqM ++ rd.msgs.filter (fun q => !AntSim.isReqM q),
    mems := if w then v.mems ++ [rd.memRec v] else v.mems }

/-- A `Ready`'s entries continue the disk's log (`ReadyOutP`'s first-entry equation, `LogIdx`). -/
theorem saveOk_ready {w : AntSim.DurW} {es l : List EntryM} (hl : AntSim.LogIdx l)
    (hd : ∀ e0 ∈ es.head?, l = w.log.take (uint.nat e0.Index' - 1) ++ es) : SaveOk w es := by
  intro e0 he0
  have h := hd e0 he0
  have hk : l[(w.log.take (uint.nat e0.Index' - 1)).length]? = some e0 := by
    rw [h, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    cases es with
    | nil => cases he0
    | cons a t => simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he0; subst he0; rfl
  have h1 := hl _ _ hk
  simp only [List.length_take] at h1
  have : uint.nat e0.Index' = (uint.Z e0.Index').toNat := rfl
  constructor <;> omega

/-- The `Ready`'s entries, the log from the first one's index. -/
theorem ready_drop {w : AntSim.DurW} {es l : List EntryM} (hl : AntSim.LogIdx l)
    (hd : ∀ e0 ∈ es.head?, l = w.log.take (uint.nat e0.Index' - 1) ++ es) :
    ∀ e0 ∈ es.head?, l.drop (uint.nat e0.Index' - 1) = es := by
  intro e0 he0
  have hs := saveOk_ready hl hd e0 he0
  rw [hd e0 he0]
  exact List.drop_left' (by simp only [List.length_take]; omega)

theorem mskB2_refl : AntSim.mskB2 ≤ AntSim.mskB2 := by
  simp [LE.le, AntSim.SimMask.Le, AntSim.RnMode.Le, AntSim.NodeK.Le, AntSim.BLe]

end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]
variable [check_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.check.Assumptions]

theorem entsRO_open_p (s : GoSlice) (es : List EntryM) :
    entsRO (GF := GF) s es ⊢ ∃ ls : List Loc, s ↦*{DFrac.discard} ls ∗ [∗list] l;e ∈ ls;es, entRO l e := by
  unfold entsRO entsPts; exact .rfl

/-- **`reportCause` at the head of `parallel`'s report** (`reportCause.specB2` with the cause cell
against the view): recorded (the view's `told` set as `Told` needs, the sent lists' lower bounds
grown), or killed now (nothing recorded); with no fuse burning, recorded. -/
theorem parCauseRep (h_vu : view_update.law (GF := GF))
    (wp_reportCause : node.reportCause.specB2 (GF := GF) (hG := hG))
    (c : Loc) (γ : AntNamesB2) (n : Loc) (j : Fin γ.R.N) (q : Qp) (v : AntSim.NodeView)
    (net₀ : List Msg) (xnet₀ : List XMsg) (cl : Loc) (fuse : w64)
    (hbt : γ.R.drv.batch = false)
    (hinm : ∀ S V net xnet, AntSim.AntSimD γ.R γ.dec S V net xnet →
      AntSim.InMask AntSim.mskB2 γ.R net xnet) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.antithesis ∗
      antClusterB2 c γ ∗ nodeROB2 c γ n j ∗ killOwn n false fuse ∗ n.[H.node, go!"cause"] ↦ cl ∗
      causeOwn γ.toAntNames j v cl ∗ sentLb γ.toAntNames net₀ ∗ xsentLb γ.toAntNames xnet₀ ∗
      viewFrag γ.toAntNames j v ∗ runLive γ q }}
    (App (Val (n @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node.ty @!! go!"reportCause")) (Val #()))
  {{ (d : Bool) (f : w64) (b : Bool) (net₁ : List Msg) (xnet₁ : List XMsg), RET #();
      killOwn n d f ∗ n.[H.node, go!"cause"] ↦ null ∗ viewFrag γ.toAntNames j { v with told := b } ∗
      runLive γ q ∗ parCauseB2 γ j d { v with told := b } null net₁ xnet₁ ∗
      ⌜(fuse = W64 0 → d = false ∧ f = W64 0) ∧ (d = false → v.byE = go!"recv" → b = true) ∧
        net₀ <+: net₁ ∧ xnet₀ <+: xnet₁⌝ }} := by
  wp_start_folded as ⟨#Hc, #Hn, Hk, Hcl, Hco, #Hlb, #Hxlb, Hv, Hl⟩
  by_cases hrec : (if decide (v.byE = go!"recv" ∧ v.told = false) then emitStep false fuse
      else (true, false, fuse)).1 = true
  · ihave Hrep := causeOwn_reportB2 h_vu AntSim.mskB2 mskB2_refl c γ j q v net₀ xnet₀ cl
      (parCauseQ γ j q v net₀ xnet₀) hbt hinm $$ [Hco Hv Hl]
    · iframe Hc Hlb Hxlb Hco Hv Hl
      iintro %b %net₂ %xnet₂ %Hb Hlb2 Hxlb2 Hv Hl
      iunfold parCauseQ
      iexists b, net₂, xnet₂
      iframe Hlb2 Hxlb2 Hv Hl
      ipureintro; exact Hb
    icases Hrep with ⟨%o, Hpco, %Ho, Hrep⟩
    have hcs := causeStep_isSome o _ Ho false fuse
    have hc1 : (causeStep o false fuse).1 = true := by rw [hcs]; exact hrec
    have hc2 : (causeStep o false fuse).2.1 = false := by
      rw [hcs]
      cases hb : decide (v.byE = go!"recv" ∧ v.told = false) <;> simp [hb] at hrec ⊢
      exact emitStep_rec hrec
    have hz : fuse = W64 0 → (causeStep o false fuse).2.2 = W64 0 := by
      intro h0; rw [causeStep_zero o fuse (by rw [h0]; rfl)]; exact h0
    ihave Hpre : (if (causeStep o false fuse).1 then reports γ.strm
        (o.toList.map (atNode (AntSim.nameOf (AntSim.nodeId j)))) (parCauseQ γ j q v net₀ xnet₀)
        else emp) $$ [Hrep]
    · iapply ite_true_intro hc1; iexact Hrep
    wp_apply wp_reportCause c γ n j cl o (parCauseQ γ j q v net₀ xnet₀) false fuse
      $$ [$Hpkg $Hc $Hn $Hk $Hcl $Hpco $Hpre] as ⟨Hk, Hcl, HQ⟩
    ihave HQ := ite_true_ent hc1 $$ HQ
    iunfold parCauseQ at HQ
    icases HQ with ⟨%b, %net₂, %xnet₂, %Hb, #Hlb2, #Hxlb2, Hv, Hl⟩
    rw [hc2] at *
    iapply HΦ
    iframe Hk Hcl Hv Hl
    isplitl
    · iapply (parCauseB2_alive γ j _ null net₂ xnet₂).2
      iframe Hlb2 Hxlb2
      iapply causeOwn_told γ.toAntNames j { v with told := b } Hb.1
    ipureintro
    exact ⟨fun h0 => ⟨rfl, hz h0⟩, fun _ => Hb.1, Hb.2.2.1, Hb.2.2.2⟩
  · icases causeOwn_pendingB2 γ.toAntNames j v cl $$ Hco with ⟨%o, Hpco, %Ho⟩
    have hcs := causeStep_isSome o _ Ho false fuse
    have hc1 : (causeStep o false fuse).1 = false := by rw [hcs]; simpa using hrec
    have hc2 : (causeStep o false fuse).2.1 = true := by
      rw [hcs]
      cases hb : decide (v.byE = go!"recv" ∧ v.told = false) <;> simp [hb] at hrec ⊢
      exact emitStep_kill hrec
    have hnz : fuse ≠ W64 0 := by
      intro h0; rw [causeStep_zero o fuse (by rw [h0]; rfl)] at hc1; cases hc1
    ihave Hpre : (if (causeStep o false fuse).1 then reports γ.strm
        (o.toList.map (atNode (AntSim.nameOf (AntSim.nodeId j)))) (emp : IProp GF)
        else emp) $$ []
    · iapply ite_false_intro hc1
      iempintro
    wp_apply wp_reportCause c γ n j cl o emp false fuse
      $$ [$Hpkg $Hc $Hn $Hk $Hcl $Hpco $Hpre] as ⟨Hk, Hcl, -⟩
    rw [hc2] at *
    iapply HΦ
    iframe Hk Hcl
    isplitl [Hv]
    · iExactEq Hv; rfl
    iframe Hl
    isplitl
    · iapply (parCauseB2_dead_null (GF := GF) γ j _ net₀ xnet₀)
    ipureintro
    exact ⟨fun h0 => absurd h0 hnz, fun h => Bool.noConfusion h, List.prefix_refl net₀,
      List.prefix_refl xnet₀⟩


end proof

end AntHarness
end EtcdGrove
end Perennial
