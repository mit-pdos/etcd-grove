/-
Lean-first (no Rocq counterpart). #33 parity B2, driver group E: `DrainB2Tail.lean`'s
`drainSendB2.stmt` proved: `node.drain`'s send loop under B2 (`node.drain.sendE`; `DrainB1SendWp`'s
over B2's vocabulary, with `parReqB2`'s kill outcomes): each message frozen first; after `parallel`
(`early`) its requests skipped (`continue`: sent already); for each other one, the cause reported
(`reportCause`, `causeOwn_reportB2`), the `send` report emitted (`report_updB2`: a protocol message's
`sendHstepD`, a transfer message's `sendXHstepD`), the message handed to `sendMsg`; a kill on the way
(a fuse burning out in `reportCause` or `emit`) leaves the rest unreported and unsent, and the
iteration's state dead (`drainDeadB2`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2ParReqWp
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2Tail
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2Exit

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- **`send` of a transfer message over `AntSimD`** (`antSim_sendX_in`'s, B2; PENDING the lead's
approval, for the Sim helper): sync storage, no batching, no `mem` queued and no split write. -/
abbrev antSim_sendXD_in.law : Prop :=
  ∀ (msk : AntSim.SimMask), msk ≤ AntSim.mskB2 →
  ∀ (R : AntSim.RunCfg) (dec : CCDec) (S : AntCheck.State) (V : Fin R.N → AntSim.NodeView)
    (net : List Msg) (xnet : List XMsg) (evs : List AntCheck.Event) (G : AntSim.RaftFacts)
    (n : Fin R.N) (x : XMsg) (rest : List XMsg),
    AntSim.InMask msk R net xnet → AntSim.SimPreD R dec S V net xnet evs G → R.md.async = false →
    R.drv.batch = false → (V n).xpend = x :: rest → AntSim.Told (V n) → (V n).parts = [] →
    (V n).mems = [] →
    AntSim.SimStepD R dec evs G (AntSim.evSendX (AntSim.nodeId n) (V n).byE x)
      (AntSim.setV V n { V n with xpend := rest, undo := none, made := true }) net (xnet ++ [x])

/-- **A transfer message's `send` report's B2 step** (`sendXHstep`'s over `SimPreD`). -/
theorem sendXHstepD (h_sx : antSim_sendXD_in.law) {R : AntSim.RunCfg} {dec : CCDec}
    (msk : AntSim.SimMask) (hmsk : msk ≤ AntSim.mskB2) (j : Fin R.N) (v : AntSim.NodeView) (x : XMsg)
    (rest : List XMsg) (net₀ : List Msg) (xnet₀ : List XMsg)
    (hinm : ∀ S V net xnet, AntSim.AntSimD R dec S V net xnet → AntSim.InMask msk R net xnet)
    (hasync : R.md.async = false) (hbat : R.drv.batch = false) (hxp : v.xpend = x :: rest)
    (htold : AntSim.Told v) (hparts : v.parts = []) (hmems : v.mems = []) :
    ∀ (evs : List AntCheck.Event) (S : AntCheck.State) (V : Fin R.N → AntSim.NodeView)
      (net : List Msg) (xnet : List XMsg) (G0 G : AntSim.RaftFacts),
      AntSim.SimPreD R dec S V net xnet evs G0 → (∀ i : Fin R.N, (V i).r.full ∈ G0.logs) →
      G = G0 → V j = v → net₀ <+: net → xnet₀ <+: xnet →
      AntSim.SimStepD R dec evs G (AntSim.evSendX (AntSim.nodeId j) v.byE x)
          (AntSim.setV V j (sendXView v rest)) (net ++ []) (xnet ++ [x]) ∧
        AntSim.RaftLaws G ∧
        ∀ i : Fin R.N, (AntSim.setV V j (sendXView v rest) i).r.full ∈ G.logs := by
  intro evs S V net xnet G0 G hpre hlogs hG hVj _ _
  subst hVj; subst hG
  refine ⟨?_, hpre.2.2.1, setV_logs hlogs (fun _ h => h) (hlogs j)⟩
  simp only [List.append_nil]
  exact h_sx msk hmsk R dec S V net xnet evs _ j x rest (hinm S V net xnet hpre.2.1) hpre hasync hbat
    hxp htold hparts hmems

/-- **The pending transfer messages' facts** out of `NodeOkD`. -/
theorem xpendFactsD_of {R : AntSim.RunCfg} {dec : CCDec} {S : AntCheck.State} {net : List Msg}
    {j : Fin R.N} {v : AntSim.NodeView} (h : AntSim.NodeOkD R dec S net j v) :
    ∀ x ∈ v.xpend, AntSim.XPendOk R.N (AntSim.nodeId j) v.ps x :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- A request has no transfer reading. -/
theorem req_xmsgOf_none {st : MsgSt} (hr : isRequestTy st.msg.Type' = true) : xmsgOf st = none := by
  cases h : xmsgOf st with
  | none => rfl
  | some x =>
    exfalso
    rcases (xmsgOf_type h).1 with h1 | h1 <;> rw [h1] at hr <;> revert hr <;> decide

/-- The send loop's pending protocol messages from the `i`th message on (the skipped requests left
out). -/
abbrev sendPend (early : Bool) (ms : List QMsg) (i : Nat) : List Msg :=
  ((ms.drop i).filter (fun m => !(early && isRequestTy m.st.msg.Type'))).filterMap (fun m => absMsgOf m.st)

theorem sendPend_some {early : Bool} {ms : List QMsg} {i : Nat} (hi : i < ms.length) {q : Msg}
    (hq : absMsgOf ms[i].st = some q) (hp : (!(early && isRequestTy ms[i].st.msg.Type')) = true) :
    sendPend early ms i = q :: sendPend early ms (i + 1) := by
  unfold sendPend
  rw [List.drop_eq_getElem_cons hi]
  simp only [List.filter_cons, hp, ↓reduceIte, List.filterMap_cons, hq]

theorem sendPend_none {early : Bool} {ms : List QMsg} {i : Nat} (hi : i < ms.length)
    (hq : absMsgOf ms[i].st = none) : sendPend early ms i = sendPend early ms (i + 1) := by
  unfold sendPend
  rw [List.drop_eq_getElem_cons hi]
  cases hp : (!(early && isRequestTy ms[i].st.msg.Type')) <;>
    simp only [List.filter_cons, hp, ↓reduceIte, Bool.false_eq_true, List.filterMap_cons, hq]

theorem sendPend_skip {early : Bool} {ms : List QMsg} {i : Nat} (hi : i < ms.length)
    (hp : (!(early && isRequestTy ms[i].st.msg.Type')) = false) :
    sendPend early ms i = sendPend early ms (i + 1) := by
  unfold sendPend
  rw [List.drop_eq_getElem_cons hi]
  simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]

/-- **The send loop's pure invariant** after the first `i` messages: the sent lists' lower bounds
grown, never killed without restarts, the view `v₁` but for its pending lists, `told` and the undo
record; alive, the pending lists the messages' from the `i`th on. -/
def SendInvB2 (v₁ : AntSim.NodeView) (net₁ : List Msg) (xnet₁ : List XMsg) (early : Bool)
    (ms : List QMsg) (i : Nat) (rst : Bool) (dd : Bool) (ff : w64) (vv : AntSim.NodeView)
    (net : List Msg) (xnet : List XMsg) : Prop :=
  net₁ <+: net ∧ xnet₁ <+: xnet ∧ (rst = false → dd = false ∧ ff = W64 0) ∧
    (∃ (P : List Msg) (X : List XMsg) (T : Bool) (U : Option AntSim.DurW) (M : Bool),
      vv = { v₁ with pend := P, xpend := X, told := T, undo := U, made := M } ∧
      (dd = false → P = sendPend early ms i ∧ X = (ms.drop i).filterMap (fun m => xmsgOf m.st)))

theorem sendInvB2_skip {v₁ : AntSim.NodeView} {net₁ : List Msg} {xnet₁ : List XMsg} {early : Bool}
    {ms : List QMsg} {i : Nat} {rst dd : Bool} {ff : w64} {vv : AntSim.NodeView} {net : List Msg}
    {xnet : List XMsg} (hi : i < ms.length) (hp : (!(early && isRequestTy ms[i].st.msg.Type')) = false)
    (hx : xmsgOf ms[i].st = none) (h : SendInvB2 v₁ net₁ xnet₁ early ms i rst dd ff vv net xnet) :
    SendInvB2 v₁ net₁ xnet₁ early ms (i + 1) rst dd ff vv net xnet := by
  obtain ⟨hn, hx', hr, P, X, T, U, M, hv, hPX⟩ := h
  exact ⟨hn, hx', hr, P, X, T, U, M, hv, fun h0 => ⟨(hPX h0).1.trans (sendPend_skip hi hp),
    (hPX h0).2.trans (filterMap_drop_none (f := fun m => xmsgOf m.st) hi hx)⟩⟩

end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]
variable [check_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.check.Assumptions]

/-- The per-message form of the send loop: a request `parallel` sent already, or a frozen message. -/
abbrev sentFormB2 (e : Bool) (m : QMsg) : IProp GF :=
  if e && isRequestTy m.st.msg.Type' then msgPtsC (GF := GF) m.loc DFrac.discard DFrac.discard false m.st
  else frozenMsg (GF := GF) m.loc m.st

/-- **The `Ready`'s messages frozen** (but the requests `parallel` sent already). -/
theorem bigSepL_freezeB2 (e : Bool) : ∀ (L : List QMsg),
    ([∗list] m ∈ L, if e && isRequestTy m.st.msg.Type' then
        msgPtsC (GF := GF) m.loc DFrac.discard DFrac.discard false m.st
      else msgOwnZ (GF := GF) false m.loc (readyDq m.st) m.st) ⊢
      |==> [∗list] m ∈ L, sentFormB2 (GF := GF) e m
  | [] => by
    iintro -
    imodintro
    iapply (BigSepL.bigSepL_nil (Φ := fun _ (m : QMsg) => sentFormB2 (GF := GF) e m)).2
    iempintro
  | a :: L => by
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Ha, Hl⟩
    imod bigSepL_freezeB2 e L $$ Hl with Hl
    iapply BigSepL.bigSepL_cons.2
    by_cases hr : (e && isRequestTy a.st.msg.Type') = true
    · rw [if_pos hr]
      imodintro
      unfold sentFormB2
      rw [if_pos hr]
      iframe Ha Hl
    · rw [if_neg hr]
      imod msgOwnZ_frozen _ _ _ $$ Ha with Ha
      imodintro
      unfold sentFormB2
      rw [if_neg hr]
      iframe Ha Hl

/-- After the loop: every message `msgPtsC` (`drainSentB1`'s form). -/
theorem bigSepL_sentFormB2_ptsC (e : Bool) (L : List QMsg) :
    ([∗list] m ∈ L, sentFormB2 (GF := GF) e m) ⊢
      [∗list] m ∈ L, msgPtsC (GF := GF) m.loc DFrac.discard DFrac.discard false m.st := by
  apply BigSepL.bigSepL_mono
  intro _ m _
  unfold sentFormB2
  by_cases hr : (e && isRequestTy m.st.msg.Type') = true
  · rw [if_pos hr]
  · rw [if_neg hr]; exact frozenMsg_ptsC _ _

/-- The messages as the write (or `parallel`) left them, in one form. -/
theorem drainMsgs_commonB2 (γ : AntNamesB2) (j : Fin γ.R.N) (I : DrainIterB1) (early : Bool) :
    (if early then drainMsgsParB2 (GF := GF) γ j I else drainMsgsB1 γ.toAntNames j I) ⊢
      I.rd.Messages' ↦* I.ms.map QMsg.loc ∗ ownSliceCap Loc I.rd.Messages' (DFrac.own 1) ∗
      ([∗list] m ∈ I.ms, if early && isRequestTy m.st.msg.Type' then
          msgPtsC (GF := GF) m.loc DFrac.discard DFrac.discard false m.st
        else msgOwnZ (GF := GF) false m.loc (readyDq m.st) m.st) ∗
      ([∗list] q ∈ I.ms, releasedRaftMsg γ.raft.raftNames (AntSim.nodeId j) q.st) ∗
      ⌜∀ q ∈ I.ms, DrainMsgOkB1 γ.R I.rs.tc q⌝ := by
  cases early
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    iintro H
    iunfold drainMsgsB1 at H
    iexact H
  · simp only [↓reduceIte, Bool.true_and]
    iintro H
    iunfold drainMsgsParB2 at H
    iexact H

/-- **`drainMidB2` opened for the send loop**: the kill fields, the cause cell against the view, the
view's fragment, the sent lists' lower bounds, the term ceiling's lower bound, the view's pure facts;
closed again alive at the view but for its pending lists, `told` and undo record (`drainMidB2`), or
dead (`drainDeadB2`). -/
theorem drainMidB2_open (h_tlp : rnTermLB_persistent.law (GF := GF) (hG := hG))
    (γ : AntNamesB2) (j : Fin γ.R.N) (n : Loc) (I : DrainIterB1) (v : AntSim.NodeView)
    (net : List Msg) (xnet : List XMsg) (has : γ.mode.Async' = false) (hbt : γ.mode.Batch' = false) :
    drainMidB2 (GF := GF) γ j n I v net xnet ⊢ ∃ (fuse : w64) (cl : Loc),
      killOwn n false fuse ∗ n.[H.node, go!"cause"] ↦ cl ∗ causeOwn γ.toAntNames j v cl ∗
      viewFrag γ.toAntNames j v ∗ sentLb γ.toAntNames net ∗ xsentLb γ.toAntNames xnet ∗
      □ rnTermLB γ.raft I.rs₂.tc ∗
      ⌜(γ.mode.Restarts' = false → fuse = W64 0) ∧ v.mems = [] ∧ v.parts = [] ∧ v.byE = I.v.byE ∧
        I.OkB2 γ.toAntNames j⌝ ∗
      ((∀ (P : List Msg) (X : List XMsg) (T : Bool) (U : Option AntSim.DurW) (M : Bool)
          (net' : List Msg) (xnet' : List XMsg) (fuse' : w64) (cl' : Loc),
          ⌜γ.mode.Restarts' = false → fuse' = W64 0⌝ -∗ killOwn n false fuse' -∗
          n.[H.node, go!"cause"] ↦ cl' -∗
          causeOwn γ.toAntNames j { v with pend := P, xpend := X, told := T, undo := U, made := M } cl' -∗
          viewFrag γ.toAntNames j { v with pend := P, xpend := X, told := T, undo := U, made := M } -∗
          sentLb γ.toAntNames net' -∗ xsentLb γ.toAntNames xnet' -∗
          drainMidB2 γ j n I { v with pend := P, xpend := X, told := T, undo := U, made := M } net' xnet') ∧
       (∀ (P : List Msg) (X : List XMsg) (T : Bool) (U : Option AntSim.DurW) (M : Bool)
          (fuse' : w64) (cl' : Loc) (o : Option AntCheck.Event),
          ⌜γ.mode.Restarts' = true⌝ -∗ killOwn n true fuse' -∗ n.[H.node, go!"cause"] ↦ cl' -∗
          pendingCause cl' o -∗
          viewFrag γ.toAntNames j { v with pend := P, xpend := X, told := T, undo := U, made := M } -∗
          drainDeadB2 γ j n I)) := by
  haveI := h_tlp γ.raft I.rs₂.tc
  iintro Hmid
  iunfold drainMidB2 at Hmid
  icases Hmid with ⟨%x, %g, %hsl, Hrn, Hraw, Hrest, Hgv, Hdur, Hfree, Hdf, #Hce, Hrs, #Hrso, %Hp⟩
  iunfold loopRestB2 at Hrest
  icases Hrest with ⟨%d₁, %ms, %cl, %csl, %role, %applied, %fuse, %dk, %si, %hn, #Hd0, Hms, Hrole, Hhs,
    Hcause, Happl, Hconf, Hkill, Hv, Hdisk, %Hvn, Hstor, %Hsto, #Htlb, Hbud, %Hhold, Hmem, #Hhsro,
    %Hpv, #Hcs, #Hrq, %Hc0, #Hlb, #Hxlb, Hco⟩
  icases nodeMemB2_mems_nil γ j n v x g I.rs₂.phs I.rs₂.dur I.rs₂.dur has hbt $$ Hmem with ⟨%Hmn, Hmem⟩
  obtain ⟨hhn, hdkv, hparts⟩ := Hpv.2.2.2.2 has
  iexists fuse, cl
  iframe Hkill Hcause Hco Hv Hlb Hxlb Htlb
  isplitr
  · ipureintro; exact ⟨Hvn.2.2, Hmn, hparts, Hp.2.2.2.2.1, Hp.2.2.2.2.2.2⟩
  isplit
  · iintro %P %X %T %U %M %net' %xnet' %fuse' %cl' %Hf Hkill Hcause Hco Hv #Hlb' #Hxlb'
    ihave Hmem := nodeMemB2_view γ j n v { v with pend := P, xpend := X, told := T, undo := U, made := M }
      x g I.rs₂.phs I.rs₂.phs I.rs₂.dur I.rs₂.dur I.rs₂.dur I.rs₂.dur false none has hbt
      (fun _ => ⟨Hmn, rfl⟩) $$ Hmem
    iunfold drainMidB2
    iexists x, g, hsl
    iframe Hrn Hraw Hgv Hdur Hfree Hdf Hce Hrs Hrso
    isplitl
    · iunfold loopRestB2
      iexists d₁, ms, cl', csl, role, applied, fuse', dk, si, hn
      rw [show readsOwn (GF := GF) γ.toAntNames ({ v with pend := P, xpend := X, told := T, undo := U, made := M } : AntSim.NodeView) = readsOwn γ.toAntNames v from rfl]
      iframe Hd0 Hms Hrole Hhs Hcause Happl Hconf Hkill Hv Hdisk Hstor Htlb Hbud Hmem Hhsro Hcs Hrq Hlb'
        Hxlb' Hco
      ipureintro
      exact ⟨⟨Hvn.1, .inl hdkv, Hf⟩, Hsto, Hhold, ⟨Hpv.1, Hpv.2.1, Hpv.2.2.1, Hpv.2.2.2.1,
        fun _ => ⟨hhn, hdkv, hparts⟩⟩, Hc0⟩
    · ipureintro; exact Hp
  · iintro %P %X %T %U %M %fuse' %cl' %o %Hr Hkill Hcause Hpc Hv
    ihave Hmem := nodeMemB2_view γ j n v { v with pend := P, xpend := X, told := T, undo := U, made := M }
      x g I.rs₂.phs I.rs₂.phs I.rs₂.dur I.rs₂.dur I.rs₂.dur I.rs₂.dur false none has hbt
      (fun _ => ⟨Hmn, rfl⟩) $$ Hmem
    ihave Hmem := nodeMemB2_kill γ j n _ x g I.rs₂.phs I.rs₂.dur I.rs₂.dur none $$ Hmem
    iunfold drainDeadB2
    iexists { v with pend := P, xpend := X, told := T, undo := U, made := M }, d₁, ms, hsl, cl', csl, role,
      applied, fuse', dk, si, x, g, I.rs₂.dur, hn, o
    iframe Hd0 Hrn Hms Hrole Hhs Hcause Hpc Happl Hconf Hkill Hv Hdisk Hstor Hraw Hgv Hdur Htlb Hbud Hmem
      Hhsro Hdf Hce Hrs Hrso
    ipureintro
    exact ⟨⟨Hvn.1, .inl hdkv, Hr, Hp.2.2.2.2.1, Hp.2.1, Hp.1, Hp.2.2.2.2.2.2⟩, Hsto, Hhold⟩

/-- `wp_slice_range_ro` with a body that may `continue`. -/
theorem wp_slice_range_ro_c {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (t : go.GoType)
    [IntoValTyped (GF := GF) V t] (sl : GoSlice) (vs : List V) (dq : DFrac) (body : GoFunc)
    (P : Nat → IProp GF) (Φ : val → IProp GF) :
    sl ↦*{dq} vs -∗ P 0 -∗
    □ (∀ (i : Nat) (x : V), ⌜vs[i]? = some x⌝ -∗ P i -∗ sl ↦*{dq} vs -∗
        WP (App (App (Val #body) (Val #(W64 i))) (Val #x))
          {{ bv, ⌜bv = executeVal ∨ bv = continueVal⌝ ∗ P (i + 1) ∗ sl ↦*{dq} vs }}) -∗
    (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) -∗
    WP (App (App (Val (slice.forRange t)) (Val #sl)) (Val #body)) {{ Φ }} := by
  iintro Hs HP #Hiter HΦ
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  unfold slice.forRange
  wp_auto
  ihave Hinv : (∃ (j : Nat), "i" ∷ i_ptr ↦ W64 j ∗ "HP" ∷ P j ∗ "Hs" ∷ sl ↦*{dq} vs ∗
      "HΦ" ∷ (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) ∗ "%Hj" ∷ ⌜j ≤ vs.length⌝ :
      IProp GF) $$ [i HP Hs HΦ]
  · iexists 0
    iframe
    ipureintro; omega
  wp_for Hinv
  by_cases hj : j < vs.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    obtain ⟨x, hx⟩ : ∃ x, vs[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index (t := t) sl (sint.Z (W64 (j : Int))) vs dq x h0) $$ [Hs] as Hs
    · iframe; ipureintro; rw [hsj]; exact hx
    iapply wp_wand $$ (Hiter $$ %j %x %hx HP Hs)
    iintro %bv ⟨%hbv, HP, Hs⟩
    have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    have hj1 : j + 1 ≤ vs.length := hj
    rcases hbv with rfl | rfl
    · iapply wp_for_post_do
      wp_auto
      iframe
      iexists (j + 1)
      rw [hw]
      iframe
      ipureintro; exact hj1
    · iapply wp_for_post_continue
      wp_auto
      iframe
      iexists (j + 1)
      rw [hw]
      iframe
      ipureintro; exact hj1
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hjl : j = vs.length := by omega
    subst hjl
    iapply HΦ $$ HP Hs

/-- What a message's `send` report gives back (`report_updB2`'s `Φ`). -/
def sendQB2 (γ : AntNamesB2) (j : Fin γ.R.N) (q : Qp) (v' : AntSim.NodeView) (net₂ : List Msg)
    (xnet₂ : List XMsg) (add : List Msg) (xadd : List XMsg) : IProp GF :=
  iprop(viewFrag γ.toAntNames j v' ∗ runLive γ q ∗
    (∃ (net : List Msg) (xnet : List XMsg), sentLb γ.toAntNames net ∗ xsentLb γ.toAntNames xnet ∗
      ⌜net₂ <+: net ∧ (∀ m ∈ add, m ∈ net) ∧ xnet₂ <+: xnet ∧ ∀ y ∈ xadd, y ∈ xnet⌝))

/-- **The send loop's invariant** after the first `i` messages (`mp` the loop variable's cell): the
locals, the kill fields, the cause cell, the view's fragment, the messages in their send form, the
run's liveness share and the network's adder. -/
def sendLoopB2 (np bp rdp ep c n : Loc) (γ : AntNamesB2) (j : Fin γ.R.N) (I : DrainIterB1)
    (early : Bool) (v₁ : AntSim.NodeView) (net₁ : List Msg) (xnet₁ : List XMsg) (q : Qp) (mp : Loc)
    (i : Nat) : IProp GF :=
  iprop(∃ (dd : Bool) (ff : w64) (cc : Loc) (vv : AntSim.NodeView) (net : List Msg)
      (xnet : List XMsg) (x : Loc),
    np ↦ n ∗ bp ↦ I.v.byE ∗ rdp ↦ I.rd ∗ ep ↦ early ∗ killOwn n dd ff ∗
    n.[H.node, go!"cause"] ↦ cc ∗ viewFrag γ.toAntNames j vv ∗ parCauseB2 γ j dd vv cc net xnet ∗
    ⌜SendInvB2 v₁ net₁ xnet₁ early I.ms i γ.mode.Restarts' dd ff vv net xnet⌝ ∗
    mp ↦ x ∗ ([∗list] m ∈ I.ms, sentFormB2 early m) ∗
    runLive γ q ∗ netAdder c γ.toAntNames q ∗ threadTok)

end proof

attribute [-instance] pure_wp_slice_for_range

section send
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]
variable [check_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.check.Assumptions]

set_option maxHeartbeats 8000000 in
/-- **`drainSendB2.stmt`**: the range loop at `sendLoopB2`. -/
theorem drainSendB2
    (h_vu : view_update.law (GF := GF))
    (h_tlp : rnTermLB_persistent.law (GF := GF) (hG := hG))
    (h_le : rnTermLB_le.law (GF := GF) (hG := hG))
    (h_sx : antSim_sendXD_in.law)
    (wp_isRequest : isRequest.spec (GF := GF) (hG := hG))
    (wp_reportCause : node.reportCause.specB2 (GF := GF) (hG := hG))
    (wp_sendEv : node.sendEv.specB2 (GF := GF) (hG := hG))
    (wp_emit : node.emit.specB2 (GF := GF) (hG := hG))
    (wp_sendMsg : node.sendMsg.specB2 (GF := GF) (hG := hG)) :
    drainSendB2.stmt (GF := GF) (hG := hG) := by
  intro hTB np bp rdp ep c n γ j I early v₁ net₁ xnet₁ qp K Φ has hbt hspl hp1 hx1
  iintro ⟨#Hpkg, #Hc, #Hn, %Hb2, Hnp, Hbp, Hrdp, Hep, Hmid, Hmsgs, Hexit, Htt, HΦ⟩
  ihave #Hc' := Hc
  iunfold antClusterB2 at Hc'
  icases Hc' with ⟨%cfg, %r, %ns, %stop, -, -, %Hmode, -⟩
  obtain ⟨hs, hcc, hfw⟩ := rMd_flags_b2 Hmode.2 Hb2
  obtain ⟨hasR, hbtR⟩ := rMd_sync_b2 Hmode.2 has hbt
  have hss : γ.mode.SnapStatus' = false := Hb2.1
  have hinm := inMask_b2_run (dec := γ.dec) Hmode.2 Hb2 has Hb2.2.2.2.2.1
  have hfwd : γ.mode.Forward' = false := by
    obtain ⟨-, -, -, -, -, -, hf7, -⟩ := Hmode.1
    cases h : γ.mode.Forward'
    · rfl
    · have := hf7 h; rw [Hb2.2.2.2.1] at this; cases this
  iunfold nodeExitB2 at Hexit
  icases Hexit with ⟨Hl, Hadd⟩
  icases drainMidB2_open h_tlp γ j n I v₁ net₁ xnet₁ has hbt $$ Hmid with ⟨%fuse, %cl, Hk, Hcl, Hco,
    Hvf, #Hlb, #Hxlb, #Htlb, %Hv1, Hclose⟩
  obtain ⟨hfz0, hmems, hparts, hby1, hok⟩ := Hv1
  -- the pending messages' facts at `v₁`
  imod drain_peekB2 h_vu c γ j qp v₁ $$ [$Hc $Hvf $Hl] with ⟨%Hpk, Hvf, Hl⟩
  obtain ⟨S₀, netS, hok0⟩ := Hpk
  have hpk := pendFactsD_of hok0 hbtR
  have hxk := xpendFactsD_of hok0
  -- the messages in their send form
  icases drainMsgs_commonB2 γ j I early $$ Hmsgs with ⟨Hsl, Hcap, Hown, #Hrm, %Hmok⟩
  imod bigSepL_freezeB2 early I.ms $$ Hown with Hfz
  obtain ⟨-, -, -, -, -, -, hax, hxr, htrf, -, htc, -, -⟩ := hok
  unfold github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node.drain.sendE
  icases typedPointsto_not_null_dup _ _ _ $$ Hrdp with ⟨Hrdp, %Hrnn⟩
  iStructNamed Hrdp
  wp_pure
  wp_auto
  ihave Hrdp : (rdp ↦ I.rd : IProp GF) $$ [SoftState HardState ReadStates Entries Snapshot
      CommittedEntries Messages MustSync]
  · iapply typedPointsto_combine _ _ _ Hrnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  wp_apply (wp_slice_range_ro_c (V := Loc) _ I.rd.Messages' (I.ms.map QMsg.loc) (DFrac.own 1) _
    (sendLoopB2 np bp rdp ep c n γ j I early v₁ net₁ xnet₁ qp m_ptr))
    $$ Hsl [Hnp Hbp Hrdp Hep Hk Hcl Hvf Hco m Hfz Hl Hadd Htt]
  · iunfold sendLoopB2
    iexists false, fuse, cl, v₁, net₁, xnet₁, _
    iframe Hnp Hbp Hrdp Hep Hk Hcl Hvf m Hfz Hl Hadd Htt
    isplitl [Hco]
    · iapply (parCauseB2_alive γ j v₁ cl net₁ xnet₁).2
      iframe Hco Hlb Hxlb
    ipureintro
    refine ⟨List.prefix_refl _, List.prefix_refl _, fun h => ⟨rfl, hfz0 h⟩, v₁.pend, v₁.xpend, v₁.told,
      v₁.undo, v₁.made, rfl, fun _ => ⟨by rw [hp1, sendPend, List.drop_zero], by rw [hx1, List.drop_zero]⟩⟩
  · imodintro
    iintro %i %x %hx HP Hs
    iunfold sendLoopB2 at HP
    icases HP with ⟨%dd, %ff, %cc, %vv, %net, %xnet, %x0, Hnp, Hbp, Hrdp, Hep, Hk, Hcl, Hvf, Hpc, %Hinv,
      Hm, Hfz, Hl, Hadd, Htt⟩
    have hi : i < I.ms.length := by
      have := (List.getElem?_eq_some_iff.1 hx).1; simpa using this
    have hxe : x = I.ms[i].loc := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hi] at hx
      exact (Option.some.inj hx).symm
    subst hxe
    have hmem : I.ms[i] ∈ I.ms := List.getElem_mem hi
    obtain ⟨hT, hN, hS⟩ := Hmok I.ms[i] hmem
    have hterm : uint.Z I.ms[i].st.msg.Term' < 2 ^ 61 := by omega
    ihave #Hrr := BigSepL.bigSepL_lookup (Φ := fun _ q => releasedRaftMsg (GF := GF) γ.raft.raftNames
      (AntSim.nodeId j) q.st) (List.getElem?_eq_getElem hi) $$ Hrm
    ihave #Hrq := releasedRaftMsg_raft γ.raft.raftNames (AntSim.nodeId j) I.ms[i].st $$ Hrr
    ihave %Hsent := isRaftMsg_shape_s γ.raft.raftNames (AntSim.nodeId j) I.ms[i].st $$ Hrq
    ihave %Hres := isRaftMsg_resps γ.raft.raftNames (AntSim.nodeId j) I.ms[i].st $$ Hrq
    ihave Hacc := (BigSepL.bigSepL_lookup_acc (Φ := fun _ (m : QMsg) => sentFormB2 (GF := GF) early m)
      (List.getElem?_eq_getElem hi)).1 $$ Hfz
    icases Hacc with ⟨Hq, Hback⟩
    wp_auto
    by_cases hskip : (early && isRequestTy I.ms[i].st.msg.Type') = true
    · -- a request `parallel` sent already: `continue`
      have he : early = true := by revert hskip; cases early <;> simp
      have hr : isRequestTy I.ms[i].st.msg.Type' = true := by rw [he] at hskip; simpa using hskip
      subst he
      ihave HpC := ite_true_ent hskip $$ Hq
      wp_auto
      wp_apply wp_isRequest I.ms[i].loc DFrac.discard DFrac.discard false I.ms[i].st
        $$ [$Hpkg $HpC] as HpC
      rw [hr]
      wp_auto
      ihave Hq := ite_true_intro (Q := frozenMsg (GF := GF) I.ms[i].loc I.ms[i].st) hskip $$ HpC
      ihave Hfz := Hback $$ %I.ms[i] Hq
      rw [List.set_getElem_self]
      isplitr
      · ipureintro; right; rfl
      iframe Hs
      iunfold sendLoopB2
      iexists dd, ff, cc, vv, net, xnet, I.ms[i].loc
      iframe Hnp Hbp Hrdp Hep Hk Hcl Hvf Hpc Hm Hfz Hl Hadd Htt
      ipureintro
      exact sendInvB2_skip hi (by rw [hskip]; rfl) (req_xmsgOf_none hr) Hinv
    have hskip' : (early && isRequestTy I.ms[i].st.msg.Type') = false := by simpa using hskip
    have hp : (!(early && isRequestTy I.ms[i].st.msg.Type')) = true := by rw [hskip']; rfl
    ihave #Hfq := ite_false_ent hskip' $$ Hq
    ihave HpC := frozenMsg_ptsC _ _ $$ Hfq
    -- the guard: no `continue`
    wp_bind (If (If _ _ _) _ _)
    iapply (wp_wand (Φ := fun w => iprop(⌜w = executeVal⌝ ∗ m_ptr ↦ I.ms[i].loc ∗
        msgPtsC (GF := GF) I.ms[i].loc DFrac.discard DFrac.discard false I.ms[i].st))) $$ [HpC Hm]
    · cases early
      · wp_auto
        iframe HpC Hm
        ipureintro; rfl
      · have hr : isRequestTy I.ms[i].st.msg.Type' = false := by simpa using hskip'
        wp_auto
        wp_apply wp_isRequest I.ms[i].loc DFrac.discard DFrac.discard false I.ms[i].st
          $$ [$Hpkg $HpC] as HpC
        rw [hr]
        wp_auto
        iframe HpC Hm
        ipureintro; rfl
    iintro %w ⟨%Hw, Hm, -⟩
    subst Hw
    ihave Hq := ite_false_intro (P := msgPtsC (GF := GF) I.ms[i].loc DFrac.discard DFrac.discard false
      I.ms[i].st) hskip' $$ Hfq
    ihave Hfz := Hback $$ %I.ms[i] Hq
    rw [List.set_getElem_self]
    -- the message's facts
    have hmsg : I.ms[i].st.msg.Type' ≠ MsgSnap ∧ AllNormal I.ms[i].st.ents := by
      rcases hq : absMsgOf I.ms[i].st with _ | q
      · obtain ⟨x, hx⟩ : ∃ x, xmsgOf I.ms[i].st = some x := by
          rcases hax _ hmem with h | h
          · rw [hq] at h; cases h
          · exact Option.isSome_iff_exists.1 h
        have hxe := Hsent.2.2.2.2.2.2.1 (by rcases (xmsgOf_type hx).1 with h' | h' <;> simp [h'])
        exact ⟨xmsgOf_ne_snap hx, fun e he => by rw [hxe.1] at he; cases he⟩
      · have hq1 : q ∈ v₁.pend := by
          rw [hp1]; exact List.mem_filterMap.2 ⟨_, List.mem_filter.2 ⟨hmem, hp⟩, hq⟩
        have hns : q.ty ≠ .snap := pend_ne_snap (hpk q hq1).1 hs
        exact ⟨(absMsgOf_st hq hns).1, by rw [(absMsgOf_st hq hns).2]; exact (hpk q hq1).1.1 hcc⟩
    obtain ⟨hnsT, hnorm'⟩ := hmsg
    obtain ⟨hn, hx', hrs, P, X, T, U, M, hvv, hPX⟩ := Hinv
    wp_auto
    rcases dd with _ | _
    · -- alive
      have hPi := hPX rfl
      have hvby : vv.byE = I.v.byE := by rw [hvv]; exact hby1
      have hvparts : vv.parts = [] := by rw [hvv]; exact hparts
      have hvmems : vv.mems = [] := by rw [hvv]; exact hmems
      icases (parCauseB2_alive γ j vv cc net xnet).1 $$ Hpc with ⟨Hco, #Hlb0, #Hxlb0⟩
      by_cases hrec : (if decide (vv.byE = go!"recv" ∧ vv.told = false) then emitStep false ff
          else (true, false, ff)).1 = true
      · -- the cause reported (or none to report)
        ihave Hrep := causeOwn_reportB2 h_vu AntSim.mskB2 mskB2_le_self c γ j qp vv net xnet cc
          (parCauseQ γ j qp vv net xnet) hbtR hinm $$ [Hco Hvf Hl]
        · iframe Hc Hlb0 Hxlb0 Hco Hvf Hl
          iintro %b %net₂ %xnet₂ %Hb Hlb2 Hxlb2 Hvf Hl
          iunfold parCauseQ
          iexists b, net₂, xnet₂
          iframe Hlb2 Hxlb2 Hvf Hl
          ipureintro; exact Hb
        icases Hrep with ⟨%o, Hpco, %Ho, Hrep⟩
        have hcs := causeStep_isSome o _ Ho false ff
        have hc1 : (causeStep o false ff).1 = true := by rw [hcs]; exact hrec
        have hc2 : (causeStep o false ff).2.1 = false := by
          rw [hcs]
          cases hb : decide (vv.byE = go!"recv" ∧ vv.told = false) <;> simp [hb] at hrec ⊢
          exact emitStep_rec hrec
        ihave Hpre : (if (causeStep o false ff).1 then reports γ.strm
            (o.toList.map (atNode (AntSim.nameOf (AntSim.nodeId j)))) (parCauseQ γ j qp vv net xnet)
            else emp) $$ [Hrep]
        · iapply ite_true_intro hc1
          iexact Hrep
        wp_apply +noauto wp_reportCause c γ n j cc o (parCauseQ γ j qp vv net xnet) false ff
          $$ [$Hpkg $Hc $Hn $Hk $Hcl $Hpco $Hpre] as ⟨Hk, Hcl, HQ⟩
        ihave HQ := ite_true_ent hc1 $$ HQ
        rw [hc2]
        generalize hff2 : (causeStep o false ff).2.2 = ff2
        iunfold parCauseQ at HQ
        icases HQ with ⟨%b, %net₂, %xnet₂, %Hb, #Hlb2, #Hxlb2, Hvf, Hl⟩
        wp_take_receipt as Hr2
        ihave HpC := frozenMsg_ptsC _ _ $$ Hfq
        wp_apply +noauto wp_sendEv c γ n j I.v.byE I.ms[i].loc DFrac.discard DFrac.discard false
          I.ms[i].st hnsT hnorm' $$ [$Hpkg $Hc $Hn $HpC] as %p ⟨-, Hev, Hr3⟩
        wp_take_receipt as Hr4
        have hvb : ({ vv with told := b } : AntSim.NodeView).byE = I.v.byE := hvby
        have htold : AntSim.Told ({ vv with told := b } : AntSim.NodeView) := fun h => Hb.1 h
        haveI := h_tlp γ.raft I.ms[i].st.msg.Term'
        ihave #Htq := h_le γ.raft I.rs₂.tc I.ms[i].st.msg.Term' hT $$ Htlb
        by_cases hrec2 : (emitStep false ff2).1 = true
        · -- the message's report recorded
          have hfz : γ.mode.Restarts' = false → ff2 = W64 0 ∧ (emitStep false ff2).2.2 = W64 0 := by
            intro h0
            have hz : uint.Z ff = 0 := by rw [(hrs h0).2]; rfl
            rw [← hff2, causeStep_zero o ff hz, emitStep_zero ff hz]
            exact ⟨(hrs h0).2, (hrs h0).2⟩
          rcases habs : absMsgOf I.ms[i].st with _ | q
          · -- a transfer message
            obtain ⟨x, hx⟩ : ∃ x, xmsgOf I.ms[i].st = some x := by
              rcases hax _ hmem with h | h
              · rw [habs] at h; cases h
              · exact Option.isSome_iff_exists.1 h
            obtain ⟨hxo, hxz⟩ := hxr _ hmem x hx
            have htr : γ.R.md.transfer = true := by
              cases h : γ.R.md.transfer
              · have := htrf h _ hmem; rw [habs] at this; cases this
              · rfl
            have hxm : x ∈ v₁.xpend := by rw [hx1]; exact List.mem_filterMap.2 ⟨_, hmem, hx⟩
            obtain ⟨-, hdst, -, -⟩ := hxk x hxm
            have hxt := xmsgOf_type hx
            have hents : I.ms[i].st.ents = [] :=
              (Hsent.2.2.2.2.2.2.1 (by rcases hxt.1 with h' | h' <;> simp [h'])).1
            have hxterm : uint.Z x.term < 2 ^ 61 := by rw [hxt.2]; exact hterm
            obtain ⟨xrest, hxrest⟩ : ∃ xrest, xrest = (I.ms.drop (i + 1)).filterMap (fun m => xmsgOf m.st) :=
              ⟨_, rfl⟩
            have hxpend' : ({ vv with told := b } : AntSim.NodeView).xpend = x :: xrest := by
              show vv.xpend = _
              rw [hvv, hxrest]; exact hPi.2.trans (filterMap_drop_some (f := fun m => xmsgOf m.st) hi hx)
            ihave Hrc : ⧗ (AntSim.evSendX (AntSim.nodeId j) ({ vv with told := b } : AntSim.NodeView).byE
                x).weight $$ [Hr2 Hr4]
            · rw [evSendX_weight]
              iapply (receipt_add (GF := GF) 1 1).2
              iframe Hr2 Hr4
            ihave #Hext0 := factsExt_none (GF := GF) γ.toAntNames
            ihave Hrep := report_updB2 h_vu c γ j qp { vv with told := b }
              (sendXView { vv with told := b } xrest)
              (AntSim.evSendX (AntSim.nodeId j) ({ vv with told := b } : AntSim.NodeView).byE x)
              net₂ [] xnet₂ [x] (fun G0 G => G = G0)
              (sendQB2 γ j qp (sendXView { vv with told := b } xrest) net₂ xnet₂ [] [x])
              (evSendX_numsOk hxterm _ _) (evSendX_chgOk _ _ _)
              (sendXHstepD h_sx AntSim.mskB2 mskB2_le_self j _ x xrest net₂ xnet₂ hinm hasR hbtR hxpend'
                htold hvparts hvmems) $$ [Hvf Hl Hrc]
            · iframe Hc Hlb2 Hxlb2 Hext0 Hrc Hvf Hl
              iintro H
              iunfold sendQB2
              iexact H
            have hev : atNode (AntSim.nameOf (AntSim.nodeId j)) (sendEvM I.v.byE I.ms[i].st) =
                AntSim.evSendX (AntSim.nodeId j) ({ vv with told := b } : AntSim.NodeView).byE x := by
              rw [hvb]; exact sendEvM_x hx hxz hents hterm _ _
            ihave Hpre2 : (if (emitStep false ff2).1 then reports γ.strm
                [atNode (AntSim.nameOf (AntSim.nodeId j)) (sendEvM I.v.byE I.ms[i].st)]
                (sendQB2 γ j qp (sendXView { vv with told := b } xrest) net₂ xnet₂ [] [x])
                else emp) $$ [Hrep]
            · iapply ite_true_intro hrec2
              rw [hev]
              iexact Hrep
            wp_apply +noauto wp_emit c γ n j p (sendEvM I.v.byE I.ms[i].st)
              (sendQB2 γ j qp (sendXView { vv with told := b } xrest) net₂ xnet₂ [] [x])
              false ff2 $$ [$Hpkg $Hc $Hn $Hk $Hev $Hpre2] as %b' ⟨Hk, %Hb', HQ⟩
            subst Hb'
            ihave HQ := ite_true_ent hrec2 $$ HQ
            rw [emitStep_rec hrec2]
            iunfold sendQB2 at HQ
            icases HQ with ⟨Hvf, Hl, %net₃, %xnet₃, #Hlb3, #Hxlb3, %Hn3⟩
            ihave Hsf : (⌜false = true⌝ ∨ sendFacts (GF := GF) γ.toAntNames I.ms[i].st) $$ []
            · iright
              iapply sendFacts_of_x γ.toAntNames (AntSim.nodeId j) I.ms[i].st x
                (xnetFacts_of_ready hx hxo Hsent htr hdst ⟨j, rfl⟩ (hS x hx) hterm hxz)
              iframe Hrq Htq
              iapply xsentW_of_lb γ.toAntNames xnet₃ x (Hn3.2.2.2 x List.mem_cons_self)
              iexact Hxlb3
            ihave HpC := frozenMsg_ptsC _ _ $$ Hfq
            try wp_auto
            wp_apply wp_sendMsg c γ n j I.ms[i].loc false I.ms[i].st qp false (emitStep false ff2).2.2
              $$ [$Hpkg $Hc $Hn $Hk $Hadd $Htt $HpC $Hsf] as ⟨Hk, Hadd, Htt, -⟩
            · ipureintro; exact ⟨hss, Hres⟩
            isplitr
            · ipureintro; left; rfl
            iframe Hs
            ihave Hco := causeOwn_told (GF := GF) γ.toAntNames j (sendXView { vv with told := b } xrest) Hb.1
            iunfold sendLoopB2
            iexists false, (emitStep false ff2).2.2, null, sendXView { vv with told := b } xrest, net₃,
              xnet₃, I.ms[i].loc
            iframe Hnp Hbp Hrdp Hep Hk Hcl Hvf Hm Hfz Hl Hadd Htt
            isplitl [Hco]
            · iapply (parCauseB2_alive γ j _ null net₃ xnet₃).2
              iframe Hco Hlb3 Hxlb3
            ipureintro
            refine ⟨hn.trans (Hb.2.2.1.trans Hn3.1), hx'.trans (Hb.2.2.2.trans Hn3.2.2.1),
              fun h0 => ⟨rfl, (hfz h0).2⟩, P, xrest, b, none, true, ?_,
              fun _ => ⟨hPi.1.trans (sendPend_none hi habs), hxrest⟩⟩
            rw [hvv]
          · -- a protocol message
            have hq1 : q ∈ v₁.pend := by
              rw [hp1]; exact List.mem_filterMap.2 ⟨_, List.mem_filter.2 ⟨hmem, hp⟩, habs⟩
            obtain ⟨hmq, hpq⟩ := hpk q hq1
            have hns : q.ty ≠ .snap := pend_ne_snap hmq hs
            have hnums := hN q habs
            have hxn : xmsgOf I.ms[i].st = none := xmsgOf_none_of_absMsgOf (by rw [habs]; rfl)
            obtain ⟨rest, hrest⟩ : ∃ rest, rest = sendPend early I.ms (i + 1) := ⟨_, rfl⟩
            have hpend' : ({ vv with told := b } : AntSim.NodeView).pend = q :: rest := by
              show vv.pend = _
              rw [hvv, hrest]; exact hPi.1.trans (sendPend_some hi habs hp)
            ihave #Hmsg := isRaftMsg_isMessage_s γ.raft.raftNames (AntSim.nodeId j) I.ms[i].st q habs hns
              $$ Hrq
            ihave #Hext := sendExt_b1 γ.toAntNames q $$ Hmsg
            ihave Hrc : ⧗ (AntSim.evSend (AntSim.nodeId j) ({ vv with told := b } : AntSim.NodeView).byE
                q).weight $$ [Hr2 Hr3 Hr4]
            · rw [evSend_weight habs hns]
              iapply (receipt_add (GF := GF) (I.ms[i].st.ents.length + 1) 1).2
              iframe Hr4
              iapply (receipt_add (GF := GF) I.ms[i].st.ents.length 1).2
              iframe Hr3 Hr2
            ihave Hrep := report_updB2 h_vu c γ j qp { vv with told := b }
              (sendView { vv with told := b } rest)
              (AntSim.evSend (AntSim.nodeId j) ({ vv with told := b } : AntSim.NodeView).byE q)
              net₂ [q] xnet₂ [] (fun G0 G => FactsLe γ.R G0 G ∧ AntSim.RaftLaws G ∧ AntSim.MsgFacts G q)
              (sendQB2 γ j qp (sendView { vv with told := b } rest) net₂ xnet₂ [q] [])
              (evSend_numsOk habs hns hnums hterm _ _) (evSend_chgOk _ _ _)
              (sendHstepD AntSim.mskB2 mskB2_le_self j _ q _ net₂ xnet₂ hinm hasR hbtR hpend' htold
                (fun _ => hnums) hvparts (.inl hvmems)) $$ [Hvf Hl Hrc]
            · iframe Hc Hlb2 Hxlb2 Hext Hrc Hvf Hl
              iintro H
              iunfold sendQB2
              iexact H
            have hev : atNode (AntSim.nameOf (AntSim.nodeId j)) (sendEvM I.v.byE I.ms[i].st) =
                AntSim.evSend (AntSim.nodeId j) ({ vv with told := b } : AntSim.NodeView).byE q := by
              rw [hvb]; exact sendEvM_abs habs hns hnums hterm _ _
            ihave Hpre2 : (if (emitStep false ff2).1 then reports γ.strm
                [atNode (AntSim.nameOf (AntSim.nodeId j)) (sendEvM I.v.byE I.ms[i].st)]
                (sendQB2 γ j qp (sendView { vv with told := b } rest) net₂ xnet₂ [q] [])
                else emp) $$ [Hrep]
            · iapply ite_true_intro hrec2
              rw [hev]
              iexact Hrep
            wp_apply +noauto wp_emit c γ n j p (sendEvM I.v.byE I.ms[i].st)
              (sendQB2 γ j qp (sendView { vv with told := b } rest) net₂ xnet₂ [q] [])
              false ff2 $$ [$Hpkg $Hc $Hn $Hk $Hev $Hpre2] as %b' ⟨Hk, %Hb', HQ⟩
            subst Hb'
            ihave HQ := ite_true_ent hrec2 $$ HQ
            rw [emitStep_rec hrec2]
            iunfold sendQB2 at HQ
            icases HQ with ⟨Hvf, Hl, %net₃, %xnet₃, #Hlb3, #Hxlb3, %Hn3⟩
            ihave Hsf : (⌜false = true⌝ ∨ sendFacts (GF := GF) γ.toAntNames I.ms[i].st) $$ []
            · iright
              by_cases hprop : q.ty = .propose
              · iunfold sendFacts
                ileft
                ipureintro
                obtain ⟨ty, hty, hqe⟩ := absMsgOf_cases_s habs hns
                refine ⟨mtypeOf_propose_s ?_, hfwd⟩
                rw [hty, ← hprop, hqe]; rfl
              · iapply sendFacts_of γ.toAntNames (AntSim.nodeId j) I.ms[i].st q habs hns
                  (netFacts_of_pend habs hmq hpq hprop Hsent hnums hterm hs hfw hcc)
                iframe Hrr Htq
                iapply sentW_of_lb γ.toAntNames net₃ q (Hn3.2.1 q List.mem_cons_self)
                iexact Hlb3
            ihave HpC := frozenMsg_ptsC _ _ $$ Hfq
            try wp_auto
            wp_apply wp_sendMsg c γ n j I.ms[i].loc false I.ms[i].st qp false (emitStep false ff2).2.2
              $$ [$Hpkg $Hc $Hn $Hk $Hadd $Htt $HpC $Hsf] as ⟨Hk, Hadd, Htt, -⟩
            · ipureintro; exact ⟨hss, Hres⟩
            isplitr
            · ipureintro; left; rfl
            iframe Hs
            ihave Hco := causeOwn_told (GF := GF) γ.toAntNames j (sendView { vv with told := b } rest) Hb.1
            iunfold sendLoopB2
            iexists false, (emitStep false ff2).2.2, null, sendView { vv with told := b } rest, net₃, xnet₃,
              I.ms[i].loc
            iframe Hnp Hbp Hrdp Hep Hk Hcl Hvf Hm Hfz Hl Hadd Htt
            isplitl [Hco]
            · iapply (parCauseB2_alive γ j _ null net₃ xnet₃).2
              iframe Hco Hlb3 Hxlb3
            ipureintro
            refine ⟨hn.trans (Hb.2.2.1.trans Hn3.1), hx'.trans (Hb.2.2.2.trans Hn3.2.2.1),
              fun h0 => ⟨rfl, (hfz h0).2⟩, rest, X, b, none, true, ?_,
              fun _ => ⟨hrest, hPi.2.trans (filterMap_drop_none (f := fun m => xmsgOf m.st) hi hxn)⟩⟩
            rw [hvv]
        · -- `emit`'s fuse kills
          have hrec2' : (emitStep false ff2).1 = false := by simpa using hrec2
          ihave Hpre2 : (if (emitStep false ff2).1 then reports γ.strm
              [atNode (AntSim.nameOf (AntSim.nodeId j)) (sendEvM I.v.byE I.ms[i].st)] (emp : IProp GF)
              else emp) $$ []
          · iapply ite_false_intro hrec2'
            iempintro
          wp_apply +noauto wp_emit c γ n j p (sendEvM I.v.byE I.ms[i].st) emp false ff2
            $$ [$Hpkg $Hc $Hn $Hk $Hev $Hpre2] as %b' ⟨Hk, -, -⟩
          rw [emitStep_kill hrec2']
          have hnz : γ.mode.Restarts' = false → False := fun h0 => by
            have hz : uint.Z ff = 0 := by rw [(hrs h0).2]; rfl
            rw [← hff2, causeStep_zero o ff hz] at hrec2'
            rw [emitStep_zero ff hz] at hrec2'; cases hrec2'
          generalize (emitStep false ff2).2.2 = ff3
          ihave Hsf : (⌜true = true⌝ ∨ sendFacts (GF := GF) γ.toAntNames I.ms[i].st) $$ []
          · ileft; ipureintro; rfl
          ihave HpC := frozenMsg_ptsC _ _ $$ Hfq
          try wp_auto
          wp_apply wp_sendMsg c γ n j I.ms[i].loc false I.ms[i].st qp true ff3
            $$ [$Hpkg $Hc $Hn $Hk $Hadd $Htt $HpC $Hsf] as ⟨Hk, Hadd, Htt, -⟩
          · ipureintro; exact ⟨hss, Hres⟩
          isplitr
          · ipureintro; left; rfl
          iframe Hs
          iunfold sendLoopB2
          iexists true, ff3, null, { vv with told := b }, net₂, xnet₂, I.ms[i].loc
          iframe Hnp Hbp Hrdp Hep Hk Hcl Hvf Hm Hfz Hl Hadd Htt
          isplitr
          · iapply (parCauseB2_dead_null (GF := GF) γ j { vv with told := b } net₂ xnet₂)
          ipureintro
          refine ⟨hn.trans Hb.2.2.1, hx'.trans Hb.2.2.2, fun h0 => (hnz h0).elim, P, X, b, U, M, ?_,
            fun h => by cases h⟩
          rw [hvv]
      · -- the cause's report kills
        icases causeOwn_pendingB2 γ.toAntNames j vv cc $$ Hco with ⟨%o, Hpco, %Ho⟩
        have hcs := causeStep_isSome o _ Ho false ff
        have hc1 : (causeStep o false ff).1 = false := by rw [hcs]; simpa using hrec
        have hc2 : (causeStep o false ff).2.1 = true := by
          rw [hcs]
          cases hb : decide (vv.byE = go!"recv" ∧ vv.told = false) <;> simp [hb] at hrec ⊢
          exact emitStep_kill hrec
        ihave Hpre : (if (causeStep o false ff).1 then reports γ.strm
            (o.toList.map (atNode (AntSim.nameOf (AntSim.nodeId j)))) (emp : IProp GF)
            else emp) $$ []
        · iapply ite_false_intro hc1
          iempintro
        wp_apply +noauto wp_reportCause c γ n j cc o emp false ff
          $$ [$Hpkg $Hc $Hn $Hk $Hcl $Hpco $Hpre] as ⟨Hk, Hcl, -⟩
        rw [hc2]
        have hnz : γ.mode.Restarts' = false → False := fun h0 => by
          have hz : uint.Z ff = 0 := by rw [(hrs h0).2]; rfl
          rw [causeStep_zero o ff hz] at hc1; cases hc1
        generalize (causeStep o false ff).2.2 = ff2
        wp_auto
        ihave HpC := frozenMsg_ptsC _ _ $$ Hfq
        wp_apply +noauto wp_sendEv c γ n j I.v.byE I.ms[i].loc DFrac.discard DFrac.discard false
          I.ms[i].st hnsT hnorm' $$ [$Hpkg $Hc $Hn $HpC] as %p ⟨-, Hev, -⟩
        ihave Hpre2 : (if (emitStep true ff2).1 then reports γ.strm
            [atNode (AntSim.nameOf (AntSim.nodeId j)) (sendEvM I.v.byE I.ms[i].st)] (emp : IProp GF)
            else emp) $$ []
        · iapply ite_false_intro (emitStep_dead1 ff2)
          iempintro
        wp_auto
        wp_apply +noauto wp_emit c γ n j p (sendEvM I.v.byE I.ms[i].st) emp true ff2
          $$ [$Hpkg $Hc $Hn $Hk $Hev $Hpre2] as %b' ⟨Hk, -, -⟩
        try rw [emitStep_dead2, emitStep_dead3]
        ihave Hsf : (⌜true = true⌝ ∨ sendFacts (GF := GF) γ.toAntNames I.ms[i].st) $$ []
        · ileft; ipureintro; rfl
        ihave HpC := frozenMsg_ptsC _ _ $$ Hfq
        try wp_auto
        wp_apply wp_sendMsg c γ n j I.ms[i].loc false I.ms[i].st qp true ff2
          $$ [$Hpkg $Hc $Hn $Hk $Hadd $Htt $HpC $Hsf] as ⟨Hk, Hadd, Htt, -⟩
        · ipureintro; exact ⟨hss, Hres⟩
        isplitr
        · ipureintro; left; rfl
        iframe Hs
        iunfold sendLoopB2
        iexists true, ff2, null, vv, net, xnet, I.ms[i].loc
        iframe Hnp Hbp Hrdp Hep Hk Hcl Hvf Hm Hfz Hl Hadd Htt
        isplitr
        · iapply (parCauseB2_dead_null (GF := GF) γ j vv net xnet)
        ipureintro
        exact ⟨hn, hx', fun h0 => (hnz h0).elim, P, X, T, U, M, hvv, fun h => by cases h⟩
    · -- dead
      icases parCauseB2_dead γ j vv cc net xnet $$ Hpc with ⟨%o, Hpco⟩
      ihave Hpre := causeDead_pre (GF := GF) γ.strm o ff (atNode (AntSim.nameOf (AntSim.nodeId j)))
      wp_apply +noauto wp_reportCause c γ n j cc o emp true ff
        $$ [$Hpkg $Hc $Hn $Hk $Hcl $Hpco $Hpre] as ⟨Hk, Hcl, -⟩
      rw [causeStep_dead2, causeStep_dead3]
      wp_auto
      ihave HpC := frozenMsg_ptsC _ _ $$ Hfq
      wp_apply +noauto wp_sendEv c γ n j I.v.byE I.ms[i].loc DFrac.discard DFrac.discard false
        I.ms[i].st hnsT hnorm' $$ [$Hpkg $Hc $Hn $HpC] as %p ⟨-, Hev, -⟩
      ihave Hpre2 : (if (emitStep true ff).1 then reports γ.strm
          [atNode (AntSim.nameOf (AntSim.nodeId j)) (sendEvM I.v.byE I.ms[i].st)] (emp : IProp GF)
          else emp) $$ []
      · iapply ite_false_intro (emitStep_dead1 ff)
        iempintro
      wp_auto
      wp_apply +noauto wp_emit c γ n j p (sendEvM I.v.byE I.ms[i].st) emp true ff
        $$ [$Hpkg $Hc $Hn $Hk $Hev $Hpre2] as %b' ⟨Hk, -, -⟩
      try rw [emitStep_dead2, emitStep_dead3]
      ihave Hsf : (⌜true = true⌝ ∨ sendFacts (GF := GF) γ.toAntNames I.ms[i].st) $$ []
      · ileft; ipureintro; rfl
      ihave HpC := frozenMsg_ptsC _ _ $$ Hfq
      try wp_auto
      wp_apply wp_sendMsg c γ n j I.ms[i].loc false I.ms[i].st qp true ff
        $$ [$Hpkg $Hc $Hn $Hk $Hadd $Htt $HpC $Hsf] as ⟨Hk, Hadd, Htt, -⟩
      · ipureintro; exact ⟨hss, Hres⟩
      isplitr
      · ipureintro; left; rfl
      iframe Hs
      iunfold sendLoopB2
      iexists true, ff, null, vv, net, xnet, I.ms[i].loc
      iframe Hnp Hbp Hrdp Hep Hk Hcl Hvf Hm Hfz Hl Hadd Htt
      isplitr
      · iapply (parCauseB2_dead_null (GF := GF) γ j vv net xnet)
      ipureintro
      exact ⟨hn, hx', hrs, P, X, T, U, M, hvv, fun h => by cases h⟩
  iintro HP Hs
  iunfold sendLoopB2 at HP
  icases HP with ⟨%dd, %ff, %cc, %vv, %net, %xnet, %x0, Hnp, Hbp, Hrdp, Hep, Hk, Hcl, Hvf, Hpc, %Hinv,
    Hm, Hfz, Hl, Hadd, Htt⟩
  obtain ⟨hn, hx, hrs, P, X, T, U, M, hvv, hPX⟩ := Hinv
  rw [List.length_map] at hPX
  subst hvv
  have hnsnap : ∀ m ∈ I.ms, m.st.msg.Type' ≠ MsgSnap := by
    intro m hm
    rcases hax m hm with h | h
    · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h
      by_cases he : (!(early && isRequestTy m.st.msg.Type')) = true
      · have hq1 : q ∈ v₁.pend := by
          rw [hp1]; exact List.mem_filterMap.2 ⟨m, List.mem_filter.2 ⟨hm, he⟩, hq⟩
        exact (absMsgOf_st hq (pend_ne_snap (hpk q hq1).1 hs)).1
      · have hr : isRequestTy m.st.msg.Type' = true := by
          revert he; cases early <;> cases isRequestTy m.st.msg.Type' <;> decide
        exact isRequestTy_ne_snap hr
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
      exact xmsgOf_ne_snap hx
  wp_auto
  ihave Hsent : drainSentB1 (GF := GF) I $$ [Hs Hfz]
  · iunfold drainSentB1
    iframe Hs
    isplitl
    · iapply bigSepL_sentFormB2_ptsC; iexact Hfz
    ipureintro; exact hnsnap
  iapply HΦ
  iframe Hnp Hbp Hrdp Hep Hsent Htt
  isplitl [Hl Hadd]
  · iunfold nodeExitB2; iframe Hl Hadd
  cases dd
  · ileft
    obtain ⟨hP, hX⟩ := hPX rfl
    have hP0 : P = [] := by rw [hP]; simp [sendPend]
    have hX0 : X = [] := by rw [hX]; simp
    icases (parCauseB2_alive γ j _ cc net xnet).1 $$ Hpc with ⟨Hco, #Hlb2, #Hxlb2⟩
    icases Hclose with ⟨Hclose, -⟩
    ihave Hmid := Hclose $$ %P %X %T %U %M %net %xnet %ff %cc [] Hk Hcl Hco Hvf Hlb2 Hxlb2
    · ipureintro; exact fun h => (hrs h).2
    iframe Hmid
    ipureintro; exact ⟨hP0, hX0⟩
  · iright
    icases parCauseB2_dead γ j _ cc net xnet $$ Hpc with ⟨%o, Hpco⟩
    icases Hclose with ⟨-, Hclose⟩
    iapply Hclose $$ %P %X %T %U %M %ff %cc %o [] Hk Hcl Hpco Hvf
    ipureintro
    cases h : γ.mode.Restarts'
    · exact absurd (hrs h).1 (by decide)
    · rfl

end send

end AntHarness
end EtcdGrove
end Perennial
