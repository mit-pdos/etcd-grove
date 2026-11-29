/-
Lean-first (no Rocq counterpart). #33 parity B1, driver group E: **the drain's `Ready` read at the
loop head** (node.drain's report `if`): `drain_peekRecsB1` (the run's invariant at the node's view:
its relation's facts at sent lists past the caller's lower bounds, the view's full log certified),
`readyOutP_b1` (raft's `Ready` post is the Sim's `ReadyOutP` there, `readyOutP_of` with the facts the
invariant gives).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB1Phases
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB1Ext
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.MsgShape
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.AckedTerm

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- The Sim's role string of a `Ready`'s view is Go's role string of the role after it. -/
theorem roleS_drainOf {v : AntSim.NodeView} {rs : RNState} {r : RState} {h : HardStateM}
    {es ce : List EntryM} {ms : List QMsg} {ss : Option (w64 × StateType)} {qs : List Msg}
    {sts : List ReadStateM} {id : w64} (hout : ReadyOut id rs r.p h es ce ms ss none) :
    AntSim.roleS (v.drainOf r (readyDOf r (roleAfter rs.role ss) es ce ms qs sts)) =
      roleStr (roleAfter rs.role ss) := by
  rw [← readyDOf_roleStr (es := es) (ce := ce) (ms := ms) (qs := qs) (sts := sts) hout.1.1]
  rfl

/-- **The view after a reported `Ready`** (`afterReady`) against the record after it and the
write's handshake (`rs₂`, its steps for `Advance`), its entries normal. -/
theorem drainView_rep {I : DrainIterB1} {id : w64} (b : Bool)
    (hrv : RsView I.rs I.v) (hce : I.v.ce = [])
    (hout : ReadyOut id I.rs I.r.p I.h I.es I.ce I.ms I.ss none) (hfull : I.r.full = I.r.p.log)
    (hN : ViewNormal I.v) (hnorm : AllNormal I.r.full) :
    RsView { I.rs₂ with steps := [] } ({ I.v with told := b }.afterReady I.r
        (readyDOf I.r (roleAfter I.rs.role I.ss) I.es I.ce I.ms I.qs I.sts)) ∧
      ViewNormal ({ I.v with told := b }.afterReady I.r
        (readyDOf I.r (roleAfter I.rs.role I.ss) I.es I.ce I.ms I.qs I.sts)) := by
  obtain ⟨-, -, hdel, -, -, hflw, -, -⟩ := hrv
  have hph := hout.2.1
  have hents := hout.2.2.1
  have hrole := roleS_drainOf (v := { I.v with told := b }) (qs := I.qs) (sts := I.sts) hout
  refine ⟨⟨?_, ?_, ?_, rfl, rfl, hflw, ?_, ?_⟩, ?_, hN.2⟩
  · simp only [DrainIterB1.rs₂, AntSim.NodeView.afterReady, AntSim.durOf, AntSim.accepted]; exact hph
  · show (readyDurable I.rs.dur (phsNext I.rs.phs I.h) none I.es).ents = (AntSim.accepted I.r).full
    rw [hents]; exact hfull.symm
  · simp only [DrainIterB1.rs₂, AntSim.NodeView.afterReady, AntSim.NodeView.drainOf, readyDOf]
    rw [hdel, hce]; simp
  · exact hrole.symm
  · simp only [DrainIterB1.rs₂, AntSim.NodeView.afterReady, AntSim.durOf, AntSim.accepted,
      readyDurable, RaftState.next]
    have := congrArg HardStateM.Term' hph
    simpa using this
  · simpa [AntSim.NodeView.afterReady, AntSim.NodeView.drainOf, AntSim.accepted, RState.full] using hnorm

/-- **The view after a silent `Ready`** (`drainOf`: no hard state, no entries) against the record
after it (`rs₂`, its steps for `Advance`), its entries normal. -/
theorem drainView_silent {I : DrainIterB1} {id : w64}
    (hrv : RsView I.rs I.v) (hce : I.v.ce = [])
    (hout : ReadyOut id I.rs I.r.p I.h I.es I.ce I.ms I.ss none) (hfv : I.r.full = I.v.r.full)
    (hN : ViewNormal I.v) (hn : ¬ HsNew I.h) (hes : I.es = []) :
    RsView { I.rs₂ with steps := [] } (I.v.drainOf I.r
        (readyDOf I.r (roleAfter I.rs.role I.ss) I.es I.ce I.ms I.qs I.sts)) ∧
      ViewNormal (I.v.drainOf I.r
        (readyDOf I.r (roleAfter I.rs.role I.ss) I.es I.ce I.ms I.qs I.sts)) := by
  obtain ⟨hphs, hdents, hdel, -, -, hflw, -, hdt⟩ := hrv
  have hpn : phsNext I.rs.phs I.h = I.rs.phs := phsNext_empty _ _ (Classical.not_not.mp hn)
  have hrole := roleS_drainOf (v := I.v) (qs := I.qs) (sts := I.sts) hout
  refine ⟨⟨?_, ?_, ?_, rfl, rfl, hflw, ?_, ?_⟩, ?_, hN.2⟩
  · simp only [DrainIterB1.rs₂, AntSim.NodeView.drainOf]; rw [hpn]; exact hphs
  · simp only [DrainIterB1.rs₂, AntSim.NodeView.drainOf]
    rw [hes, readyDurable_nil]; exact hdents
  · simp only [DrainIterB1.rs₂, AntSim.NodeView.drainOf, readyDOf]
    rw [hdel, hce]; simp
  · exact hrole.symm
  · simp only [DrainIterB1.rs₂, AntSim.NodeView.drainOf, readyDurable, RaftState.next, hpn]
    rw [hphs]
  · have : (AntSim.accepted I.r).full = I.v.r.full := by
      simpa [AntSim.accepted, RState.full] using hfv
    simp only [AntSim.NodeView.drainOf]; rw [this]; exact hN.1

/-- The `ready` report's numbers: the state's within `2 ^ 61`, the entries the log's. -/
theorem evReady_numsOk_b1 {id : w64} {b r : AntCheck.Str} {ps : PState} {vo : w64}
    {es : List EntryM} (hsn : AntSim.StateNums (2 ^ 61) ps) (ht : uint.Z ps.term < 2 ^ 61)
    (hes : ∀ e ∈ es, e ∈ ps.log) :
    (AntSim.evReady id b r ps.term vo ps.commit es).NumsOk := by
  have hE : ∀ e ∈ es, uint.Z e.Term' < 2 ^ 61 ∧ uint.Z e.Index' < 2 ^ 61 :=
    fun e he => hsn.2.2.2.2 e (hes e he)
  have hc := hsn.2.2.2.1
  have hf : 0 ≤ AntSim.firstOf es ∧ AntSim.firstOf es < 2 ^ 61 := by
    cases es with
    | nil => simp only [AntSim.firstOf]; omega
    | cons e _ =>
      have := (hE e List.mem_cons_self).2
      simp only [AntSim.firstOf]; constructor <;> word
  simp only [AntSim.evReady, AntCheck.Event.NumsOk, AntCheck.optNumOk, AntCheck.numOk,
    AntCheck.numBound, AntCheck.entriesOk, AntSim.logOf, Option.map_none]
  and_intros
  all_goals try exact True.intro
  all_goals try (intro _ h; cases h; done)
  all_goals first
    | (intro es' hes'
       simp only [Option.some.injEq] at hes'
       subst hes'
       intro x hx
       obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
       have h0 := (hE e he).1
       have h1 : (AntSim.entOf e).term = uint.Z e.Term' := by
         unfold AntSim.entOf; split <;> (try split) <;> rfl
       rw [h1]
       have h2 := uint_Z_nonneg e.Term'
       omega)
    | omega
    | (clear hf hE hes hsn; word)

theorem evReady_weight_b1 (id : w64) (b r : AntCheck.Str) (t vo c : w64) (es : List EntryM) :
    (AntSim.evReady id b r t vo c es).weight = es.length + 2 := by
  simp [AntSim.evReady, AntCheck.Event.weight, AntCheck.Event.size, AntSim.logOf]

theorem evReady_chgOk_b1 (id : w64) (b r : AntCheck.Str) (t vo c : w64) (es : List EntryM) :
    (AntSim.evReady id b r t vo c es).ChgOk 0 := by
  intro l hl e he
  simp only [AntCheck.Event.entryLists, AntSim.evReady, AntSim.logOf, Option.getD_some,
    Option.getD_none, Option.map_none, List.nil_append, List.cons_append, List.mem_cons,
    List.not_mem_nil, or_false, List.flatMap_nil, List.append_nil] at hl
  subst hl
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
  exact Nat.le_of_eq (entOf_chgSize x)

/-- **Go's `ready` report** (`withByRole(stateEv("ready", hs, ents), by, role)`, recorded at the
node) is the Sim's `evReady` (numbers within `2 ^ 61`). -/
theorem stateEv_ready (id : w64) (b r : AntCheck.Str) (hs : HardStateM) (es : List EntryM)
    (ht : uint.Z hs.Term' < 2 ^ 61) (hc : uint.Z hs.Commit' < 2 ^ 61)
    (hE : ∀ e ∈ es, uint.Z e.Term' < 2 ^ 61 ∧ uint.Z e.Index' < 2 ^ 61) :
    atNode (AntSim.nameOf id) (withByRoleM (stateEvM go!"ready" hs es) b r) =
      AntSim.evReady id b r hs.Term' hs.Vote' hs.Commit' es := by
  have e1 : sint.Z hs.Term' = uint.Z hs.Term' := by word
  have e2 : sint.Z hs.Commit' = uint.Z hs.Commit' := by word
  have e3 : sint.Z (firstIdx es) = AntSim.firstOf es := by
    cases es with
    | nil => simp [firstIdx, AntSim.firstOf]
    | cons e t =>
      have := (hE e List.mem_cons_self).2
      simp only [firstIdx, List.head?_cons, Option.map_some, Option.getD_some, AntSim.firstOf]
      word
  have e4 : es.map entOfE = AntSim.logOf es := by
    unfold AntSim.logOf
    apply List.map_congr_left
    intro e he
    have := (hE e he).1
    have e6 : sint.Z e.Term' = uint.Z e.Term' := by word
    unfold entOfE AntSim.entOf
    rw [e6]
  simp only [atNode, withByRoleM, stateEvM, AntSim.evReady, e1, e2, e3, e4, Option.map_none]

end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]

/-- **The `Ready`'s transfer messages are `XPendOk`** (`readyOutP_b1`'s `hx`): each one's
`XReadyOk` (raft's `Ready` post) and its destination a server (`xdst_server`, over raft's
certificates and the cluster's names facts). -/
theorem xPend_of_msgs {R : AntSim.RunCfg} (γr : RaftNames) (md : RnMode) (id : w64) (p : PState)
    (ms : List QMsg)
    (hok : ∀ q ∈ ms, ∀ x, xmsgOf q.st = some x → XReadyOk γr md id p x)
    (hacks : ∀ a : w64, (γr.reAcks !! a).isSome → ∃ j : Fin R.N, a = AntSim.nodeId j)
    (hwins : ∀ a : w64, (γr.reWins !! a).isSome → ∃ j : Fin R.N, a = AntSim.nodeId j) :
    ([∗list] q ∈ ms, isRaftMsg (GF := GF) γr id q.st) ⊢
      ⌜∀ x ∈ ms.filterMap (fun q => xmsgOf q.st), AntSim.XPendOk R.N id p x⌝ := by
  induction ms with
  | nil => iintro -; ipureintro; intro x hx; simp at hx
  | cons q ms ih =>
    iintro ⟨#Hq, Hms⟩
    ihave %Hc := isRaftMsg_xdst γr id q.st $$ Hq
    ihave %Hr := ih (fun q' hq' => hok q' (List.mem_cons_of_mem _ hq')) $$ Hms
    ipureintro
    intro x hx
    rw [List.filterMap_cons] at hx
    cases hq : xmsgOf q.st with
    | none => rw [hq] at hx; exact Hr x hx
    | some y =>
      rw [hq] at hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · have hxo := hok q List.mem_cons_self x hq
        have hd := xdst_server (R := R) hq Hc hacks hwins hxo.2.2.1
        exact xPendOk_of hxo (fun _ => hd) (fun _ => hd)
      · exact Hr x hx'

/-- A sent message's witness and a lower bound of the sent list: a lower bound past both. -/
theorem sentLb_join (γ : AntNames) (net₀ : List Msg) (m : Msg) :
    sentW (GF := GF) γ m ∗ sentLb γ net₀ ⊢ ∃ net₁, sentLb γ net₁ ∗ ⌜net₀ <+: net₁ ∧ m ∈ net₁⌝ := by
  unfold sentW sentLb monoListIdxOwn
  iintro ⟨⟨%i, %l1, %Hl1, #H1⟩, #H0⟩
  icases mono_list_lb_valid γ.sent net₀ l1 $$ H0 H1 with %Hpre
  rcases Hpre with Hpre | Hpre
  · iexists l1; iframe H1; ipureintro; exact ⟨Hpre, List.mem_of_getElem? Hl1⟩
  · iexists net₀; iframe H0; ipureintro
    exact ⟨List.prefix_refl _, List.mem_of_getElem? (prefix_getElem? Hpre Hl1)⟩

/-- A sent transfer message's witness and a lower bound of the sent list: a lower bound past both. -/
theorem xsentLb_join (γ : AntNames) (xnet₀ : List XMsg) (x : XMsg) :
    xsentW (GF := GF) γ x ∗ xsentLb γ xnet₀ ⊢
      ∃ xnet₁, xsentLb γ xnet₁ ∗ ⌜xnet₀ <+: xnet₁ ∧ x ∈ xnet₁⌝ := by
  unfold xsentW xsentLb monoListIdxOwn
  iintro ⟨⟨%i, %l1, %Hl1, #H1⟩, #H0⟩
  icases mono_list_lb_valid γ.xsent xnet₀ l1 $$ H0 H1 with %Hpre
  rcases Hpre with Hpre | Hpre
  · iexists l1; iframe H1; ipureintro; exact ⟨Hpre, List.mem_of_getElem? Hl1⟩
  · iexists xnet₀; iframe H0; ipureintro
    exact ⟨List.prefix_refl _, List.mem_of_getElem? (prefix_getElem? Hpre Hl1)⟩

theorem evRecv_chgOk (id : w64) (m : Msg) : (AntSim.evRecv id m).ChgOk 0 := by
  intro l hl e he
  simp only [AntCheck.Event.entryLists, AntSim.evRecv, AntCheck.Msg.entryLists, AntSim.msgOf,
    Option.map_some, Option.getD_some, Option.getD_none, List.nil_append, List.cons_append,
    List.mem_cons, List.not_mem_nil, or_false, List.flatMap_nil, List.append_nil] at hl
  rcases hl with rfl | rfl
  · cases he
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
    exact Nat.le_of_eq (entOf_chgSize x)

theorem evRecvX_chgOk (id : w64) (x : XMsg) : (AntSim.evRecvX id x).ChgOk 0 := by
  intro l hl e he
  simp only [AntCheck.Event.entryLists, AntSim.evRecvX, AntCheck.Msg.entryLists, AntSim.xmsgOf,
    Option.map_some, Option.getD_some, Option.getD_none, List.nil_append, List.cons_append,
    List.mem_cons, List.not_mem_nil, or_false, List.flatMap_nil, List.append_nil] at hl
  rcases hl with rfl | rfl <;> cases he

end proof

end AntHarness
end EtcdGrove
end Perennial
