/-
Lean-first (no Rocq counterpart). #33 parity B1, driver group E: `DrainB1Phases.lean`'s
`drainAdvanceB1.stmt` proved (`drainAdvanceB1`; `node.drain.tailE`: `reads`, `applyCommitted`,
`Advance`, the `sent` loop), the loop head closed at the view after the reports (`nodeOwn_loop_close`:
`Reach.advance` from `Advance`'s `AdvanceEndR`/`AdvanceEndRNoSnap`, whose premise (the configuration kept,
`CfgKeep`) holds as the view's entries are normal; `n.applied` the delivered length as the log's indices
are its positions, `lastIdx_len`). The reports' pieces: The `read` reports (`readsAfter_intro`: per read state, `report_upd`
at `readHstep`, the read's index past every committed length its context was asked at from
`readsOwn` and raft's `readStateRaw`, `reads_fl`), the `apply` report's event (`applyEv_eq`,
`evApply_numsOk_b1`), the cause cell peeked when nothing is reported (`causeOwn_peek`), `Advance`
without a snapshot in the Sim's vocabulary (`advanceNoSnap_of`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB1SendWp
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB1ReadStates
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessRun
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__sent
public import Proof.ReceiptTactics

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- `reads`' report of a read state within `2 ^ 61` at node `id` is the Sim's `evRead`. -/
theorem readEv_eq (id : w64) (r : ReadStateM) (h : uint.Z r.Index' < 2 ^ 61) :
    atNode (AntSim.nameOf id) (readEvM r) = AntSim.evRead id r.RequestCtx' r.Index' := by
  have e : sint.Z r.Index' = uint.Z r.Index' := by word
  unfold atNode readEvM AntSim.evRead
  rw [e]

theorem evRead_numsOk (id : w64) (ctx : List w8) (i : w64) (h : uint.Z i < 2 ^ 61) :
    (AntSim.evRead id ctx i).NumsOk := by
  have h0 : 0 ≤ uint.Z i := by word
  simp only [AntSim.evRead, AntCheck.Event.NumsOk, AntCheck.optNumOk, AntCheck.numOk,
    AntCheck.numBound]
  and_intros
  all_goals try exact True.intro
  all_goals try (intro _ h; cases h; done)
  all_goals omega

theorem evRead_chgOk (id : w64) (ctx : List w8) (i : w64) : (AntSim.evRead id ctx i).ChgOk 0 := by
  simp [AntCheck.Event.ChgOk, AntCheck.Event.entryLists, AntSim.evRead]

theorem evRead_weight (id : w64) (ctx : List w8) (i : w64) : (AntSim.evRead id ctx i).weight = 2 := by
  simp [AntCheck.Event.weight, AntCheck.Event.size, AntSim.evRead]

/-- Entries with terms below `2 ^ 61` read by `entryOf` as the binding's (`sint` is `uint`). -/
theorem entOfE_logOf {es : List EntryM} (h : ∀ e ∈ es, uint.Z e.Term' < 2 ^ 61) :
    es.map entOfE = AntSim.logOf es := by
  unfold AntSim.logOf
  apply List.map_congr_left
  intro e he
  have := h e he
  have e6 : sint.Z e.Term' = uint.Z e.Term' := by word
  unfold entOfE AntSim.entOf
  rw [e6]

/-- `applyCommitted`'s report of entries within `2 ^ 61` at node `id` is the Sim's `evApply`. -/
theorem applyEv_eq (id : w64) (b : AntCheck.Str) {es : List EntryM}
    (h : ∀ e ∈ es, uint.Z e.Term' < 2 ^ 61 ∧ uint.Z e.Index' < 2 ^ 61) :
    atNode (AntSim.nameOf id) (applyEvM b es) = AntSim.evApply id b es := by
  have hf : sint.Z (firstIdx es) = AntSim.firstOf es := by
    cases es with
    | nil => simp only [firstIdx, AntSim.firstOf, List.head?_nil, Option.map_none, Option.getD_none]; rfl
    | cons e _ =>
      have := (h e List.mem_cons_self).2
      simp only [firstIdx, AntSim.firstOf, List.head?_cons, Option.map_some, Option.getD_some]
      word
  unfold atNode applyEvM AntSim.evApply
  rw [hf, entOfE_logOf (fun e he => (h e he).1)]

theorem evApply_numsOk_b1 {id : w64} {b : AntCheck.Str} {ce : List EntryM}
    (h : ∀ e ∈ ce, uint.Z e.Term' < 2 ^ 61 ∧ uint.Z e.Index' < 2 ^ 61) :
    (AntSim.evApply id b ce).NumsOk := by
  simp only [AntSim.evApply, AntCheck.Event.NumsOk, AntCheck.optNumOk, AntCheck.numOk,
    AntCheck.numBound, AntCheck.entriesOk, AntSim.logOf]
  and_intros
  all_goals try exact True.intro
  all_goals try (intro _ h; cases h; done)
  · cases ce with
    | nil => simp only [AntSim.firstOf]; omega
    | cons e _ =>
      have := (h e List.mem_cons_self).2
      simp only [AntSim.firstOf]; word
  · cases ce with
    | nil => simp only [AntSim.firstOf]; omega
    | cons e _ =>
      have := (h e List.mem_cons_self).2
      simp only [AntSim.firstOf]; word
  · intro es hes
    simp only [Option.some.injEq] at hes
    subst hes
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    have := (h e he).1
    unfold AntSim.entOf
    split
    · exact ⟨by word, by word⟩
    · split <;> exact ⟨by word, by word⟩

theorem evApply_weight_b1 (id : w64) (b : AntCheck.Str) (ce : List EntryM) :
    (AntSim.evApply id b ce).weight = ce.length + 2 := by
  simp [AntSim.evApply, AntCheck.Event.weight, AntCheck.Event.size, AntSim.logOf]

theorem evApply_chgOk (id : w64) (b : AntCheck.Str) (ce : List EntryM) :
    (AntSim.evApply id b ce).ChgOk 0 := by
  intro l hl e he
  simp only [AntCheck.Event.entryLists, AntSim.evApply, Option.getD_some, Option.map_none,
    Option.getD_none, List.nil_append, List.flatMap_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hl
  subst hl
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
  exact Nat.le_of_eq (entOf_chgSize x)

/-- (antithesis parity B1) `Advance` without a snapshot, from raft's vocabulary to the Sim's. -/
theorem advanceNoSnap_of {Adm : List EntryM → CCState → Prop} {dec : CCDec} {k : NodeK} {id : w64}
    {r r' : RState} {qs : List Msg} (h : AdvanceEndRNoSnap Adm dec k id r qs r') :
    AntSim.AdvanceNoSnap Adm dec k id r qs r' := by
  induction h with
  | nil r r' ha => exact .nil _ _ ha
  | cons r r1 r' q qs hr _ ih => exact .cons _ _ _ _ _ hr ih

/-- The last committed entry's index is the length of what is handed out through it (the log's
indices its positions). `applyCommitted`'s `n.applied` against the view. -/
theorem lastIdx_len {l D ce : List EntryM} (hl : AntSim.LogIdx l) (hp : D ++ ce <+: l)
    (hne : ce ≠ []) (a : w64) :
    uint.nat ((ce.getLast?.map (·.Index')).getD a) = (D ++ ce).length := by
  have hL := logIdx_prefix hl hp
  obtain ⟨x, hx⟩ : ∃ x, ce.getLast? = some x := by
    cases h : ce.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 h) hne
    | some x => exact ⟨x, rfl⟩
  have hpos : 0 < ce.length := by
    cases ce with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hget : (D ++ ce)[(D ++ ce).length - 1]? = some x := by
    rw [List.getLast?_eq_getElem?] at hx
    rw [List.getElem?_append_right (by simp only [List.length_append]; omega)]
    rw [← hx]; congr 1; simp only [List.length_append]; omega
  have h1 := hL _ _ hget
  rw [hx]
  simp only [Option.map_some, Option.getD_some]
  have h2 : uint.nat x.Index' = (uint.Z x.Index').toNat := rfl
  rw [h2, h1]
  simp only [List.length_append]
  omega

theorem noConf_of_normal {l : List EntryM} (h : AllNormal l) (lo hi : Nat) : NoConfIn l lo hi :=
  fun _ e _ _ hk hc => by
    have hn := h e (List.mem_of_getElem? hk)
    unfold IsConfEnt at hc
    rcases hc with hc | hc <;> rw [hn] at hc <;> simp at hc

end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]
variable [check_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.check.Assumptions]

/-- **The cause cell, when nothing is reported**: its pending report, given back unchanged. -/
theorem causeOwn_peek (γ : AntNames) (j : Fin γ.R.N) (v : AntSim.NodeView) (cl : Loc) :
    causeOwn (GF := GF) γ j v cl ⊢
      ∃ o, pendingCause cl o ∗ (pendingCause cl o -∗ causeOwn γ j v cl) := by
  unfold causeOwn
  split
  · iintro (⟨%m, %Hm, Hpc, #Hw, Hr⟩ | ⟨%x, %Hx, Hpc, #Hw, Hr⟩)
    · iexists _
      iframe Hpc
      iintro Hpc
      ileft
      iexists m
      iframe Hpc Hw Hr
      ipureintro; exact Hm
    · iexists _
      iframe Hpc
      iintro Hpc
      iright
      iexists x
      iframe Hpc Hw Hr
      ipureintro; exact Hx
  · iintro Hpc
    iexists none
    iframe Hpc
    iintro Hpc
    iexact Hpc

theorem bigSepL_filter_drop {A : Type} (Φ : A → IProp GF) (p : A → Bool) :
    ∀ l : List A, ([∗list] x ∈ l, Φ x) ⊢ [∗list] x ∈ l.filter p, Φ x
  | [] => by simp only [List.filter_nil]; exact .rfl
  | a :: l => by
    rw [List.filter_cons]
    split
    · iintro H
      icases (BigSepL.bigSepL_cons).1 $$ H with ⟨Ha, Hl⟩
      iapply (BigSepL.bigSepL_cons).2
      iframe Ha
      iapply bigSepL_filter_drop Φ p l
      iexact Hl
    · iintro H
      icases (BigSepL.bigSepL_cons).1 $$ H with ⟨-, Hl⟩
      iapply bigSepL_filter_drop Φ p l
      iexact Hl

/-- **A read state's index is past every committed length its context was asked at**: the view's
request (`readsOwn`) and raft's certificate (`readStateRaw`) name the same committed log
(`readReq_agree`). `readHstep`'s `hfl`. -/
theorem reads_fl (γ : AntNames) (v : AntSim.NodeView) (st : ReadStateM) :
    readsOwn (GF := GF) γ v ∗ readStateRaw γ.raft.raftNames st ⊢
      ⌜∀ f, (st.RequestCtx', f) ∈ v.reads → f ≤ uint.nat st.Index'⌝ := by
  refine (forall_intro fun f => ?_).trans pure_forall.2
  refine (forall_intro fun hf => ?_).trans pure_forall.2
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf
  iintro ⟨#Hro, #Hst⟩
  iunfold readsOwn at Hro
  ihave ⟨%Lc, #Hq, %Hle⟩ := BigSepL.bigSepL_lookup (Φ := fun _ (p : AntCheck.Str × Nat) =>
    iprop(∃ Lc : List EntryM, readReq γ.raft.raftNames p.1 Lc ∗ ⌜p.2 ≤ Lc.length⌝)) hi $$ Hro
  iunfold readStateRaw at Hst
  icases Hst with ⟨%c, %hc, Hok⟩
  iunfold EtcdGrove.readOk at Hok
  icases Hok with ⟨%Lc', #Hq', %Hle'⟩
  subst hc
  ihave %Heq := readReq_agree γ.raft.raftNames _ _ _ $$ Hq Hq'
  ipureintro
  subst Heq
  simp only at Hle
  have : (uint.nat st.Index' : Int) = uint.Z st.Index' := by word
  omega

end proof

/-! ## The iteration's end -/

attribute [-instance] pure_wp_slice_for_range

section tail
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]
variable [check_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.check.Assumptions]

theorem entsRO_open_a (s : GoSlice) (es : List EntryM) :
    entsRO (GF := GF) s es ⊢ ∃ ls : List Loc, s ↦*{DFrac.discard} ls ∗ [∗list] l;e ∈ ls;es, entRO l e := by
  unfold entsRO entsPts; exact .rfl

/-! ### `reads` -/

/-- The cause cell after `reads`: as it was (no read state) or `nil` (the cause reported). -/
theorem cause_afterReads (γ : AntNames) (j : Fin γ.R.N) (n cl : Loc) (o : Option AntCheck.Event)
    (L : List ReadStateM) (v : AntSim.NodeView) (htold : L ≠ [] → AntSim.Told v) :
    (if L = [] then iprop(n.[H.node, go!"cause"] ↦ cl ∗ pendingCause cl o)
      else iprop(n.[H.node, go!"cause"] ↦ null)) ∗
      (if L = [] then iprop(pendingCause cl o -∗ causeOwn (GF := GF) γ j v cl) else iprop(emp)) ⊢
    ∃ cl' : Loc, n.[H.node, go!"cause"] ↦ cl' ∗ causeOwn γ j v cl' := by
  by_cases hL : L = []
  · simp only [hL, ↓reduceIte]
    iintro ⟨⟨Hc, Hpc⟩, Hw⟩
    iexists cl
    iframe Hc
    iapply Hw; iexact Hpc
  · simp only [hL, ↓reduceIte]
    iintro ⟨Hc, -⟩
    iexists null
    iframe Hc
    iapply (causeOwn_told (GF := GF) γ j v (htold hL))

/-! ### `applyCommitted` -/

/-! ### The iteration's end -/

end tail

end AntHarness
end EtcdGrove
end Perennial
