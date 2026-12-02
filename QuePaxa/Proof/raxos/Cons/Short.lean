/-
**The sizes the consensus ghost state bounds** (`notes/quepaxa-plain-plan.md` §8, "the size argument",
F4-F6): the main tree's gRPC specs need every `Consensus` message's encoding below `grpcMsgMax`, and
these laws give the bounds of their variable parts:

* F4, a value's ids: every `init` event's ids fit (`idsFit`: at most 50, the proxy's batch size, and
  one only or each at most 32 bytes; `consInv`'s `init` clause, which `cons_init` checks) and registered; a decided value's (`decided_short`), a sent
  value's (`sent_short`) and a recorder's state's values (`record_short`) are an `init`'s, or `⊥`'s
  (no ids).
* F6, decided slots: a proxy holds one receipt `respTok` per proposal it made (`cons_init`'s), at most
  one per slot (`respTok_excl`), and every slot is at most the number of tickets: so a list of
  receipts has at most `tickets.length` entries (`respToks_len`), which bounds the proxy's
  `lastDecided*` (stated over `tickets.length`, not the fixed deployment's 600, for step 6).
-/
module

public import QuePaxa.Proof.raxos.Cons.Laws
public import QuePaxa.Proof.raxos.MsgSize

@[expose] public section

variable [Perennial.raxos.QpCfg]

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.raxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open Perennial.raxos.pure

section short
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF] [π : NetProtoGS]

attribute [local instance] GooseGlobalGS.gooseInvGS
open consLemmas

/-! ## F6: the receipts -/

instance respTok_timeless (γ : QNames) (me i : Int) : Timeless (respTok (GF := GF) γ me i) := by
  unfold respTok; infer_instance

/-- At most one receipt per proposal. -/
theorem respTok_excl (γ : QNames) (me i : Int) :
    respTok (GF := GF) γ me i ∗ respTok γ me i ⊢ False := by
  unfold respTok
  iintro ⟨⟨H1, Hq, -⟩, ⟨H2, -, -⟩⟩
  ihave Hf := (ghostMapElem_halves γ.inits (me, i) ()).2 $$ [H1 H2]
  · iframe
  ihave %Hne := ghostMapElem_ne γ.inits (me, i) (me, i) _ () () $$ Hf Hq
  exact absurd rfl Hne

/-- A list of receipts: distinct slots, each at most the number of tickets. -/
theorem respToks_nodup (γ : QNames) (me : Int) :
    ∀ rs : List Int, ([∗list] i ∈ rs, respTok (GF := GF) γ me i) ⊢
      ⌜rs.Nodup ∧ ∀ i ∈ rs, 1 ≤ i ∧ i ≤ tickets.length⌝
  | [] => by iintro -; ipureintro; simp
  | a :: rs => by
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Ha, Hrs⟩
    by_cases ha : a ∈ rs
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 ha
      icases (BigSepL.bigSepL_lookup_acc hk).1 $$ Hrs with ⟨Ha', -⟩
      iexfalso
      iapply respTok_excl γ me a
      iframe
    · ihave %h := respToks_nodup γ me rs $$ Hrs
      iunfold respTok at Ha
      icases Ha with ⟨-, -, %hr⟩
      ipureintro
      refine ⟨List.nodup_cons.2 ⟨ha, h.1⟩, ?_⟩
      intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · exact hr
      · exact h.2 i hi

/-- Distinct slots in `[1, m]` are at most `m`. -/
theorem slots_len {rs : List Int} {m : Nat} (h : rs.Nodup ∧ ∀ i ∈ rs, 1 ≤ i ∧ i ≤ m) :
    rs.length ≤ m := by
  have hsub : ∀ i ∈ rs, i ∈ (List.range m).map (fun n : Nat => (n : Int) + 1) := by
    intro i hi
    obtain ⟨h1, h2⟩ := h.2 i hi
    simp only [List.mem_map, List.mem_range]
    exact ⟨(i - 1).toNat, by omega, by omega⟩
  have := (List.subperm_of_subset h.1 hsub).length_le
  simpa using this

/-- **A list of receipts has at most as many entries as there are tickets.** -/
theorem respToks_len (γ : QNames) (me : Int) (rs : List Int) :
    ([∗list] i ∈ rs, respTok (GF := GF) γ me i) ⊢ ⌜rs.length ≤ tickets.length⌝ := by
  iintro H
  ihave %h := respToks_nodup γ me rs $$ H
  ipureintro; exact slots_len h

/-- `respToks_len`, keeping the receipts. -/
theorem respToks_len_keep (γ : QNames) (me : Int) (rs : List Int) :
    ([∗list] i ∈ rs, respTok (GF := GF) γ me i) ⊢
      ([∗list] i ∈ rs, respTok (GF := GF) γ me i) ∗ ⌜rs.length ≤ tickets.length⌝ :=
  (BI.and_intro .rfl (respToks_len γ me rs)).trans BI.persistent_and_sep_mp

/-! ## F4: the values' ids -/

/-- The ids of an `init` event: at most 50, each registered. -/
theorem init_short (γ : QNames) (E : CoPset) (hE : ↑consN ⊆ E) (i me : Int) (ids : List GoString)
    (lead : Bool) :
    ⊢@{IProp GF} inv consN (consInv γ) -∗ evIn γ (.init i me ids lead) ={E}=∗
      ⌜idsFit ids⌝ ∗ [∗list] x ∈ ids, ∃ b, batchReg γ x b := by
  iintro #Hinv Ha
  unfold consInv
  iinv Hinv with ⟨%W, %R, %Fr, %T, %Tix, %Cr, %Rd, %S, >Hhist, >Hh, >HR, >HRs, >%HRW, >HFr, >HFrs,
    >HT, >HTix, >HTixs, >HCr, >HCrs, >HRd, >HRds, >HS, >%Hpure, >HW⟩ Hclose
  ihave %hma := evIn_mem γ 1 W _ $$ Hhist Ha
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hma
  icases (BigSepL.bigSepL_lookup_acc hk).1 $$ HW with ⟨Hel, HWc⟩
  ieval (dsimp only) at Hel
  icases Hel with ⟨Htok, %hlen, #Hreg⟩
  ihave HW := HWc $$ %(Ev.init i me ids lead) [Htok]
  · ieval (dsimp only); iframe; isplitr
    · ipureintro; exact hlen
    iexact Hreg
  rw [list_set_self hk]
  imod Hclose $$ [-] with -
  · inext
    iexists W, R, Fr, T, Tix, Cr, Rd, S
    iframe
    ipureintro; exact ⟨HRW, Hpure⟩
  imodintro
  iframe Hreg
  ipureintro; exact hlen

/-- The history at an event: a reachable one's invariant, and its lower bound. -/
theorem evIn_inv (γ : QNames) (E : CoPset) (hE : ↑consN ⊆ E) (e : Ev) :
    ⊢@{IProp GF} inv consN (consInv γ) -∗ evIn γ e ={E}=∗
      ∃ (W : World) (n ep : Int), monoListLbOwn γ.hist W ∗ ⌜e ∈ W ∧ 1 ≤ n ∧ pure.AgreeInv.Inv n ep W⌝ := by
  iintro #Hinv Ha
  unfold consInv
  iinv Hinv with ⟨%W, %R, %Fr, %T, %Tix, %Cr, %Rd, %S, >Hhist, >Hh, >HR, >HRs, >%HRW, >HFr, >HFrs,
    >HT, >HTix, >HTixs, >HCr, >HCrs, >HRd, >HRds, >HS, >%Hpure, HW⟩ Hclose
  ihave %hma := evIn_mem γ 1 W _ $$ Hhist Ha
  ihave ⟨%c, #Hc, %hc⟩ := hist_reach_mem γ W _ hma $$ Hh
  ihave #Hlb := monoListLbOwn_get γ.hist 1 W $$ Hhist
  imod Hclose $$ [-] with -
  · inext
    iexists W, R, Fr, T, Tix, Cr, Rd, S
    iframe
    ipureintro; exact ⟨HRW, Hpure⟩
  imodintro
  iexists W, (c.n : Int), (c.ep : Int)
  iframe Hlb
  ipureintro
  exact ⟨hma, conf_n_pos hc.1, AgreeInv.inv_of_reach (conf_n_pos hc.1) hc.2⟩

/-- The ids of a value that is `⊥` or real at some slot. -/
theorem real_short (γ : QNames) (E : CoPset) (hE : ↑consN ⊆ E) (W : World) (i : Int) (v : pure.Val)
    (hv : v = pure.Val.bot ∨ AgreeInv.Real W i v) :
    ⊢@{IProp GF} inv consN (consInv γ) -∗ monoListLbOwn γ.hist W ={E}=∗
      ⌜idsFit v.ids⌝ ∗ [∗list] x ∈ v.ids, ∃ b, batchReg γ x b := by
  iintro #Hinv #Hlb
  rcases hv with rfl | ⟨-, -, l, hl⟩
  · imodintro; isplitr
    · ipureintro; simp [pure.Val.bot, idsFit]
    simp only [pure.Val.bot]; iapply BigSepL.bigSepL_nil.2; iempintro
  · iapply init_short γ E hE i v.pid v.ids l $$ Hinv
    unfold evIn
    iexists W
    iframe Hlb
    ipureintro; exact hl

/-- **A decided value's ids** (F4). -/
theorem decided_short (γ : QNames) (E : CoPset) (hE : ↑consN ⊆ E) (i : Int) (a : List GoString) :
    ⊢@{IProp GF} inv consN (consInv γ) -∗ decided γ i a ={E}=∗
      ⌜idsFit a⌝ ∗ [∗list] x ∈ a, ∃ b, batchReg γ x b := by
  iintro #Hinv Ha
  unfold decided
  imod evIn_inv γ E hE _ $$ Hinv Ha with ⟨%W, %n, %ep, #Hlb, %hW⟩
  obtain ⟨hma, hn, I⟩ := hW
  obtain ⟨me, l, hl⟩ := I.decide_init hn hma
  iapply init_short γ E hE i me a l $$ Hinv
  unfold evIn
  iexists W
  iframe Hlb
  ipureintro; exact hl

/-- **A sent value's ids** (F4). -/
theorem sent_short (γ : QNames) (E : CoPset) (hE : ↑consN ⊆ E) (i me s : Int) (v : pure.Val) :
    ⊢@{IProp GF} inv consN (consInv γ) -∗ evIn γ (.send i me s v) ={E}=∗
      ⌜idsFit v.ids⌝ ∗ [∗list] x ∈ v.ids, ∃ b, batchReg γ x b := by
  iintro #Hinv Ha
  imod evIn_inv γ E hE _ $$ Hinv Ha with ⟨%W, %n, %ep, #Hlb, %hW⟩
  obtain ⟨hma, -, I⟩ := hW
  iapply real_short γ E hE W i v (.inr (I.sent_real ⟨me, hma⟩)) $$ Hinv Hlb

/-- **A recorder's state's values' ids** (F4/F5): its `F` and `M` are sent values or `⊥`. -/
theorem record_short (γ : QNames) (E : CoPset) (hE : ↑consN ⊆ E) (r i s : Int) (v : pure.Val)
    (st : RecSt) :
    ⊢@{IProp GF} inv consN (consInv γ) -∗ evIn γ (.record r i s v st) ={E}=∗
      ⌜idsFit st.F.ids ∧ idsFit st.M.ids⌝ ∗
      ([∗list] x ∈ st.F.ids, ∃ b, batchReg γ x b) ∗ [∗list] x ∈ st.M.ids, ∃ b, batchReg γ x b := by
  iintro #Hinv Ha
  imod evIn_inv γ E hE _ $$ Hinv Ha with ⟨%W, %n, %ep, #Hlb, %hW⟩
  obtain ⟨hma, -, I⟩ := hW
  have hF : st.F = pure.Val.bot ∨ AgreeInv.Real W i st.F := by
    rcases (I.recs _ _ _ _ _ hma).2.1 with h | ⟨_, h2, _, _⟩
    · left; rw [h]; rfl
    · exact .inr (I.sent_real h2)
  have hM : st.M = pure.Val.bot ∨ AgreeInv.Real W i st.M := by
    rcases (I.recs _ _ _ _ _ hma).2.1 with h | ⟨_, _, _, h4⟩
    · left; rw [h]; rfl
    · exact h4.imp id (fun h => I.sent_real h)
  imod real_short γ E hE W i st.F hF $$ Hinv Hlb with ⟨%h1, #H1⟩
  imod real_short γ E hE W i st.M hM $$ Hinv Hlb with ⟨%h2, #H2⟩
  imodintro
  iframe H1 H2
  ipureintro; exact ⟨h1, h2⟩

/-- **A decided value's ids are short** (F4, F2: `idsFit`, each registered, so at most 1025 bytes). -/
theorem decided_idsShort (γ : QNames) (E : CoPset) (hE : ↑consN ⊆ E) (i : Int) (a : List GoString) :
    ⊢@{IProp GF} inv consN (consInv γ) -∗ decided γ i a ={E}=∗ ⌜msg.idsShort a⌝ := by
  iintro #Hinv Ha
  imod decided_short γ E hE i a $$ Hinv Ha with ⟨%h, #Hr⟩
  ihave %h2 := regs_short γ a $$ Hr
  imodintro; ipureintro; exact ⟨h, h2⟩

/-- **Decided slots' values are short** (F7 of an `InformDecision` request). -/
theorem decideds_idsShort (γ : QNames) (E : CoPset) (hE : ↑consN ⊆ E) :
    ∀ ds : List msg.DSlot, ⊢@{IProp GF} inv consN (consInv γ) -∗
      ([∗list] d ∈ ds, decided γ d.index d.ids) ={E}=∗ ⌜∀ d ∈ ds, msg.idsShort d.ids⌝
  | [] => by iintro #Hinv -; imodintro; ipureintro; simp
  | d :: l => by
    iintro #Hinv H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hd, Hl⟩
    imod decided_idsShort γ E hE _ _ $$ Hinv Hd with %h1
    imod decideds_idsShort γ E hE l $$ Hinv Hl with %h2
    imodintro; ipureintro
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact h2 x hx

/-- A decided slot's ids, as the proxy's log holds them (slot 0's are `"nil"`'s) (F4, F2). -/
theorem slotDec_short (γ : QNames) (E : CoPset) (hE : ↑consN ⊆ E) (i : Nat) (ids : List GoString) :
    ⊢@{IProp GF} inv consN (consInv γ) -∗
      (if i = 0 then iprop(⌜ids = [go!"nil"]⌝) else decided γ i ids) ={E}=∗ ⌜msg.idsShort ids⌝ := by
  by_cases hi : i = 0
  · rw [if_pos hi]
    iintro #Hinv %H
    subst H
    imodintro; ipureintro
    refine ⟨⟨by simp, Or.inl (by simp)⟩, fun x hx => ?_⟩
    simp only [List.mem_singleton] at hx; subst hx; decide
  · rw [if_neg hi]
    iintro #Hinv H
    iapply decided_idsShort γ E hE _ _ $$ Hinv H

end short

end Perennial.raxos
