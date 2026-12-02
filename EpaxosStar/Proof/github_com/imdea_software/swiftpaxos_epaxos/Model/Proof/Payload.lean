/-
**`keepsPayload`** (Inv. 6, notes/epaxos-optimized-quorum-plan.md §11.4, §11.5 item 4) and
**A-payload** (§11.2): every payload anywhere in the system is `x`'s owner's initial payload or a Nop
(`Pay S x c := c = noop ∨ ∃ s d, OwnInit S x c s d`), and a replica that pre-accepted or validated
`x` still holds a payload (its `initCmds` is never reset, and `initCmds ≠ none → cmds ≠ none`).

`PayInv`: per record (`YR`) and bookkeeping (`YL`) every `cmds`, every reply of `prepareReplies` at
status ≥ PREACCEPTED, and the non-`none`-ness the handlers' `getD []` reads rely on; every
Accept/Commit sent, every `accepted`/`committed` event and every RecoverOK at ≥ PREACCEPTED carries a
`Pay` payload; and every instance a replica pre-accepted or validated (`KOf`) is held with
`initCmds ≠ none` (`Hd`). Proved in the style of `Unique.lean`: per block `YB Q K` (a state predicate
`YSt Q K` and output facts `YO Q`, for a predicate `Q` set to the final system's `Pay`), and `YK Q K`
for the blocks that log a pre-accept or validation (their instances added to `K`).

`keepsPayload` then needs no state-at-the-time argument: a held `cmds = some c'` is `Pay`, an
`OwnInit` payload is unique (`preAcceptOnce` at the owner), and a Nop at PREACCEPTED(_EQ) is the
owner's initial payload (`InitInv`'s `IRec`), so equal to the event's.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Unique

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-- `c` is a payload `x` may carry: a Nop, or the owner's initial payload. -/
def Pay (S : Sys C) (x : InstId) (c : List C) : Prop := c = noop ∨ ∃ s d, OwnInit S x c s d

/-- A bookkeeping of `x` (its record's `cmds` is `rc`). -/
def YL (Q : InstId → List C → Prop) (x : InstId) (rc : Option (List C)) (lb : LbRec C) : Prop :=
  (∀ c, lb.cmds = some c → Q x c) ∧
  (lb.validating = true ∨ lb.waiting = true → lb.cmds ≠ none) ∧
  (stPREACCEPTED ≤ lb.status → lb.cmds ≠ none ∧ rc ≠ none) ∧
  (∀ e ∈ lb.prepareReplies, stPREACCEPTED ≤ e.status → Q x e.command)

/-- A record of `x`. -/
def YR (Q : InstId → List C → Prop) (x : InstId) (r : InstRec C) : Prop :=
  (∀ c, r.cmds = some c → Q x c) ∧ (stPREACCEPTED ≤ r.status → r.cmds ≠ none) ∧
  (r.initCmds ≠ none → r.cmds ≠ none) ∧ (∀ lb, r.lb = some lb → YL Q x r.cmds lb)

/-- `x` is held with an initial payload. -/
def Hd (σ : RState C) (x : InstId) : Prop := ∃ r, σ.inst x = some r ∧ r.initCmds ≠ none

def YSt (Q : InstId → List C → Prop) (K : InstId → Prop) (σ : RState C) : Prop :=
  (∀ x r, σ.inst x = some r → YR Q x r) ∧ ∀ x, K x → Hd σ x

def YRep (Q : InstId → List C → Prop) (e : PrepareReply C) : Prop :=
  stPREACCEPTED ≤ e.status → Q e.x e.command

def YEv (Q : InstId → List C → Prop) : Ev C → Prop
  | .accepted x _ v => Q x v.cmds
  | .committed x _ v => Q x v.cmds
  | .selfReply e => YRep Q e
  | _ => True

def YMsg (Q : InstId → List C → Prop) : Msg C → Prop
  | .accept m => Q m.x m.command
  | .commit m => Q m.x m.command
  | .prepareReply e => YRep Q e
  | _ => True

def YOut (Q : InstId → List C → Prop) : Out C → Prop
  | .send _ m => YMsg Q m
  | .ev e => YEv Q e
  | .repropose _ => True

def YO (Q : InstId → List C → Prop) (os : List (Out C)) : Prop := ∀ o ∈ os, YOut Q o

/-- `os` logs a pre-accept or validation of `y`. -/
def PEv (os : List (Out C)) (y : InstId) : Prop := ∃ o ∈ os, ∃ c, o.regOf = some (y, c)

/-- A block without pre-accept or validation events. -/
def YB (Q : InstId → List C → Prop) (K : InstId → Prop) (p : RState C × List (Out C)) : Prop :=
  YSt Q K p.1 ∧ YO Q p.2

/-- A block, its pre-accepted or validated instances added to `K`. -/
def YK (Q : InstId → List C → Prop) (K : InstId → Prop) (p : RState C × List (Out C)) : Prop :=
  YSt Q (fun y => K y ∨ PEv p.2 y) p.1 ∧ YO Q p.2

section Basics

variable {Q : InstId → List C → Prop} {K : InstId → Prop}

theorem opt_some_of_ne {α : Type} {o : Option α} (h : o ≠ none) : ∃ a, o = some a := by
  cases o with
  | none => exact absurd rfl h
  | some a => exact ⟨a, rfl⟩

theorem pa_le_of_com {s : Nat} (h : s ≥ stCOMMITTED) : stPREACCEPTED ≤ s := by
  unfold stPREACCEPTED; unfold stCOMMITTED at h; omega

theorem pa_le_of_acc {s : Nat} (h : s = stACCEPTED) : stPREACCEPTED ≤ s := by
  subst h; decide

theorem pa_le_of_isPA {s : Nat} (h : isPreAccepted s = true) : stPREACCEPTED ≤ s := by
  simp only [isPreAccepted, stPREACCEPTED, stPREACCEPTED_EQ, Bool.or_eq_true, beq_iff_eq] at h ⊢
  omega

theorem YO.nil : YO Q ([] : List (Out C)) := fun _ h => by cases h

theorem YO.append {o1 o2 : List (Out C)} (h1 : YO Q o1) (h2 : YO Q o2) : YO Q (o1 ++ o2) :=
  fun o ho => (List.mem_append.mp ho).elim (h1 o) (h2 o)

theorem YO.single {o : Out C} (h : YOut Q o) : YO Q [o] := fun o' ho => by
  simp only [List.mem_singleton] at ho; subst ho; exact h

theorem yo_sendAll {to : List Nat} {m : Msg C} (h : YMsg Q m) : YO Q (sendAll to m) := by
  intro o ho; obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho; exact h

theorem yo_map_rep (ps : List (Proposal C)) : YO Q (ps.map Out.repropose) := by
  intro o ho; simp only [List.mem_map] at ho; obtain ⟨p, _, rfl⟩ := ho; trivial

/-! ### Bookkeepings and records -/

theorem YL.congr {x : InstId} {rc : Option (List C)} {lb lb' : LbRec C} (h : YL Q x rc lb)
    (hc : lb'.cmds = lb.cmds) (hs : lb'.status = lb.status)
    (hp : lb'.prepareReplies = lb.prepareReplies)
    (hf : lb'.validating = true ∨ lb'.waiting = true → lb.validating = true ∨ lb.waiting = true) :
    YL Q x rc lb' := by
  refine ⟨fun c hc' => ?_, fun hfl => ?_, fun hst => ?_, fun e he => ?_⟩
  · rw [hc] at hc'; exact h.1 c hc'
  · rw [hc]; exact h.2.1 (hf hfl)
  · rw [hc]; rw [hs] at hst; exact h.2.2.1 hst
  · rw [hp] at he; exact h.2.2.2 e he

theorem YL.congr_cmds {x : InstId} {rc : Option (List C)} {lb lb' : LbRec C} (h : YL Q x rc lb)
    (hc : lb'.cmds = lb.cmds) (hp : lb'.prepareReplies = lb.prepareReplies)
    (hne : lb.cmds ≠ none) (hrc : stPREACCEPTED ≤ lb'.status → rc ≠ none) : YL Q x rc lb' := by
  refine ⟨fun c hc' => ?_, fun _ => ?_, fun hst => ⟨?_, hrc hst⟩, fun e he => ?_⟩
  · rw [hc] at hc'; exact h.1 c hc'
  · rw [hc]; exact hne
  · rw [hc]; exact hne
  · rw [hp] at he; exact h.2.2.2 e he

theorem YL.set {x : InstId} {rc : Option (List C)} {lb' : LbRec C} {c : List C} (hq : Q x c)
    (hcm : lb'.cmds = some c) (hrc : stPREACCEPTED ≤ lb'.status → rc ≠ none)
    (hd : ∀ e ∈ lb'.prepareReplies, stPREACCEPTED ≤ e.status → Q x e.command) : YL Q x rc lb' := by
  refine ⟨fun c' hc' => ?_, fun _ => ?_, fun hst => ⟨?_, hrc hst⟩, hd⟩
  · rw [hcm] at hc'; cases hc'; exact hq
  · rw [hcm]; simp
  · rw [hcm]; simp

theorem YL.rc_some {x : InstId} {rc : Option (List C)} {lb : LbRec C} (h : YL Q x rc lb)
    (c : List C) : YL Q x (some c) lb :=
  ⟨h.1, h.2.1, fun hs => ⟨(h.2.2.1 hs).1, by simp⟩, h.2.2.2⟩

theorem yr_default (x : InstId) : YR Q x (newInstanceDefault : InstRec C) := by
  refine ⟨fun c h => ?_, fun h => ?_, fun h => ?_, fun lb h => ?_⟩
  · simp [newInstanceDefault] at h
  · simp [newInstanceDefault, stNONE, stPREACCEPTED] at h
  · simp [newInstanceDefault] at h
  · simp [newInstanceDefault] at h

theorem YR.some {x : InstId} {r : InstRec C} {c : List C} (hq : Q x c) (hcm : r.cmds = some c)
    (hl : ∀ lb, r.lb = some lb → YL Q x r.cmds lb) : YR Q x r := by
  refine ⟨fun c' h => ?_, fun _ => ?_, fun _ => ?_, hl⟩
  · rw [hcm] at h; cases h; exact hq
  · rw [hcm]; simp
  · rw [hcm]; simp

theorem YR.congr {x : InstId} {r1 r : InstRec C} (h : YR Q x r1) (hs : r.status = r1.status)
    (hc : r.cmds = r1.cmds) (hic : r.initCmds = r1.initCmds) (hl : r.lb = r1.lb) : YR Q x r := by
  refine ⟨fun c h' => ?_, fun hs' => ?_, fun hi => ?_, fun lb hl' => ?_⟩
  · rw [hc] at h'; exact h.1 c h'
  · rw [hc]; rw [hs] at hs'; exact h.2.1 hs'
  · rw [hc]; rw [hic] at hi; exact h.2.2.1 hi
  · rw [hl] at hl'; rw [hc]; exact h.2.2.2 lb hl'

/-- `recoverOK` of a record `YR` holds of. -/
theorem yrep_recoverOK {σ : RState C} {x : InstId} {r : InstRec C} (h : YR Q x r) :
    YRep Q (recoverOK σ r x) := by
  intro hs
  obtain ⟨c, hc⟩ := opt_some_of_ne (h.2.1 hs)
  simp only [recoverOK, hc, Option.getD_some]
  exact h.1 c hc

/-! ### The state predicate -/

namespace YSt

variable {σ : RState C}

theorem mono_K (h : YSt Q K σ) {K' : InstId → Prop} (hK : ∀ y, K' y → K y) : YSt Q K' σ :=
  ⟨h.1, fun y hy => h.2 y (hK y hy)⟩

theorem of_inst (h : YSt Q K σ) {σ' : RState C} (he : σ'.inst = σ.inst) : YSt Q K σ' := by
  refine ⟨fun x r hr => ?_, fun x hx => ?_⟩
  · rw [he] at hr; exact h.1 x r hr
  · obtain ⟨r, hr, hn⟩ := h.2 x hx; exact ⟨r, by rw [he]; exact hr, hn⟩

theorem bumpRecv (h : YSt Q K σ) (b : Int) : YSt Q K (σ.bumpRecv b) := h.of_inst (by simp)
theorem bumpCrt (h : YSt Q K σ) (q : Nat) (n : Int) : YSt Q K (σ.bumpCrt q n) := h.of_inst (by simp)
theorem updateConflicts (h : YSt Q K σ) (cmds : List C) (x : InstId) (seq : Int) :
    YSt Q K (model.updateConflicts σ cmds x seq) := h.of_inst rfl
theorem waitingRecoveries (h : YSt Q K σ) (l : List InstId) :
    YSt Q K { σ with waitingRecoveries := l } := h.of_inst rfl
theorem crtSet (h : YSt Q K σ) (f : Nat → Int) : YSt Q K { σ with crtInstance := f } :=
  h.of_inst rfl

theorem setInst (h : YSt Q K σ) (x : InstId) (r : InstRec C) (hr : YR Q x r)
    (hd : Hd σ x → r.initCmds ≠ none) : YSt Q K (σ.setInst x r) := by
  refine ⟨fun y r' hy => ?_, fun y hy => ?_⟩
  · simp only [setInst_inst, upd_apply] at hy
    split at hy
    · rename_i hyx; subst hyx; cases hy; exact hr
    · exact h.1 y r' hy
  · by_cases hyx : y = x
    · subst hyx; exact ⟨r, by simp, hd (h.2 y hy)⟩
    · obtain ⟨r0, h0, hn⟩ := h.2 y hy
      exact ⟨r0, by simp [hyx, h0], hn⟩

theorem setInst_ic (h : YSt Q K σ) {x : InstId} {r1 : InstRec C} (hx : σ.inst x = some r1)
    (r : InstRec C) (hr : YR Q x r) (hic : r.initCmds = r1.initCmds) : YSt Q K (σ.setInst x r) :=
  h.setInst x r hr (fun ⟨r0, h0, hn⟩ => by rw [hx] at h0; cases h0; rw [hic]; exact hn)

theorem setInst_add (h : YSt Q K σ) (x : InstId) (r : InstRec C) (hr : YR Q x r)
    (hi : r.initCmds ≠ none) : YSt Q (fun y => K y ∨ y = x) (σ.setInst x r) := by
  have h' := h.setInst x r hr (fun _ => hi)
  refine ⟨h'.1, fun y hy => ?_⟩
  rcases hy with hy | hy
  · exact h'.2 y hy
  · subst hy; exact ⟨r, by simp, hi⟩

theorem setInst_lbf (h : YSt Q K σ) {x : InstId} {r1 : InstRec C} {lb1 : LbRec C}
    (hx : σ.inst x = some r1) (hl : r1.lb = some lb1) (lb' : LbRec C)
    (hY : YL Q x r1.cmds lb1 → YL Q x r1.cmds lb') :
    YSt Q K (σ.setInst x { r1 with lb := some lb' }) := by
  have hr := h.1 x r1 hx
  refine h.setInst_ic hx _ ⟨hr.1, hr.2.1, hr.2.2.1, fun lb hl' => ?_⟩ rfl
  simp only [Option.some.injEq] at hl'
  subst hl'
  exact hY (hr.2.2.2 lb1 hl)

theorem getOrDefault (h : YSt Q K σ) (x : InstId) : YSt Q K (model.getOrDefault σ x).1 := by
  unfold model.getOrDefault
  split
  · exact h
  · next hn =>
    exact h.setInst _ _ (yr_default x) (fun ⟨r0, h0, _⟩ => by rw [hn] at h0; cases h0)

theorem modLb (h : YSt Q K σ) (x : InstId) (f : LbRec C → LbRec C)
    (hf : ∀ r lb, σ.inst x = some r → r.lb = some lb → YL Q x r.cmds lb → YL Q x r.cmds (f lb)) :
    YSt Q K (model.modLb σ x f) := by
  unfold model.modLb
  split
  · next r hr =>
    split
    · next lb hlb => exact h.setInst_lbf hr hlb _ (hf r lb hr hlb)
    · exact h
  · exact h

/-- `modLb` with a function that keeps payload, status and replies and only clears flags. -/
theorem modLb_keep (h : YSt Q K σ) (x : InstId) (f : LbRec C → LbRec C)
    (hc : ∀ lb, (f lb).cmds = lb.cmds) (hs : ∀ lb, (f lb).status = lb.status)
    (hp : ∀ lb, (f lb).prepareReplies = lb.prepareReplies)
    (hfl : ∀ lb, (f lb).validating = true ∨ (f lb).waiting = true →
      lb.validating = true ∨ lb.waiting = true) :
    YSt Q K (model.modLb σ x f) :=
  h.modLb x f (fun _ lb _ _ hy => hy.congr (hc lb) (hs lb) (hp lb) (hfl lb))

end YSt

theorem modLb_at {σ : RState C} {x : InstId} {r : InstRec C} {lb : LbRec C}
    (h1 : σ.inst x = some r) (h2 : r.lb = some lb) (f : LbRec C → LbRec C) :
    (model.modLb σ x f).inst x = some { r with lb := some (f lb) } := by
  unfold model.modLb
  simp [h1, h2]

theorem YB.nil {σ : RState C} (h : YSt Q K σ) : YB Q K (σ, []) := ⟨h, YO.nil⟩

theorem YB.seq {σ1 σ2 : RState C} {o1 o2 : List (Out C)} (h1 : YB Q K (σ1, o1))
    (h2 : YB Q K (σ2, o2)) : YB Q K (σ2, o1 ++ o2) := ⟨h2.1, h1.2.append h2.2⟩

theorem YB.yk {p : RState C × List (Out C)} (h : YB Q K p) (hn : NR p.2) : YK Q K p := by
  refine ⟨h.1.mono_K (fun y hy => ?_), h.2⟩
  rcases hy with hy | ⟨o, ho, c, hc⟩
  · exact hy
  · rw [hn o ho] at hc; cases hc

theorem PEv.append {o1 o2 : List (Out C)} {y : InstId} (h : PEv (o1 ++ o2) y) : PEv o1 y ∨ PEv o2 y := by
  obtain ⟨o, ho, c, hc⟩ := h
  rcases List.mem_append.mp ho with ho | ho
  · exact Or.inl ⟨o, ho, c, hc⟩
  · exact Or.inr ⟨o, ho, c, hc⟩

theorem PEv.of_nr {os : List (Out C)} {y : InstId} (hn : NR os) (h : PEv os y) : False := by
  obtain ⟨o, ho, c, hc⟩ := h
  rw [hn o ho] at hc; cases hc

theorem YK.seq {σ1 σ2 : RState C} {o1 o2 : List (Out C)} (h1 : YK Q K (σ1, o1))
    (h2 : YK Q (fun y => K y ∨ PEv o1 y) (σ2, o2)) : YK Q K (σ2, o1 ++ o2) := by
  refine ⟨h2.1.mono_K (fun y hy => ?_), h1.2.append h2.2⟩
  rcases hy with hy | hy
  · exact Or.inl (Or.inl hy)
  · rcases PEv.append hy with hy | hy
    · exact Or.inl (Or.inr hy)
    · exact Or.inr hy

end Basics

/-! ## The building blocks -/

section Blocks

variable {Q : InstId → List C → Prop} {K : InstId → Prop}

theorem committedHere_y {τ : RState C} (hS : YSt Q K τ) (x : InstId) : YB Q K (committedHere τ x) := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact YB.nil hS
    | skip
  rename_i r hr _ _ lb hlb _ ps _
  exact ⟨hS.setInst_lbf hr hlb _ (fun hy => hy.congr rfl rfl rfl (fun h => h)), yo_map_rep ps⟩

theorem recoveryAccept_y {τ : RState C} (hS : YSt Q K τ) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) (fv : Bool) (hq : Q x cmds) :
    YB Q K (recoveryAccept τ alive x cmds seq deps fv) := by
  unfold recoveryAccept
  split
  · next r hr =>
    split
    · next lb hlb =>
      dsimp only
      have hY := (hS.1 x r hr).2.2.2 lb hlb
      refine ⟨((hS.setInst_ic hr _ ?yr (by rfl)).bumpCrt _ _).updateConflicts _ _ _,
        YO.append (YO.append (YO.single hq) ?_) (yo_sendAll hq)⟩
      case yr =>
        refine YR.some hq rfl (fun lb2 hl2 => ?_)
        simp only [Option.some.injEq] at hl2
        subst hl2
        exact YL.set hq rfl (fun _ => by simp) hY.2.2.2
      split
      · exact YO.single trivial
      · exact YO.nil
    · exact YB.nil hS
  · exact YB.nil hS

theorem recoveryAcceptNop_y {τ : RState C} (hS : YSt Q K τ) (hn : ∀ y, Q y noop)
    (alive : Nat → Bool) (x : InstId) : YB Q K (recoveryAcceptNop τ alive x) :=
  recoveryAccept_y hS alive x _ _ _ _ (hn x)

theorem recoveryCommit_y {τ : RState C} (hS : YSt Q K τ) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) (hq : Q x cmds) :
    YB Q K (recoveryCommit τ alive x cmds seq deps) := by
  unfold recoveryCommit
  split
  · next r hr =>
    split
    · next lb hlb =>
      dsimp only
      have hY := (hS.1 x r hr).2.2.2 lb hlb
      refine ⟨(committedHere_y ?h1 x).1, YO.append (YO.append (YO.single hq)
        (committedHere_y ?h1 x).2) (yo_sendAll hq)⟩
      refine ((hS.setInst_ic hr _ ?yr (by rfl)).bumpCrt _ _).updateConflicts _ _ _
      refine YR.some hq rfl (fun lb2 hl2 => ?_)
      simp only [Option.some.injEq] at hl2
      subst hl2
      exact YL.set hq rfl (fun _ => by simp) hY.2.2.2
    · exact YB.nil hS
  · exact YB.nil hS

theorem endWait_y {τ : RState C} (hS : YSt Q K τ) (hn : ∀ y, Q y noop) (alive : Nat → Bool)
    (x : InstId) (hw : ∀ r lb, τ.inst x = some r → r.lb = some lb → lb.waiting = true)
    {p : RState C × List (Out C)} (he : endWait τ alive x = some p) : YB Q K p := by
  unfold endWait at he
  dsimp only at he
  split at he
  · cases he
  next r hr =>
  split at he
  · cases he
  next lb hlb =>
  have hY := (hS.1 x r hr).2.2.2 lb hlb
  split at he
  · next e hfind =>
    have hmem : e ∈ lb.prepareReplies :=
      List.mem_of_mem_drop (List.mem_of_find?_eq_some hfind)
    split at he
    · next hc =>
      injection he with he; subst he
      exact recoveryCommit_y hS alive x _ _ _ (hY.2.2.2 e hmem (pa_le_of_com hc))
    split at he
    · next hc =>
      injection he with he; subst he
      exact recoveryAccept_y hS alive x _ _ _ _ (hY.2.2.2 e hmem (pa_le_of_acc hc))
    · injection he with he; subst he
      exact recoveryAcceptNop_y hS hn alive x
  · split at he
    · injection he with he; subst he
      exact recoveryAcceptNop_y hS hn alive x
    split at he
    · injection he with he; subst he
      obtain ⟨c, hc⟩ := opt_some_of_ne (hY.2.1 (Or.inr (hw r lb hr hlb)))
      refine recoveryAccept_y hS alive x _ _ _ _ ?_
      rw [hc]; exact hY.1 c hc
    split at he
    · injection he with he; subst he
      exact recoveryAcceptNop_y hS hn alive x
    · cases he

theorem recoveryLB_y {τ τ' : RState C} (hS : YSt Q K τ) {x : InstId} {b : Int}
    {o : Option (LbRec C)} (hh : recoveryLB τ x b = (τ', o)) : YSt Q K τ' := by
  rcases o with _ | lb
  · rcases recoveryLB_none hh with h | ⟨r, lb, hr, hlb, h⟩
    · rw [h]; exact hS
    · rw [h]
      exact hS.setInst_lbf hr hlb _ (fun hy => hy.congr rfl rfl rfl
        (fun h => h.elim (fun h => by cases h) (fun h => by cases h)))
  · rw [(recoveryLB_some hh).1]; exact hS

theorem checkWaitingPass_y {τ : RState C} (hS : YSt Q K τ) (hn : ∀ y, Q y noop)
    (alive : Nat → Bool) :
    YB Q K ((checkWaitingPass τ alive).1, (checkWaitingPass τ alive).2.1) := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => YB Q K (acc.1, acc.2.1))
    (fun (acc : RState C × List (Out C) × List InstId × Bool) (iid : InstId) =>
      match acc with
      | (σ, outs, still, pr) =>
        match (σ.inst iid).bind (·.lb) with
        | none => (σ, outs, still, true)
        | some lb =>
          if !lb.waiting then (σ, outs, still, true) else
          match recoveryLB σ iid lb.lastTriedBallot with
          | (σ, none) => (σ, outs, still, true)
          | (σ, some _) => match endWait σ alive iid with
            | some (σ, o) => (modLb σ iid (fun lb => { lb with waiting := false }), outs ++ o,
                              still, true)
            | none => (σ, outs, still ++ [iid], pr))
    τ.waitingRecoveries (τ, [], [], false) (YB.nil hS) ?_
  · exact ⟨key.1.of_inst rfl, key.2⟩
  · intro acc iid _ hacc
    rcases acc with ⟨σ1, outs, still, pr⟩
    dsimp only at hacc ⊢
    split
    · exact hacc
    · next lb hb =>
      split
      · exact hacc
      · next hwt =>
        rcases hr : recoveryLB σ1 iid _ with ⟨σ2, _ | lb'⟩
        · dsimp only
          exact ⟨recoveryLB_y hacc.1 hr, hacc.2⟩
        · dsimp only
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact hacc
          · dsimp only
            have h3 := endWait_y hacc.1 hn alive iid (fun r lb2 h1 h2 => by
              obtain ⟨r', h1', h2'⟩ := bind_lb_some hb
              rw [h1'] at h1; cases h1; rw [h2'] at h2; cases h2
              simpa using hwt) he
            exact ⟨h3.1.modLb_keep iid _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
              (fun _ h => h.elim Or.inl (fun h => by cases h)), hacc.2.append h3.2⟩

theorem checkWaitingN_y (hn : ∀ y, Q y noop) (alive : Nat → Bool) (k : Nat) {τ : RState C}
    (hS : YSt Q K τ) : YB Q K (checkWaitingN alive k τ) := by
  induction k generalizing τ with
  | zero => exact YB.nil hS
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    have h1 := checkWaitingPass_y hS hn alive
    split
    · exact YB.seq h1 (ih h1.1)
    · exact h1

theorem checkWaiting_y {τ : RState C} (hS : YSt Q K τ) (hn : ∀ y, Q y noop) (alive : Nat → Bool) :
    YB Q K (checkWaiting τ alive) :=
  checkWaitingN_y hn alive _ hS

/-- A commit's tail: `committedHere`, then `checkWaiting`. -/
theorem cw_y {σ1 : RState C} (h1 : YSt Q K σ1) (hn : ∀ y, Q y noop) (x : InstId)
    (alive : Nat → Bool) :
    YSt Q K (checkWaiting (committedHere σ1 x).1 alive).1 ∧ YO Q (committedHere σ1 x).2 ∧
      YO Q (checkWaiting (committedHere σ1 x).1 alive).2 :=
  ⟨(checkWaiting_y (committedHere_y h1 x).1 hn alive).1, (committedHere_y h1 x).2,
   (checkWaiting_y (committedHere_y h1 x).1 hn alive).2⟩

theorem validateHere_y {τ : RState C} (hS : YSt Q K τ) (x : InstId) (b : Int) (cmds : List C)
    (seq : Int) (deps : List Int) (hq : Q x cmds) :
    YSt Q (fun y => K y ∨ y = x) (validateHere τ x b cmds seq deps).1 ∧
      YO Q (validateHere τ x b cmds seq deps).2.2 := by
  unfold validateHere
  dsimp only
  have h0 := hS.getOrDefault x
  have hg := Mono.getOrDefault_snd_eq τ x
  refine ⟨((h0.setInst_add x _ ?yr (by simp)).bumpCrt _ _).updateConflicts _ _ _,
    YO.single trivial⟩
  refine YR.some hq rfl (fun lb hl => ?_)
  exact ((h0.1 x _ hg).2.2.2 lb hl).rc_some _

theorem validateHere_pev (τ : RState C) (x : InstId) (b : Int) (cmds : List C) (seq : Int)
    (deps : List Int) : ∀ o ∈ (validateHere τ x b cmds seq deps).2.2, ∀ y c,
      o.regOf = some (y, c) → y = x := by
  unfold validateHere
  dsimp only
  intro o ho y c hc
  simp only [List.mem_singleton] at ho; subst ho
  simp only [Out.regOf, Ev.regOf, Option.some.injEq, Prod.mk.injEq] at hc
  exact hc.1.symm

theorem validateHere_pev_mem (τ : RState C) (x : InstId) (b : Int) (cmds : List C) (seq : Int)
    (deps : List Int) : PEv (validateHere τ x b cmds seq deps).2.2 x := by
  unfold validateHere
  exact ⟨_, List.mem_singleton_self _, cmds, rfl⟩

theorem wK_y {σ : RState C} (h : YSt Q K σ) (x : InstId) (k : Int) : YSt Q K (wK σ x k) := by
  unfold wK
  split
  · next r hr =>
    split
    · exact h.setInst_ic hr _ ((h.1 x r hr).congr rfl rfl rfl rfl) rfl
    · exact h
  · exact h

/-- `hValidateOK`'s wait (l. 67-68). -/
theorem wait_tail_y {σ : RState C} (hS : YSt Q K σ) (hn : ∀ y, Q y noop) (x : InstId) (k : Int)
    (alive : Nat → Bool) (e : Ev C) (he : YEv Q e) :
    YB Q K ((checkWaiting { wK σ x k with waitingRecoveries := (wK σ x k).waitingRecoveries ++ [x] }
        alive).1,
      [.ev e] ++ ((List.range nR).filter (· ≠ (wK σ x k).id)).map
        (fun q => Out.send q (.waiting ⟨x, k⟩)) ++
      (checkWaiting { wK σ x k with waitingRecoveries := (wK σ x k).waitingRecoveries ++ [x] }
        alive).2) := by
  have hc := checkWaiting_y ((wK_y hS x k).waitingRecoveries ((wK σ x k).waitingRecoveries ++ [x]))
    hn alive
  refine ⟨hc.1, YO.append (YO.append (YO.single he) ?_) hc.2⟩
  intro o ho
  simp only [List.mem_map] at ho
  obtain ⟨q, _, rfl⟩ := ho
  trivial

theorem hValidateOK_y {τ : RState C} (hS : YSt Q K τ) (hn : ∀ y, Q y noop) (alive : Nat → Bool)
    (m : ValidateOK) : YB Q K (hValidateOK τ alive m) := by
  unfold hValidateOK
  dsimp only
  have h0 := hS.bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact YB.nil (recoveryLB_y h0 hr)
  · obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hY := (h0.1 m.x r hrr).2.2.2 lb hlb
    split
    · exact YB.nil h0
    next hv =>
    have hval : lb.validating = true := by simpa using hv
    have hcm : lb.cmds ≠ none := hY.2.1 (Or.inl hval)
    obtain ⟨c, hc⟩ := opt_some_of_ne hcm
    have hq : Q m.x (lb.cmds.getD []) := by rw [hc]; exact hY.1 c hc
    have hm := h0.modLb m.x (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv })
      (fun r0 lb0 h1 h2 _ => by
        rw [hrr] at h1; cases h1; rw [hlb] at h2; cases h2
        exact hY.congr rfl rfl rfl (fun h => h))
    split
    · exact YB.nil h0
    split
    · exact YB.nil hm
    have hm2 := hm.modLb_keep m.x (fun lb => { lb with validating := false }) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ h => h.elim (fun h => by cases h) Or.inr)
    split
    · exact recoveryAccept_y hm2 alive m.x _ _ _ _ hq
    split
    · exact recoveryAcceptNop_y hm2 hn alive m.x
    have hat := modLb_at (modLb_at hrr hlb (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv })) rfl (fun lb => { lb with validating := false })
    have hm3 := hm2.modLb m.x (fun lb => { lb with waiting := true }) (fun r0 lb0 h1 h2 _ => by
      rw [hat] at h1; cases h1; cases h2
      exact hY.congr_cmds rfl rfl hcm (fun hs => (hY.2.2.1 hs).2))
    exact wait_tail_y hm3 hn m.x _ alive _ (by trivial)

/-- The Validate phase's core (l. 58). -/
theorem rfq_tail_y {σa : RState C} (hS : YSt Q K σa) (hn : ∀ y, Q y noop) (alive : Nat → Bool)
    (x : InstId) (b : Int) (cmd : List C) (seq : Int) (deps : List Int) (sends : List (Out C))
    (hs : YO Q sends) (hsn : NR sends) (hq : Q x cmd) :
    YK Q K
      ((hValidateOK (validateHere σa x b cmd seq deps).1 alive
        (validateHere σa x b cmd seq deps).2.1).1,
      (validateHere σa x b cmd seq deps).2.2 ++ sends ++
        (hValidateOK (validateHere σa x b cmd seq deps).1 alive
          (validateHere σa x b cmd seq deps).2.1).2) := by
  have h1 := validateHere_y hS x b cmd seq deps hq
  have h2 := hValidateOK_y h1.1 hn alive (validateHere σa x b cmd seq deps).2.1
  refine ⟨h2.1.mono_K (fun y hy => ?_), YO.append (YO.append h1.2 hs) h2.2⟩
  rcases hy with hy | hy
  · exact Or.inl hy
  · right
    rcases PEv.append hy with hy | hy
    · rcases PEv.append hy with ⟨o, ho, c, hc⟩ | hy
      · exact validateHere_pev σa x b cmd seq deps o ho y c hc
      · exact (PEv.of_nr hsn hy).elim
    · exact (PEv.of_nr (hValidateOK_nr _ alive _) hy).elim

theorem recoverFromQuorum_y {τ : RState C} (hS : YSt Q K τ) (hn : ∀ y, Q y noop)
    (alive : Nat → Bool) (x : InstId) : YK Q K (recoverFromQuorum τ alive x) := by
  unfold recoverFromQuorum
  rcases hl : (τ.inst x).bind (·.lb) with _ | lb0
  · exact YB.yk (YB.nil hS) NR.nil
  obtain ⟨r, hr, hrl⟩ := bind_lb_some hl
  have hY := (hS.1 x r hr).2.2.2 lb0 hrl
  have hmemQ : ∀ e, e ∈ lb0.prepareReplies.take lb0.qSize → stPREACCEPTED ≤ e.status →
      Q x e.command := fun e he => hY.2.2.2 e (List.mem_of_mem_take he)
  dsimp only
  split
  · next e hf =>
    have hm := (List.mem_filter.mp (List.mem_of_find?_eq_some hf)).1
    have hp : e.status ≥ stCOMMITTED := by simpa using List.find?_some hf
    exact YB.yk (recoveryCommit_y hS alive x _ _ _ (hmemQ e hm (pa_le_of_com hp)))
      (recoveryCommit_nr τ alive x _ _ _)
  split
  · next e hf =>
    have hm := (List.mem_filter.mp (List.mem_of_find?_eq_some hf)).1
    have hp : e.status = stACCEPTED := by simpa using List.find?_some hf
    exact YB.yk (recoveryAccept_y hS alive x _ _ _ _ (hmemQ e hm (pa_le_of_acc hp)))
      (recoveryAccept_nr τ alive x _ _ _ _)
  split
  · exact YB.yk (recoveryAcceptNop_y hS hn alive x) (recoveryAccept_nr τ alive x _ _ _ _)
  split
  · exact YB.yk (recoveryAcceptNop_y hS hn alive x) (recoveryAccept_nr τ alive x _ _ _ _)
  next ch hch =>
  split
  · exact YB.yk (recoveryAcceptNop_y hS hn alive x) (recoveryAccept_nr τ alive x _ _ _ _)
  obtain ⟨hq, hpa, -, -⟩ := rset_head hch
  have hQc : Q x ch.command := hmemQ ch hq (pa_le_of_isPA hpa)
  refine rfq_tail_y (hS.modLb x _ ?hf) hn alive x _ _ _ _ _ ?hs ?hsn hQc
  case hf =>
    intro r1 lb1 h1 h2 _
    rw [hr] at h1; cases h1; rw [hrl] at h2; cases h2
    exact YL.set hQc rfl (fun hs => (hY.2.2.1 hs).2) hY.2.2.2
  case hs =>
    intro o ho
    simp only [List.mem_map] at ho
    obtain ⟨e, _, rfl⟩ := ho
    trivial
  case hsn =>
    intro o ho
    simp only [List.mem_map] at ho
    obtain ⟨e, _, rfl⟩ := ho
    rfl

theorem hPrepareReply_y {τ : RState C} (hS : YSt Q K τ) (hn : ∀ y, Q y noop) (alive : Nat → Bool)
    (m : PrepareReply C) (hm : YRep Q m) : YK Q K (hPrepareReply τ alive m) := by
  unfold hPrepareReply
  dsimp only
  have h0 := hS.bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact YB.yk (YB.nil (recoveryLB_y h0 hr)) NR.nil
  · obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm1 := h0.modLb m.x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })
      (fun r0 lb0 h1 h2 _ => by
        rw [hrr] at h1; cases h1; rw [hlb] at h2; cases h2
        have hY := (h0.1 m.x r hrr).2.2.2 lb hlb
        refine ⟨hY.1, hY.2.1, hY.2.2.1, fun e he hs => ?_⟩
        rcases List.mem_append.mp he with he | he
        · exact hY.2.2.2 e he hs
        · simp only [List.mem_singleton] at he; subst he; exact hm hs)
    split
    · exact YB.yk (YB.nil h0) NR.nil
    split
    · exact YB.yk (YB.nil h0) NR.nil
    split
    · exact YB.yk (checkWaiting_y hm1 hn alive) (checkWaiting_nr _ alive)
    split
    · exact YB.yk (YB.nil hm1) NR.nil
    have hm2 := hm1.modLb_keep m.x
      (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ h => h)
    have h1 := recoverFromQuorum_y hm2 hn alive m.x
    exact YK.seq h1 (YB.yk (checkWaiting_y h1.1 hn alive) (checkWaiting_nr _ alive))

theorem hPrepare_y {τ : RState C} (hS : YSt Q K τ) (m : Prepare) : YB Q K (hPrepare τ m) := by
  unfold hPrepare
  dsimp only
  have h0 := (hS.bumpRecv m.ballot).getOrDefault m.x
  have hg := Mono.getOrDefault_snd_eq (τ.bumpRecv m.ballot) m.x
  have hY := h0.1 m.x _ hg
  split
  · exact YB.nil h0
  · refine ⟨h0.setInst_ic hg _ (hY.congr (by rfl) (by rfl) (by rfl) (by rfl)) (by rfl),
      YO.single ?_⟩
    exact yrep_recoverOK (hY.congr (by rfl) (by rfl) (by rfl) (by rfl))

theorem hRecover_y {τ : RState C} (hS : YSt Q K τ) (alive : Nat → Bool) (x : InstId) :
    YB Q K (hRecover τ alive x) := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool), YSt Q K τ0 →
      τ0.inst x = some r0 →
      YB Q K (if stop = true then (τ0, ([] : List (Out C))) else
        match nextBallot τ0 r0.bal 0 with
        | none => (τ0, [])
        | some b =>
          (τ0.setInst x { r0 with bal := b, lb := some { (lbDefault : LbRec C) with
              clientProposals := r0.lb.bind (·.clientProposals), lastTriedBallot := b,
              prepareReplies := [recoverOK τ0 { r0 with bal := b } x], preparing := true } },
            [Out.ev (.selfReply (recoverOK τ0 { r0 with bal := b } x))] ++
              bcastPrepare τ0 alive x b)) := by
    intro τ0 r0 stop h0 hr0
    have hY0 := h0.1 x r0 hr0
    split
    · exact YB.nil h0
    · split
      · exact YB.nil h0
      · next b _ =>
        have hY1 : YR Q x { r0 with bal := b } := hY0.congr rfl rfl rfl rfl
        refine ⟨h0.setInst_ic hr0 _ ⟨hY0.1, hY0.2.1, hY0.2.2.1, fun lb hl => ?_⟩ rfl,
          YO.append (YO.single (yrep_recoverOK hY1)) (by unfold bcastPrepare; exact yo_sendAll trivial)⟩
        simp only [Option.some.injEq] at hl
        subst hl
        refine ⟨fun c h => ?_, fun h => ?_, fun h => ?_, fun e he hs => ?_⟩
        · simp [lbDefault] at h
        · simp [lbDefault] at h
        · simp [lbDefault, stNONE, stPREACCEPTED] at h
        · simp only [List.mem_singleton] at he; subst he
          exact yrep_recoverOK hY1 hs
  rcases hh : τ.inst x with _ | r0
  · exact key _ _ _ (hS.setInst _ _ (yr_default x) (fun ⟨r1, h1, _⟩ => by rw [hh] at h1; cases h1))
      (by simp)
  · exact key _ _ _ hS hh

theorem hPreAccept_y {τ : RState C} (hS : YSt Q K τ) (m : PreAccept C) (hq : Q m.x m.command) :
    YK Q K (hPreAccept τ m) := by
  unfold hPreAccept
  dsimp only
  have h0 := ((hS.bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  have hg := Mono.getOrDefault_snd_eq ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x
  split
  · exact YB.yk (YB.nil h0) NR.nil
  · refine ⟨((h0.setInst_add m.x _ ?yr (by simp)).updateConflicts _ _ _).mono_K ?hk, ?ho⟩
    case yr =>
      refine YR.some hq rfl (fun lb hl => ?_)
      exact ((h0.1 m.x _ hg).2.2.2 lb hl).rc_some _
    case hk =>
      intro y hy
      rcases hy with hy | ⟨o, ho, c, hc⟩
      · exact Or.inl hy
      · right
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · simp only [Out.regOf, Ev.regOf, Option.some.injEq, Prod.mk.injEq] at hc
          exact hc.1.symm
        · cases hc
    case ho =>
      intro o ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> trivial

theorem hValidate_y {τ : RState C} (hS : YSt Q K τ) (m : Accept C)
    (hq : Q m.x m.command) : YK Q K (hValidate τ m) := by
  unfold hValidate
  dsimp only
  have h0 := (hS.bumpRecv m.ballot).getOrDefault m.x
  split
  · exact YB.yk (YB.nil h0) NR.nil
  · have h1 := validateHere_y h0 m.x m.ballot m.command m.seq m.deps hq
    refine ⟨h1.1.mono_K (fun y hy => ?_), h1.2.append (YO.single trivial)⟩
    rcases hy with hy | hy
    · exact Or.inl hy
    · right
      rcases PEv.append hy with ⟨o, ho, c, hc⟩ | ⟨o, ho, c, hc⟩
      · exact validateHere_pev _ m.x m.ballot m.command m.seq m.deps o ho y c hc
      · simp only [List.mem_singleton] at ho; subst ho; cases hc

theorem hWaiting_y {τ : RState C} (hS : YSt Q K τ) (hn : ∀ y, Q y noop) (alive : Nat → Bool)
    (m : Waiting) : YB Q K (hWaiting τ alive m) := by
  unfold hWaiting
  dsimp only
  split
  · exact YB.nil hS
  · have h1 := hS.getOrDefault m.x
    have h2 := Mono.getOrDefault_snd_eq τ m.x
    have h3 : YSt Q K (if m.k > (getOrDefault τ m.x).2.waitingK then
        (getOrDefault τ m.x).1.setInst m.x { (getOrDefault τ m.x).2 with waitingK := m.k }
        else (getOrDefault τ m.x).1) := by
      split
      · exact h1.setInst_ic h2 _ ((h1.1 m.x _ h2).congr rfl rfl rfl rfl) rfl
      · exact h1
    exact checkWaiting_y h3 hn alive

theorem hCommit_y {τ : RState C} (hS : YSt Q K τ) (hn : ∀ y, Q y noop) (alive : Nat → Bool)
    (m : Accept C) (hq : Q m.x m.command) : YB Q K (hCommit τ alive m) := by
  unfold hCommit
  dsimp only
  have h0 := ((hS.bumpCrt m.x.q m.x.i).bumpRecv m.ballot).getOrDefault m.x
  have hg := Mono.getOrDefault_snd_eq ((τ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot) m.x
  split
  · exact YB.nil h0
  · split
    · exact YB.nil h0
    · refine ⟨(cw_y ?h1 hn m.x alive).1, YO.append (YO.append (YO.single hq)
        (cw_y ?h1 hn m.x alive).2.1) (cw_y ?h1 hn m.x alive).2.2⟩
      refine (h0.setInst_ic hg _ ?yr (by rfl)).updateConflicts _ _ _
      refine YR.some hq rfl (fun lb hl => ?_)
      exact ((h0.1 m.x _ hg).2.2.2 lb hl).rc_some _

theorem hAccept_y {τ : RState C} (hS : YSt Q K τ) (m : Accept C) (hq : Q m.x m.command) :
    YB Q K (hAccept τ m) := by
  unfold hAccept
  dsimp only
  have h0 := ((hS.bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  have hg := Mono.getOrDefault_snd_eq ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x
  split
  · exact YB.nil h0
  · split
    · exact ⟨h0, YO.append YO.nil (YO.single trivial)⟩
    · refine ⟨(h0.setInst_ic hg _ ?yr (by rfl)).updateConflicts _ _ _,
        YO.append (YO.single hq) (YO.single trivial)⟩
      refine YR.some hq rfl (fun lb hl => ?_)
      exact ((h0.1 m.x _ hg).2.2.2 lb hl).rc_some _

theorem hAcceptReply_y {τ : RState C} (hS : YSt Q K τ) (hn : ∀ y, Q y noop) (alive : Nat → Bool)
    (m : AcceptReply) : YB Q K (hAcceptReply τ alive m) := by
  unfold hAcceptReply
  split
  · exact YB.nil hS
  · next r hr =>
    split
    · exact YB.nil hS
    · next lb hlb =>
      have h0 := hS.bumpRecv m.ballot
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have hY := (hS.1 m.x r hr).2.2.2 lb hlb
      dsimp only
      split
      · exact YB.nil h0
      next hst =>
      have hacc : stPREACCEPTED ≤ lb.status := by
        simp only [stPREACCEPTED, stACCEPTED] at hst ⊢; omega
      obtain ⟨c, hc⟩ := opt_some_of_ne (hY.2.2.1 hacc).1
      obtain ⟨c', hc'⟩ := opt_some_of_ne (hY.2.2.1 hacc).2
      have hq : Q m.x (lb.cmds.getD []) := by rw [hc]; exact hY.1 c hc
      have hq' : Q m.x (r.cmds.getD []) := by rw [hc']; exact (hS.1 m.x r hr).1 c' hc'
      split
      · exact YB.nil h0
      split
      · exact YB.nil h0
      split
      · refine ⟨(cw_y ?h1 hn m.x alive).1, YO.append (YO.append (YO.append (YO.single hq')
          (cw_y ?h1 hn m.x alive).2.1) (yo_sendAll hq)) (cw_y ?h1 hn m.x alive).2.2⟩
        refine h0.setInst_ic hr' _ ?yr (by rfl)
        refine ⟨(hS.1 m.x r hr).1, fun _ => (hY.2.2.1 hacc).2, (hS.1 m.x r hr).2.2.1,
          fun lb2 hl2 => ?_⟩
        simp only [Option.some.injEq] at hl2
        subst hl2
        exact hY.congr_cmds rfl rfl (hY.2.2.1 hacc).1 (fun _ => (hY.2.2.1 hacc).2)
      · exact YB.nil (h0.setInst_lbf hr' hlb _ (fun hy => hy.congr rfl rfl rfl (fun h => h)))

theorem hPreAcceptReply_y {τ : RState C} (hS : YSt Q K τ) (hn : ∀ y, Q y noop)
    (alive : Nat → Bool) (m : PreAcceptReply) : YB Q K (hPreAcceptReply τ alive m) := by
  unfold hPreAcceptReply
  split
  · exact YB.nil hS
  · next r hr =>
    split
    · exact YB.nil hS
    · next lb hlb =>
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 := hS.bumpRecv m.ballot
      have hY := (hS.1 m.x r hr).2.2.2 lb hlb
      dsimp only
      split
      · exact YB.nil h0
      split
      · exact YB.nil h0
      split
      · exact YB.nil h0
      split
      · exact YB.nil h0
      split
      · exact YB.nil h0
      next hst =>
      have hpa : stPREACCEPTED ≤ lb.status := by
        simp only [stPREACCEPTED, stPREACCEPTED_EQ] at hst ⊢; omega
      obtain ⟨c, hc⟩ := opt_some_of_ne (hY.2.2.1 hpa).1
      have hq : Q m.x (lb.cmds.getD []) := by rw [hc]; exact hY.1 c hc
      split
      · refine ⟨(cw_y ?h1 hn m.x alive).1, YO.append (YO.append (YO.append (fun o ho => ?_)
            (cw_y ?h1 hn m.x alive).2.1) (cw_y ?h1 hn m.x alive).2.2) (yo_sendAll hq)⟩
        · refine h0.setInst_ic hr' _ ?yr (by rfl)
          refine YR.some (hY.1 c hc) hc (fun lb2 hl2 => ?_)
          simp only [Option.some.injEq] at hl2
          subst hl2
          exact YL.set (hY.1 c hc) hc (fun _ => by simp [hc]) hY.2.2.2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl
          · exact hq
          · trivial
      split
      · refine ⟨h0.setInst_ic hr' _ ?yr2 (by rfl), YO.append (YO.single hq) (yo_sendAll hq)⟩
        refine YR.some (hY.1 c hc) hc (fun lb2 hl2 => ?_)
        simp only [Option.some.injEq] at hl2
        subst hl2
        exact YL.set (hY.1 c hc) hc (fun _ => by simp [hc]) hY.2.2.2
      · exact YB.nil (h0.setInst_lbf hr' hlb _ (fun hy => hy.congr rfl rfl rfl (fun h => h)))

/-- `hPropose`'s blocks, its event's payload `Q`'s. -/
theorem hPropose_y {τ : RState C} (hS : YSt Q K τ) (alive : Nat → Bool) (props : List (Proposal C))
    (hown : ∀ x b c s d v, Out.ev (.preAccepted x b c s d v) ∈ (hPropose τ alive props).2 →
      Q x c) :
    YK Q K (hPropose τ alive props) := by
  have hown' := hown
  unfold hPropose at hown' ⊢
  split
  · exact YB.yk (YB.nil hS) NR.nil
  · rename_i hc
    simp only [hc, ↓reduceIte] at hown'
    unfold startPhase1 at hown' ⊢
    dsimp only at hown' ⊢
    have hp := hown' _ _ _ _ _ _ (List.mem_append_left _ (List.mem_singleton_self _))
    refine ⟨((hS.crtSet _).setInst_add _ _ ?yr (by simp)).updateConflicts _ _ _ |>.mono_K ?hk,
      YO.append (YO.single trivial) (yo_sendAll trivial)⟩
    case yr =>
      refine YR.some hp rfl (fun lb hl => ?_)
      simp only [Option.some.injEq] at hl
      subst hl
      exact YL.set hp rfl (fun _ => by simp) (fun e he => by simp [lbDefault] at he)
    case hk =>
      intro y hy
      rcases hy with hy | ⟨o, ho, c, hc⟩
      · exact Or.inl hy
      · right
        rcases List.mem_append.mp ho with ho | ho
        · simp only [List.mem_singleton] at ho; subst ho
          simp only [Out.regOf, Ev.regOf, Option.some.injEq, Prod.mk.injEq] at hc
          exact hc.1.symm
        · rw [nr_sendAll _ _ o ho] at hc; cases hc

end Blocks

/-! ## The system invariant -/

section Mono

variable {Q Q' : InstId → List C → Prop}

theorem YL.mono (hQ : ∀ x c, Q x c → Q' x c) {x : InstId} {rc : Option (List C)} {lb : LbRec C}
    (h : YL Q x rc lb) : YL Q' x rc lb :=
  ⟨fun c hc => hQ _ _ (h.1 c hc), h.2.1, h.2.2.1, fun e he hs => hQ _ _ (h.2.2.2 e he hs)⟩

theorem YSt.mono (hQ : ∀ x c, Q x c → Q' x c) {K K' : InstId → Prop} (hK : ∀ y, K' y → K y)
    {σ : RState C} (h : YSt Q K σ) : YSt Q' K' σ := by
  refine ⟨fun x r hr => ?_, fun y hy => h.2 y (hK y hy)⟩
  have hY := h.1 x r hr
  exact ⟨fun c hc => hQ _ _ (hY.1 c hc), hY.2.1, hY.2.2.1, fun lb hl => (hY.2.2.2 lb hl).mono hQ⟩

theorem YRep.mono (hQ : ∀ x c, Q x c → Q' x c) {e : PrepareReply C} (h : YRep Q e) : YRep Q' e :=
  fun hs => hQ _ _ (h hs)

theorem YEv.mono (hQ : ∀ x c, Q x c → Q' x c) {e : Ev C} (h : YEv Q e) : YEv Q' e := by
  cases e with
  | accepted => exact hQ _ _ h
  | committed => exact hQ _ _ h
  | selfReply e => exact YRep.mono hQ h
  | _ => trivial

theorem YMsg.mono (hQ : ∀ x c, Q x c → Q' x c) {m : Msg C} (h : YMsg Q m) : YMsg Q' m := by
  cases m with
  | accept => exact hQ _ _ h
  | commit => exact hQ _ _ h
  | prepareReply e => exact YRep.mono hQ h
  | _ => trivial

end Mono

/-- The instances replica `i` pre-accepted or validated. -/
def KOf (S : Sys C) (i : Nat) (x : InstId) : Prop := ∃ e c, (i, e) ∈ S.evs ∧ e.regOf = some (x, c)

/-- **`keepsPayload`'s and A-payload's invariant.** -/
structure PayInv (S : Sys C) : Prop where
  st : ∀ i, YSt (Pay S) (KOf S i) (S.rs i)
  ev : ∀ p e, (p, e) ∈ S.evs → YEv (Pay S) e
  msg : ∀ fr to m, (fr, to, m) ∈ S.sent → YMsg (Pay S) m

theorem pay_mono {S S' : Sys C} (he : ∀ a ∈ S.evs, a ∈ S'.evs) :
    ∀ x c, Pay S x c → Pay S' x c := by
  intro x c h
  rcases h with h | ⟨s, d, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨s, d, ownInit_mono he x c s d h⟩

theorem pay_noop (S : Sys C) : ∀ y, Pay S y noop := fun _ => Or.inl rfl

theorem PayInv.apply {S : Sys C} (hI : PayInv S) (i : Nat) {p : RState C × List (Out C)}
    (hk : YK (Pay (S.apply i p.1 p.2)) (KOf S i) p) : PayInv (S.apply i p.1 p.2) := by
  have hmo := pay_mono (S := S) (S' := S.apply i p.1 p.2)
    (fun a h => by rcases a with ⟨q, e⟩; exact mem_apply_evs.mpr (Or.inl h))
  refine ⟨fun j => ?_, fun q e he => ?_, fun fr to m hm => ?_⟩
  · rw [show (S.apply i p.1 p.2).rs j = if j = i then p.1 else S.rs j from apply_rs_eq j]
    split
    · rename_i hji
      subst hji
      refine hk.1.mono_K (fun y ⟨e, c, he, hc⟩ => ?_)
      rcases mem_apply_evs.mp he with he0 | ⟨-, ho⟩
      · exact Or.inl ⟨e, c, he0, hc⟩
      · exact Or.inr ⟨.ev e, ho, c, hc⟩
    · rename_i hji
      refine (hI.st j).mono hmo (fun y ⟨e, c, he, hc⟩ => ?_)
      rcases mem_apply_evs.mp he with he0 | ⟨hj, -⟩
      · exact ⟨e, c, he0, hc⟩
      · exact absurd hj hji
  · rcases mem_apply_evs.mp he with he0 | ⟨rfl, ho⟩
    · exact (hI.ev q e he0).mono hmo
    · exact hk.2 _ ho
  · rcases mem_apply_sent.mp hm with hm0 | ⟨rfl, ho⟩
    · exact (hI.msg fr to m hm0).mono hmo
    · exact hk.2 _ ho

theorem ownInit_pay {S : Sys C} {x : InstId} {c : List C} {s : Int} {d : List Int}
    (h : OwnInit S x c s d) : Pay S x c := Or.inr ⟨s, d, h⟩

theorem payInv_step {S S' : Sys C} (hN : NamesInv S) (hB : BallotInv S) (hI0 : InitInv S)
    (hI : PayInv S) (hs : Step S S') : PayInv S' := by
  have hG : Grows S S' := hs.grows
  have hmo : ∀ x c, Pay S x c → Pay S' x c := pay_mono (fun a h => hG.evs.subset h)
  have hmo0 : ∀ x c s d, OwnInit S x c s d → OwnInit S' x c s d :=
    ownInit_mono (fun a h => hG.evs.subset h)
  cases hs with
  | propose i alive props hi _ _ =>
    refine hI.apply i (hPropose_y ((hI.st i).mono hmo (fun _ h => h)) alive props ?_)
    intro x b c s d v ho
    obtain ⟨hx, hb⟩ := hPropose_pa (S.rs i) alive props x b c s d v ho
    rw [hN.id i] at hx hb
    refine ownInit_pay (s := s) (d := d) ⟨v, ?_⟩
    rw [hx, ← hb]
    exact mem_apply_evs.mpr (Or.inr ⟨rfl, ho⟩)
  | deliver fr to alive m rest _ hnet =>
    have hmem : (fr, to, m) ∈ S.sent := hB.net fr to m (by rw [hnet]; exact List.mem_cons_self ..)
    have hI1 : PayInv ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C) :=
      ⟨hI.st, hI.ev, hI.msg⟩
    refine hI1.apply to ?_
    have hR := (hI.st to).mono hmo (fun _ h => h)
    have hM := (hI.msg fr to m hmem).mono hmo
    have hM0 := (hI0.msg fr to m hmem).mono hmo0
    show YK _ _ (hMsg (S.rs to) alive m)
    cases m with
    | prepare pm => exact YB.yk (hPrepare_y hR pm) (hPrepare_nr _ pm)
    | prepareReply pm => exact hPrepareReply_y hR (pay_noop _) alive pm hM
    | preAccept pm => exact hPreAccept_y hR pm (ownInit_pay hM0)
    | preAcceptReply pm =>
      exact YB.yk (hPreAcceptReply_y hR (pay_noop _) alive pm) (hPreAcceptReply_nr _ alive pm)
    | accept am => exact YB.yk (hAccept_y hR am hM) (hAccept_nr _ am)
    | acceptReply am =>
      exact YB.yk (hAcceptReply_y hR (pay_noop _) alive am) (hAcceptReply_nr _ alive am)
    | commit am => exact YB.yk (hCommit_y hR (pay_noop _) alive am hM) (hCommit_nr _ alive am)
    | validate am => exact hValidate_y hR am (ownInit_pay hM0)
    | validateOK vm => exact YB.yk (hValidateOK_y hR (pay_noop _) alive vm) (hValidateOK_nr _ alive vm)
    | waiting w => exact YB.yk (hWaiting_y hR (pay_noop _) alive w) (hWaiting_nr _ alive w)
  | lose fr to m rest hnet => exact ⟨hI.st, hI.ev, hI.msg⟩
  | recover i alive x _ _ _ =>
    exact hI.apply i (YB.yk (hRecover_y ((hI.st i).mono hmo (fun _ h => h)) alive x)
      (hRecover_nr _ alive x))
  | beLeader i _ =>
    refine ⟨fun j => ?_, hI.ev, hI.msg⟩
    by_cases h : j = i
    · subst h; exact (hI.st j).of_inst (by simp)
    · exact (hI.st j).of_inst (by simp [upd_other _ _ _ _ h])

theorem payInv_init (t : Bool) : PayInv (Sys.init (C := C) t) :=
  ⟨fun i => ⟨fun x r h => by simp [Sys.init, RState.init] at h,
    fun x ⟨e, c, h, _⟩ => by simp [Sys.init] at h⟩,
   fun p e h => by simp [Sys.init] at h, fun fr to m h => by simp [Sys.init] at h⟩

theorem payInv_reachable : ∀ S : Sys C, Reachable S → PayInv S :=
  reachable_induction _ payInv_init (fun S _ hR hI hs =>
    payInv_step (namesInv_reachable S hR) (ballotInv_reachable S hR) (initInv_reachable S hR) hI hs)

/-! ## The results -/

/-- Two owner's initial payloads of `x` are one. -/
theorem ownInit_unique (S : Sys C) (hR : Reachable S) {x : InstId} {c c' : List C} {s s' : Int}
    {d d' : List Int} (h : OwnInit S x c s d) (h' : OwnInit S x c' s' d') : c = c' := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨v', hv'⟩ := h'
  exact (initUnique_reachable S hR x.q x.q x c c' s s' d d' (Or.inl ⟨v, x.q, hv⟩)
    (Or.inl ⟨v', x.q, hv'⟩)).1

/-- **A-payload** in `Pay`'s form: every Accept and Commit, sent or the replica's own, carries a
Nop or `x`'s owner's initial payload. -/
theorem pay_reachable (S : Sys C) (hR : Reachable S) (x : InstId) (b : Int) (v : Val C)
    (h : acceptIssued S x b v ∨ commitIssued S x b v) : Pay S x v.cmds := by
  have hP := payInv_reachable S hR
  rcases h with (⟨l, fr, to, hm⟩ | ⟨p, he⟩) | (⟨l, fr, to, hm⟩ | ⟨p, he⟩)
  · exact hP.msg _ _ _ hm
  · exact hP.ev _ _ he
  · exact hP.msg _ _ _ hm
  · exact hP.ev _ _ he

/-- **A-payload** (§11.2): an accepted or committed value is a Nop or carries a payload some replica
pre-accepted or validated. -/
theorem payload_reachable (S : Sys C) (hR : Reachable S) (x : InstId) (b : Int) (v : Val C)
    (h : acceptIssued S x b v ∨ commitIssued S x b v) :
    v.cmds = noop ∨ ∃ p s d, (∃ v', preAcc S p x v.cmds s d v') ∨ validatedBy S p x v.cmds s d := by
  rcases pay_reachable S hR x b v h with h | ⟨s, d, v', hv⟩
  · exact Or.inl h
  · exact Or.inr ⟨x.q, s, d, Or.inl ⟨v', x.q, hv⟩⟩

/-- **`keepsPayload`** (Inv. 6, an `Inv` conjunct) holds of every reachable system. -/
theorem keepsPayload_reachable (S : Sys C) (hR : Reachable S) : keepsPayload S := by
  intro p x c s d h
  have hP := payInv_reachable S hR
  have hown := ownInit_of S hR h
  have hK : KOf S p x := by
    rcases h with ⟨v, b, he⟩ | ⟨b, inv, he⟩
    · exact ⟨_, c, he, rfl⟩
    · exact ⟨_, c, he, rfl⟩
  obtain ⟨r, hr, hic⟩ := (hP.st p).2 x hK
  have hY := (hP.st p).1 x r hr
  obtain ⟨c', hc'⟩ := opt_some_of_ne (hY.2.2.1 hic)
  refine ⟨r, hr, ?_⟩
  rcases hY.1 c' hc' with hnoop | ⟨s', d', hoi⟩
  · by_cases hpa : isPreAccepted r.status = true
    · obtain ⟨c'', d'', h1, -, -, h4⟩ := (initInv_reachable S hR).st p x r hr hpa
      left
      rw [h1, ownInit_unique S hR h4 hown]
    · right
      exact ⟨by rw [hc', hnoop], by simpa using hpa⟩
  · left
    rw [hc', ownInit_unique S hR hoi hown]

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
