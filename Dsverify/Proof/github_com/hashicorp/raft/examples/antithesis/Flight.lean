/-
Lean-first (no Rocq counterpart).

# #68 H2b: the reply freeze, the client's side (helper ha, 2026-12-01; design (d) of
`notes/hraft-antithesis-h2-refinement.md` §11)

The deployment's per-request hooks over the σ link's flight state (`Proto/Link.lean`'s `srvSlot`):

* `antChan ac i m γc` (raft's `chan`): the exclusive pending fragment of the flight map, with the report protocol's
  invariant; `antDone γ i m γc ok rt` (raft's `done`): the persistent record of the answer `(m, ok, rt, im)`, with the
  freshness over the image `im` (`respFreshImg`);
* **raft's response law** (`ant_respLaw`, rows C1-C5, D1-D4): at raft's `Respond` the client checks that no deposit is in
  the slot (C4: a deposit's quarter is of the tied record, raft's half is at `none`), records the answer at the image
  (`im` is the client's `M i`: the two quarters agree), parks raft's half; the wand, at the send, takes the stage's
  fragment back (the answer's, D3), returns the half and keeps the producer's token ("home");
* **a writer's flush** (`ant_flushDep`, rows E1-E6, F1-F3, G1-G4, H1-H2): `flushArg tc (antWb γ i g)` from the window's
  second quarter of the tied record: at the idle cell, or the open flight pending, the quarter is deposited; answered, the
  parked half refutes it (E3); sent "home", the producer's token goes out with the stage's fragment (the first wand gives
  both back, F1-F3), and the deposit waits for the flight's end (the second wand, lent `cellR none`); sent "out", the
  three halves of the cell refute it (E6).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerInv

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftAnt

open Iris Iris.BI HraftCheck HraftSim HraftCollect HraftTrace
open github_com.hashicorp.raft github_com.hashicorp.raft.proto
open github_com.hashicorp.raft.gprot (GNames Img imgQ gprotN)

/-! ## Pure: the slot's invariant across the flight's steps -/

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- An entry's stage moved, the other entries, the records, the cell and the deposits unchanged. -/
theorem slotOk_set {m : Img} {a : ArmV} {Md : GMap Nat GName} {kc : Nat} {F : GMap SpscNames (NetMsg × FSt)}
    {FD : GMap SpscNames (NetMsg × Bool × Nat × Img)} {E : GMap SpscNames Ent} {o : Option SpscNames}
    (h : SlotOk m a Md kc F FD E o) (k : SpscNames) (e e' : Ent) (he : E.lookup k = some e) (hm : e'.m = e.m)
    (hcl : e'.cl = e.cl) (hpe : e.st ≠ .pend) (hpe' : e'.st ≠ .pend)
    (hout : e'.out = true → e'.st = .sent ∧ e'.cl = false) :
    SlotOk m a Md kc (F.insert k (e'.m, e'.st)) FD (E.insert k e') o := by
  refine ⟨h.kc, h.arm, ?_, ?_, ?_, ?_, ?_, ?_, h.frz⟩
  · intro j
    by_cases hj : k = j
    · subst hj; rw [GMap.lookup_insert, GMap.lookup_insert]; rfl
    · rw [GMap.lookup_insert_ne _ _ hj, GMap.lookup_insert_ne _ _ hj]; exact h.fl j
  · intro j x hx
    obtain ⟨e0, he0, h1, h2⟩ := h.fdm j x hx
    by_cases hj : k = j
    · subst hj; rw [he] at he0; cases he0; exact ⟨e', GMap.lookup_insert _ _ _, hm.trans h1, hpe'⟩
    · exact ⟨e0, by rw [GMap.lookup_insert_ne _ _ hj]; exact he0, h1, h2⟩
  · intro j e0 he0 hp
    by_cases hj : k = j
    · subst hj; exact h.fdn k e he hpe
    · rw [GMap.lookup_insert_ne _ _ hj] at he0; exact h.fdn j e0 he0 hp
  · intro j e0 he0
    by_cases hj : k = j
    · subst hj; rw [GMap.lookup_insert] at he0; cases he0; rw [hcl]; exact h.opn k e he
    · rw [GMap.lookup_insert_ne _ _ hj] at he0; exact h.opn j e0 he0
  · intro j hj'
    by_cases hj : k = j
    · subst hj; rw [GMap.lookup_insert]; simp
    · rw [GMap.lookup_insert_ne _ _ hj]; exact h.cell j hj'
  · intro j e0 he0 ho
    by_cases hj : k = j
    · subst hj; rw [GMap.lookup_insert] at he0; cases he0; exact hout ho
    · rw [GMap.lookup_insert_ne _ _ hj] at he0; exact h.out j e0 he0 ho

/-- A pending entry answered (`respLaw`): its record `x` made, no deposit in the slot, the image the answer's if open. -/
theorem slotOk_ans {m : Img} {a : ArmV} {Md : GMap Nat GName} {kc : Nat} {F : GMap SpscNames (NetMsg × FSt)}
    {FD : GMap SpscNames (NetMsg × Bool × Nat × Img)} {E : GMap SpscNames Ent} {o : Option SpscNames}
    (h : SlotOk m a Md kc F FD E o) (k : SpscNames) (e : Ent) (he : E.lookup k = some e) (hpe : e.st = .pend)
    (hmd : ∀ j, Md.lookup j = none) (x : NetMsg × Bool × Nat × Img) (hx : x.1 = e.m)
    (hfz : o = some k → Frz m x.2.2.2) :
    SlotOk m a Md kc (F.insert k (e.m, .ans)) (FD.insert k x) (E.insert k ⟨e.m, .ans, e.cl, false⟩) o := by
  refine ⟨h.kc, h.arm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : k = j
    · subst hj; rw [GMap.lookup_insert, GMap.lookup_insert]; rfl
    · rw [GMap.lookup_insert_ne _ _ hj, GMap.lookup_insert_ne _ _ hj]; exact h.fl j
  · intro j y hy
    by_cases hj : k = j
    · subst hj; rw [GMap.lookup_insert] at hy; cases hy
      exact ⟨_, GMap.lookup_insert _ _ _, hx.symm, by simp⟩
    · rw [GMap.lookup_insert_ne _ _ hj] at hy
      obtain ⟨e0, he0, h1, h2⟩ := h.fdm j y hy
      exact ⟨e0, by rw [GMap.lookup_insert_ne _ _ hj]; exact he0, h1, h2⟩
  · intro j e0 he0 hp
    by_cases hj : k = j
    · subst hj; rw [GMap.lookup_insert]; simp
    · rw [GMap.lookup_insert_ne _ _ hj] at he0 ⊢; exact h.fdn j e0 he0 hp
  · intro j e0 he0
    by_cases hj : k = j
    · subst hj; rw [GMap.lookup_insert] at he0; cases he0; exact h.opn k e he
    · rw [GMap.lookup_insert_ne _ _ hj] at he0; exact h.opn j e0 he0
  · intro j hj'
    by_cases hj : k = j
    · subst hj; rw [GMap.lookup_insert]; simp
    · rw [GMap.lookup_insert_ne _ _ hj]; exact h.cell j hj'
  · intro j e0 he0 ho
    by_cases hj : k = j
    · subst hj; rw [GMap.lookup_insert] at he0; cases he0; cases ho
    · rw [GMap.lookup_insert_ne _ _ hj] at he0; exact h.out j e0 he0 ho
  · intro j y ho hy
    by_cases hj : k = j
    · subst hj; rw [GMap.lookup_insert] at hy; cases hy; exact ⟨hfz ho, hmd⟩
    · rw [GMap.lookup_insert_ne _ _ hj] at hy; exact h.frz j y ho hy

/-- A deposit, no answered open flight. -/
theorem slotOk_dep {m : Img} {a : ArmV} {Md : GMap Nat GName} {kc : Nat} {F : GMap SpscNames (NetMsg × FSt)}
    {FD : GMap SpscNames (NetMsg × Bool × Nat × Img)} {E : GMap SpscNames Ent} {o : Option SpscNames}
    (h : SlotOk m a Md kc F FD E o) (g : GName) (hfz : ∀ k x, o = some k → FD.lookup k = some x → False) :
    SlotOk m a (Md.insert kc g) (kc + 1) F FD E o := by
  refine ⟨depM_kc Md kc g h.kc, ?_, h.fl, h.fdm, h.fdn, h.opn, h.cell, h.out, fun k x ho hx => (hfz k x ho hx).elim⟩
  intro w r v ha
  exact Or.inl ⟨kc, g, GMap.lookup_insert _ _ _⟩

/-- (helper he) The extras' invariants across an entry's stage moved within the answered ones (closed or not kept). -/
theorem slotXOk_set {f : Option NetMsg} {RP : GMap SpscNames RepV} {FD : GMap SpscNames (NetMsg × Bool × Nat × Img)}
    {E : GMap SpscNames Ent} {o : Option SpscNames} (h : FtOk f E o ∧ RpOk RP FD E) (k : SpscNames) (e e' : Ent)
    (he : E.lookup k = some e) (hcl : e'.cl = e.cl) (hpe : e.st ≠ .pend) (hpe' : e'.st ≠ .pend) :
    FtOk f (E.insert k e') o ∧ RpOk RP FD (E.insert k e') := by
  unfold RpOk at h ⊢
  obtain ⟨hf, h1, h2⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro mm hmm
    obtain ⟨j, e0, ho, he0, hs, hm⟩ := hf mm hmm
    have hj : k ≠ j := by rintro rfl; rw [he] at he0; cases he0; exact hpe hs
    exact ⟨j, e0, ho, by rw [GMap.lookup_insert_ne _ _ hj]; exact he0, hs, hm⟩
  · intro j x hx
    obtain ⟨e0, y, he0, hc, hy, hok⟩ := h1 j x hx
    by_cases hj : k = j
    · subst hj; rw [he] at he0; cases he0
      exact ⟨e', y, GMap.lookup_insert _ _ _, hcl.trans hc, hy, hok⟩
    · exact ⟨e0, y, by rw [GMap.lookup_insert_ne _ _ hj]; exact he0, hc, hy, hok⟩
  · intro j e0 he0 hc hp
    by_cases hj : k = j
    · subst hj; rw [GMap.lookup_insert] at he0; cases he0; exact h2 k e he (hcl ▸ hc) hpe
    · rw [GMap.lookup_insert_ne _ _ hj] at he0; exact h2 j e0 he0 hc hp

/-- (helper he) The extras' invariants at an open entry answered (`respLaw`: the flight token absorbed, the record
made). -/
theorem slotXOk_ans {RP : GMap SpscNames RepV} {FD : GMap SpscNames (NetMsg × Bool × Nat × Img)}
    {E : GMap SpscNames Ent} {o : Option SpscNames} (h : RpOk RP FD E) (k : SpscNames) (e e' : Ent)
    (he : E.lookup k = some e) (hc : e.cl = false) (hc' : e'.cl = false) (y : NetMsg × Bool × Nat × Img) :
    FtOk none (E.insert k e') o ∧ RpOk RP (FD.insert k y) (E.insert k e') := by
  unfold RpOk at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨(fun _ h => by cases h), ?_, ?_⟩
  · intro j x hx
    obtain ⟨e0, y0, he0, hc0, hy, hok⟩ := h1 j x hx
    have hj : k ≠ j := by rintro rfl; rw [he] at he0; cases he0; rw [hc] at hc0; cases hc0
    exact ⟨e0, y0, by rw [GMap.lookup_insert_ne _ _ hj]; exact he0, hc0,
      by rw [GMap.lookup_insert_ne _ _ hj]; exact hy, hok⟩
  · intro j e0 he0 hc0 hp
    by_cases hj : k = j
    · subst hj; rw [GMap.lookup_insert] at he0; cases he0; rw [hc'] at hc0; cases hc0
    · rw [GMap.lookup_insert_ne _ _ hj] at he0; exact h2 j e0 he0 hc0 hp

/-- An entry found by its stage's fragment. -/
theorem slot_entry {F : GMap SpscNames (NetMsg × FSt)} {E : GMap SpscNames Ent}
    (hfl : ∀ k, F.lookup k = (E.lookup k).map (fun e => (e.m, e.st))) (k : SpscNames) (mm : NetMsg) (s : FSt)
    (hF : F.lookup k = some (mm, s)) : ∃ e, E.lookup k = some e ∧ e.m = mm ∧ e.st = s := by
  have h := hfl k
  rw [hF] at h
  cases he : E.lookup k with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨e, rfl, h.1.symm, h.2.symm⟩

/-- (helper hj) The open entry's request across an entry's change that keeps its request. -/
theorem openMsg_insert_same {E : GMap SpscNames Ent} {k : SpscNames} {e e' : Ent} (o : Option SpscNames)
    (he : E.lookup k = some e) (hm : e'.m = e.m) : openMsg (E.insert k e') o = openMsg E o := by
  cases o with
  | none => rfl
  | some j =>
    unfold openMsg
    by_cases hj : k = j
    · subst hj; simp only [Option.bind_some]; rw [GMap.lookup_insert, he]; simp [hm]
    · simp only [Option.bind_some]; rw [GMap.lookup_insert_ne _ _ hj]

/-- (helper hj) The open entry's request, read off the cell. -/
theorem openMsg_open {E : GMap SpscNames Ent} {k : SpscNames} {e : Ent} (he : E.lookup k = some e) :
    openMsg E (some k) = some e.m := by
  unfold openMsg; simp only [Option.bind_some]; rw [he]; rfl


end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-! ## The entries' bodies -/

theorem entB_pend (γ : AntNames) (i : SID) (k : SpscNames) (e : Ent) (h : e.st = .pend) (hc : e.cl = false) :
    entB (GF := GF) γ i k e ⊢ clB k e.cl := by
  rcases e with ⟨m, st, cl, ou⟩
  simp only at h hc
  subst h; subst hc
  simp only [entB, stB]
  iintro ⟨H, -⟩
  iexact H

/-- (helper he: D1/F1) A closed pending entry holds its pending fragment (an error answer gave it back). -/
theorem entB_pendClosed (γ : AntNames) (i : SID) (k : SpscNames) (e : Ent) (h : e.st = .pend) (hc : e.cl = true) :
    entB (GF := GF) γ i k e ⊢ k ↪[γ.fl i] (e.m, FSt.pend) ∗ iprop(True) := by
  rcases e with ⟨m, st, cl, ou⟩
  simp only at h hc
  subst h; subst hc
  simp only [entB, stB]
  iintro ⟨-, H⟩
  iframe H

theorem entB_ans (γ : AntNames) (i : SID) (k : SpscNames) (e : Ent) (h : e.st = .ans) :
    entB (GF := GF) γ i k e ⊢ clB k e.cl ∗ parked γ i := by
  rcases e with ⟨m, st, cl, ou⟩
  simp only at h
  subst h
  simp only [entB, stB]
  iintro H
  iexact H

theorem entB_mkAns (γ : AntNames) (i : SID) (k : SpscNames) (m : NetMsg) (cl : Bool) :
    clB (GF := GF) k cl ∗ parked γ i ⊢ entB γ i k ⟨m, .ans, cl, false⟩ := by
  simp only [entB, stB]
  iintro H
  iexact H

/-- A sent entry, open and home: the stage's fragment and the producer's token. -/
theorem entB_home (γ : AntNames) (i : SID) (k : SpscNames) (e : Ent) (h : e.st = .sent) (hc : e.cl = false)
    (ho : e.out = false) :
    entB (GF := GF) γ i k e ⊢ clB k e.cl ∗ k ↪[γ.fl i] (e.m, FSt.sent) ∗
      ∃ r : RPCResponse, spscProducer (V := RPCResponse) k [r] := by
  rcases e with ⟨m, st, cl, ou⟩
  simp only at h hc ho
  subst h; subst hc; subst ho
  simp only [entB, stB]
  iintro H
  iexact H

/-- A sent entry, open and out: the tracer's half of the cell. -/
theorem entB_out (γ : AntNames) (i : SID) (k : SpscNames) (e : Ent) (h : e.st = .sent) (hc : e.cl = false)
    (ho : e.out = true) :
    entB (GF := GF) γ i k e ⊢ clB k e.cl ∗ cellH γ i (some k) := by
  rcases e with ⟨m, st, cl, ou⟩
  simp only at h hc ho
  subst h; subst hc; subst ho
  simp only [entB, stB]
  iintro H
  iexact H

/-- A sent entry, home (or closed: the producer's token dropped). -/
theorem entB_mkHome (γ : AntNames) (i : SID) (k : SpscNames) (m : NetMsg) (cl : Bool) :
    clB (GF := GF) k cl ∗ k ↪[γ.fl i] (m, FSt.sent) ∗ (∃ r : RPCResponse, spscProducer (V := RPCResponse) k [r]) ⊢
      entB γ i k ⟨m, .sent, cl, false⟩ := by
  simp only [entB, stB]
  cases cl
  · iintro H; iexact H
  · iintro ⟨H1, H2, -⟩; iframe H1 H2

theorem entB_mkOut (γ : AntNames) (i : SID) (k : SpscNames) (m : NetMsg) (cl : Bool) (hc : cl = false) :
    clB (GF := GF) k cl ∗ cellH γ i (some k) ⊢ entB γ i k ⟨m, .sent, cl, true⟩ := by
  subst hc
  simp only [entB, stB]
  iintro H
  iexact H

/-- A sent entry holds its stage's fragment unless it is out. -/
theorem entB_sentFrag (γ : AntNames) (i : SID) (k : SpscNames) (e : Ent) (h : e.st = .sent)
    (ho : e.cl = true ∨ e.out = false) :
    entB (GF := GF) γ i k e ⊢ k ↪[γ.fl i] (e.m, FSt.sent) ∗ iprop(True) := by
  rcases e with ⟨m, st, cl, ou⟩
  simp only at h ho
  subst h
  rcases cl with _ | _ <;> rcases ou with _ | _
  · simp only [entB, stB]; iintro ⟨-, H, -⟩; iframe H
  · simp at ho
  · simp only [entB, stB]; iintro ⟨-, H⟩; iframe H
  · simp only [entB, stB]; iintro ⟨-, H⟩; iframe H

/-- (helper he) The slot's extras across an entry's stage moved within the answered ones. -/
theorem slotX_set (γ : AntNames) (i : SID) (FD : GMap SpscNames (NetMsg × Bool × Nat × Img)) (E : GMap SpscNames Ent)
    (o : Option SpscNames) (k : SpscNames) (e e' : Ent) (he : E.lookup k = some e) (hm : e'.m = e.m)
    (hcl : e'.cl = e.cl) (hpe : e.st ≠ .pend) (hpe' : e'.st ≠ .pend) (hst : e'.st = e.st) :
    slotX (GF := GF) γ i FD E o ⊢ slotX γ i FD ((E.delete k).insert k e') o := by
  unfold slotX
  iintro ⟨%f, %RP, H1, H2, H3, H4, H5, H6, %h⟩
  iexists f, RP
  rw [GMap.insert_delete, openMsg_insert_same o he hm, taOf_insert_same o he (by rw [hm, hst])]
  iframe H1 H2 H3 H4 H5 H6
  ipureintro
  exact slotXOk_set h k e e' he hcl hpe hpe'

/-- (#68 H2b, helper ia: §12.8.f T-2) The slot's extras across an entry's stage moved within the answered ones, with the
slot's half of the answered TimeoutNow out (the caller moves it with the role invariant's). -/
theorem slotX_setTa (γ : AntNames) (i : SID) (FD : GMap SpscNames (NetMsg × Bool × Nat × Img)) (E : GMap SpscNames Ent)
    (o : Option SpscNames) (k : SpscNames) (e e' : Ent) (he : E.lookup k = some e) (hm : e'.m = e.m)
    (hcl : e'.cl = e.cl) (hpe : e.st ≠ .pend) (hpe' : e'.st ≠ .pend) :
    slotX (GF := GF) γ i FD E o ⊢ taH γ i (taOf E o) ∗
      (taH γ i (taOf ((E.delete k).insert k e') o) -∗ slotX γ i FD ((E.delete k).insert k e') o) := by
  unfold slotX
  iintro ⟨%f, %RP, H1, H2, H3, H4, H5, H6, %h⟩
  iframe H6
  iintro H6
  iexists f, RP
  rw [GMap.insert_delete, openMsg_insert_same o he hm]
  iframe H1 H2 H3 H4 H5 H6
  ipureintro
  exact slotXOk_set h k e e' he hcl hpe hpe'

/-- (helper ia: T-2) **The answered TimeoutNow on `k`, sent**: `some (false, k)` becomes `some (true, k)`; any other
value is kept. -/
def sentOf (k : SpscNames) (t : Option (Bool × SpscNames)) : Option (Bool × SpscNames) :=
  if t = some (false, k) then some (true, k) else t

/-- (helper ia) `sentOf` at a TimeoutNow, nothing at another request. -/
def sentOfM (k : SpscNames) (m : NetMsg) (t : Option (Bool × SpscNames)) : Option (Bool × SpscNames) :=
  match m with
  | .tn _ => sentOf k t
  | _ => t

/-- (helper ia) The entry `k` sent from answered: the open entry's TimeoutNow stage moves by `sentOfM`. -/
theorem taOf_sent (E : GMap SpscNames Ent) (o : Option SpscNames) (k : SpscNames) (e : Ent) (cl : Bool)
    (he : E.lookup k = some e) (hst : e.st = .ans) :
    taOf ((E.delete k).insert k ⟨e.m, .sent, cl, false⟩) o = sentOfM k e.m (taOf E o) := by
  rw [GMap.insert_delete]
  rcases o with _ | k'
  · rcases hm : e.m with _ | _ | _ | c | _ <;> simp [taOf, sentOfM, sentOf]
  · by_cases hk : k = k'
    · subst hk
      simp only [taOf, GMap.lookup_insert, he, hst]
      rcases hm : e.m with _ | _ | _ | c | _ <;> simp [taOfM, sentOfM, sentOf]
    · simp only [taOf, GMap.lookup_insert_ne _ _ hk]
      have hne : ∀ b, taOf E (some k') ≠ some (b, k) := by
        intro b h
        simp only [taOf] at h
        cases hl : E.lookup k' with
        | none => rw [hl] at h; cases h
        | some e' =>
          rw [hl] at h
          rcases hm' : e'.m with _ | _ | _ | c | _ <;> rcases hs' : e'.st with _ | _ | _ <;>
            simp [taOfM, hm', hs'] at h <;> exact hk h.2.symm
      show taOf E (some k') = sentOfM k e.m (taOf E (some k'))
      rcases hm : e.m with _ | _ | _ | c | _ <;> simp only [sentOfM, sentOf]
      rw [if_neg (hne false)]

/-! ## The hooks -/

/-- (#68 H2b, helper ia: notes §12.8.f G2) **What a TimeoutNow's channel carries**: a sync window of the node closed before
its set (the deliverer's sync, `ant_syncLaw2`); nothing for another request. -/
def chX (γd : SID → RoleD) (i : SID) : NetMsg → IProp GF
  | .tn _ => synW2 (γd i)
  | _ => iprop(True)

instance chX_persistent γd i m : Persistent (chX (GF := GF) γd i m) := by
  cases m <;> (unfold chX; infer_instance)

/-- (helper ia: §12.8.f T-1, T-2) **The response law's continuation's token** at a TimeoutNow answered on `k`: its half of
the answered unsent TimeoutNow (`AntNames.xo`), given back at the send for raft's half of the TimeoutNow token. -/
def xoTk (γ : AntNames) (i : SID) (k : SpscNames) : NetMsg → IProp GF
  | .tn _ => ghostVar (γ.xo i) (1 : Qp).half (some k)
  | _ => iprop(True)

/-- **Raft's `chan`** (the deployment's): the flight map's exclusive pending fragment of the response channel `γc`, the
report protocol's invariant with it (raft's response law opens it); (#68 H2b, helper ia: §12.8.f G2) at a TimeoutNow,
`chX`: a sync window closed before the set. -/
def antChan (ac : AntCtx GF) (γd : SID → RoleD) (i : SID) (m : NetMsg) (γc : SpscNames) : IProp GF :=
  iprop(γc ↪[ac.γ.fl i] (m, FSt.pend) ∗ antInv ac ∗ chX γd i m)

/-- **Raft's `done`** (the deployment's, persistent): the record of the answer to `m` on `γc`, made at the image `im` it
is fresh over. -/
def antDone (γ : AntNames) (i : SID) (m : NetMsg) (γc : SpscNames) (ok : Bool) (rt : Nat) : IProp GF :=
  iprop(∃ im : Img, ⌜respFreshImg m ok rt im⌝ ∗ γc ↪[γ.fd i]□ (m, ok, rt, im))

instance antDone_persistent γ i m γc ok rt : Persistent (antDone (GF := GF) γ i m γc ok rt) := by
  unfold antDone; infer_instance

theorem antN_durN : (↑antN : CoPset) ⊆ ⊤ \ ↑durN := by
  unfold antN durN raftN; solve_ndisj

/-- (helper hx: X3) The response law's mask, which leaves out raft's `state` cell too. -/
theorem antN_durN_stateN : (↑antN : CoPset) ⊆ (⊤ \ ↑durN) \ ↑stateN := by
  unfold antN durN stateN raftN; solve_ndisj

/-- (#68 H2b, helper hx: §12.8.e row K1) **The deployment's `tie` hook**: the tie of raft's pending-write record, with
the node's role invariant (of some raft context: XR reads no raft name), which raft's response law opens at a
TimeoutNow (the law is a pure premise of `NewRaft`, so the hook is how it reaches the invariant). -/
def tieX (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : SID → GName) (γd : SID → RoleD) (i : SID) (g : GName) :
    IProp GF :=
  iprop(tieF γ i g ∗ ∃ rc' : RCtx GF, inv roleRN (roleSI γ γg γr (γo i) (γd i) rc' i))

instance tieX_persistent γ γg γr γo γd i g : Persistent (tieX (GF := GF) γ γg γr γo γd i g) := by
  unfold tieX tieF; infer_instance

theorem roleRN_resp : (↑roleRN : CoPset) ⊆ (⊤ \ ↑durN) \ ↑stateN := by
  unfold roleRN durN stateN raftN; solve_ndisj

theorem roleRN_respA : (↑roleRN : CoPset) ⊆ ((⊤ \ ↑durN) \ ↑stateN) \ ↑antN := by
  unfold roleRN durN stateN raftN antN; solve_ndisj

theorem roleRN_top : (↑roleRN : CoPset) ⊆ ⊤ \ ↑antN := by
  unfold roleRN antN; solve_ndisj

/-- (#68 H2b, helper hx: §12.8.d K1, row T-1) **The TimeoutNow token granted at the answer**: X3 lends the mirror at
`Candidate` and `ready` (nothing pending), so the role invariant's mirror is `Candidate`, nothing is pending, and a sync
in its window read `Candidate` (`PWin`); the token moves to `true` with XR. (#68 H2b, helper ia: §12.8.f T-1, G1, G2) Raft's
half of the token is parked in the role invariant until the send (`xoR`, the continuation's `xoTk`), and the answered
TimeoutNow on `k` recorded (`taH`, the slot's half given at `none`): a sync window closed before the set (the channel's
`chX`), so the role reported is the mirror's, `candidate` (`REq`). -/
theorem ant_tnGrant (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : SID → RoleD) (rc rc' : RCtx GF)
    (i : SID) (hel : ElAt rc i γ γg (γd i)) (m : NetMsg) (b : Bool) (k : SpscNames) (E : CoPset) (hE : ↑roleRN ⊆ E) :
    inv roleRN (roleSI γ γg γr γo (γd i) rc' i) ∗ tnArg rc.hk i m b ∗ chX γd i m ∗ taH γ i none ⊢
      |={E}=> tnArgR rc.hk i m ∗ taH γ i (taOfM k m .ans) ∗ xoTk γ i k m := by
  rcases m with _ | _ | _ | c | _
  all_goals simp only [tnArg, tnArgR, chX, taOfM, xoTk]
  all_goals try (iintro ⟨-, -, -, Hta⟩; imodintro; iframe Hta; done)
  all_goals try (iintro ⟨-, -, -, Hta⟩; imodintro; iframe Hta; isplitl <;> itrivial; done)
  rw [hel.tn b, hel.role, hel.ready]
  iintro ⟨#Hsi, ⟨Hb, Hm, Hrd⟩, #Hs2, Hta⟩
  unfold antRoleS antReadyS
  imod Hm with ⟨%hmv, Hm⟩
  imod Hrd with ⟨%T0, Hrd⟩
  imod inv_acc_timeless hE $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn, %pin, %pk, %lt, %kc, %M, %mm, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, Hc1,
    Hpv, Htn, %hM⟩
  icombine Hmi Hm gives %hmm
  obtain ⟨-, hmm⟩ := hmm
  subst hmm
  icombine Hp Hrd gives %hp
  obtain ⟨-, hp⟩ := hp
  simp only [Prod.mk.injEq] at hp
  obtain ⟨hp, -⟩ := hp
  subst hp
  have hpk : ∀ st f q, pk = some (st, f, q) → st = stCandidate := by
    intro st f q h
    have hw := hM.2.1.2.2.2 st f (by rw [h]; rfl)
    cases f
    · rcases hw.2 rfl with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact h1.symm
      · cases h2
    · obtain ⟨-, x, hx⟩ := hw.1 rfl
      cases hx
  -- (G2) a sync window closed: the role reported is the mirror's
  unfold synW2
  ihave %hsv := monoNatLbOwn_valid _ _ _ _ $$ Hsa Hs2
  have hsy : 2 ≤ sy := hsv.2
  have hr : r = candidate := by
    have := (hM.2.1.2.2.1 (by omega) (Or.inr hsy)).1 rfl
    rw [this]; exact roleNameV_stCandidate'
  -- (G1) nothing answered unsent (raft's half lent), then raft's half parked
  ihave ⟨Hb, %a, %fs, %fo, Ha, Hfs, Hfo, Hxo, Hxv, %hrel⟩ := tnPart_noXo γ i r stCandidate none pk sy b $$ [Hb Htn]
  · iframe
  unfold taH
  icombine Ha Hta gives %ha
  obtain ⟨-, ha⟩ := ha
  subst ha
  -- (#68 H2b, helper ib: §12.8.f K1, M-2) the token granted, with XQ and XV's answered disjunct
  imod xvP_on γ i _ b k r pk rfl hr hpk $$ [Hb Hxv] with ⟨Hb, Hxv⟩
  · iframe
  imod ghostVar_update_halves (some (false, k)) (γ.ta i) _ _ $$ Ha Hta with ⟨Ha, Hta⟩
  unfold xoB
  icases Hxo with ⟨Hx1, (%hx | Hx2)⟩
  · exact absurd rfl hx
  imod ghostVar_update_halves (some k) (γ.xo i) _ _ $$ Hx1 Hx2 with ⟨Hx1, Hx2⟩
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hc1 Hpv Ha Hfs Hfo Hx1 Hb Hxv] with -
  · unfold roleSI
    iexists r, opn, pin, pk, lt, kc, M, stCandidate, none, pt, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hc1 Hpv
    isplitl [Ha Hfs Hfo Hx1 Hb Hxv]
    · unfold tnPart xoB xoR taH
      iexists some (false, k), fs, fo, some k
      iframe Ha Hfs Hfo Hx1 Hb Hxv
      isplitr; · ileft; ipureintro; simp
      ipureintro; exact tnRel_grant k hrel rfl hr hsy hpk
    ipureintro; exact hM
  imodintro
  iframe Hta Hx2
  isplitl [Hm]
  · inext; iframe Hm; ipureintro; exact hmv
  inext; iexists T0; iexact Hrd

/-- (helper ia: §12.8.f T-2) **The answer sent** (on `k`): the continuation's token gives raft's half of the TimeoutNow
token back out of the role invariant, and the answered TimeoutNow (the slot's half at `t`) moves to sent if it is still
open (`sentOfM`; else its reply was reported first). -/
theorem ant_tnSendX (γ : AntNames) (γg : GNames) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc rc' : RCtx GF)
    (i : SID) (hel : ElAt rc i γ γg γd) (m : NetMsg) (k : SpscNames) (t : Option (Bool × SpscNames)) (E : CoPset)
    (hE : ↑roleRN ⊆ E) :
    inv roleRN (roleSI γ γg γr γo γd rc' i) ∗ xoTk γ i k m ∗ taH γ i t ⊢
      |={E}=> tnRet rc.hk i m ∗ taH γ i (sentOfM k m t) := by
  rcases m with _ | _ | _ | c | _
  all_goals simp only [xoTk, tnRet, sentOfM]
  all_goals try (iintro ⟨-, -, Hta⟩; imodintro; iframe Hta; done)
  all_goals try (iintro ⟨-, -, Hta⟩; imodintro; iframe Hta; itrivial; done)
  rw [hel.tn true]
  iintro ⟨#Hsi, Hk, Hta⟩
  imod inv_acc_timeless hE $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn, %pin, %pk, %lt, %kc, %M, %mm, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, Hc1,
    Hpv, Htn, %hM⟩
  unfold tnPart xoB taH
  icases Htn with ⟨%a, %fs, %fo, %xo, Ha, Hfs, Hfo, ⟨Hx1, Hxo⟩, Hb, Hxv, %hrel⟩
  icombine Hx1 Hk gives %hx
  obtain ⟨-, hx⟩ := hx
  subst hx
  unfold xoR
  imod ghostVar_update_halves (none : Option SpscNames) (γ.xo i) _ _ $$ Hx1 Hk with ⟨Hx1, Hk⟩
  icombine Ha Hta gives %ha
  obtain ⟨-, ha⟩ := ha
  subst ha
  by_cases hs : a = some (false, k)
  · subst hs
    imod ghostVar_update_halves (some (true, k)) (γ.ta i) _ _ $$ Ha Hta with ⟨Ha, Hta⟩
    -- (#68 H2b, helper ib) the token's part: the answer moved within its channel
    ihave Hxv := xvP_mono γ i (some (false, k)) (some (true, k)) r r mm mm pk pk
      (fun _ _ _ _ h => xvRel_a h (by simp) (fun b k' e => by
        simp only [Option.some.injEq, Prod.mk.injEq] at e; exact ⟨true, by rw [e.2]⟩)) $$ Hxv
    imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hc1 Hpv Ha Hfs Hfo Hx1 Hk Hxv] with -
    · unfold roleSI
      iexists r, opn, pin, pk, lt, kc, M, mm, p, pt, sy
      iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hc1 Hpv
      isplitl [Ha Hfs Hfo Hx1 Hk Hxv]
      · unfold tnPart xoB xoR taH
        iexists some (true, k), fs, fo, none
        iframe Ha Hfs Hfo Hx1 Hxv
        isplitl [Hk]; · iright; iexact Hk
        ipureintro; exact tnRel_sent k hrel
      ipureintro; exact hM
    imodintro
    iframe Hb
    simp only [sentOf, ite_true]
    iexact Hta
  · imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hc1 Hpv Ha Hfs Hfo Hx1 Hk Hxv] with -
    · unfold roleSI
      iexists r, opn, pin, pk, lt, kc, M, mm, p, pt, sy
      iframe Hr Ho HM Hw Hmi Hp Hsa Hsr Hc1 Hpv
      isplitl [Ha Hfs Hfo Hx1 Hk Hxv]
      · unfold tnPart xoB xoR taH
        iexists a, fs, fo, none
        iframe Ha Hfs Hfo Hx1 Hxv
        isplitl [Hk]; · iright; iexact Hk
        ipureintro
        refine tnRel_sentEnded hrel (fun k' hk' => ?_)
        have := hrel.ax k' hk'
        simp only [Option.some.injEq] at this
        subst this
        exact hs hk'
      ipureintro; exact hM
    imodintro
    iframe Hb
    simp only [sentOf, hs, ite_false]
    iexact Hta

/-- (helper ha) **Raft's response law** (`core.respLaw`, rows C1-C5, D1-D4), at the deployment's hooks. -/
theorem ant_respLaw (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (rc : RCtx GF)
    (i : SID) (hi : i ∈ ac.ids) (γd : SID → RoleD) (hchan : rc.hk.net.chan = antChan ac γd) (hdone : rc.hk.net.done = fun j m γc ok rt => iprop(<pers> antDone ac.γ j m γc ok rt))
    (γr γo : SID → GName)
    (htie : rc.hk.net.tie = tieX ac.γ ac.γg γr γo γd) (hfl : rc.hk.net.flight = fun j m => ftH ac.γ j (some m))
    (hel : ElAt rc i ac.γ ac.γg (γd i)) :
    respLaw ac.γg rc i := by
  intro m ok rt A B im γc st b _ hfi
  rw [hchan, hdone, htie, hfl]
  unfold antChan tieX
  iintro ⟨⟨#Htie, %rc', #Hsi⟩, Hft, ⟨Hfr, #Hinv, #Hcx⟩, HL, HS, Hq, Hpw, Hro, Htn⟩
  imod ant_slotAcc ac γa hlk ((⊤ \ ↑durN) \ ↑stateN) antN_durN_stateN i hi $$ Hinv with ⟨%m0, Hq0, Hsl, Hcl⟩
  unfold imgQ
  icombine Hq0 Hq gives %hq
  have hm0 : m0 = im := hq.2
  subst hm0
  iunfold srvSlot at Hsl
  icases Hsl with ⟨%a, %Md, %kc, %F, %FD, %EE, %o, Ha, Hdep, HMd, Hmd, HF, HFD, Hc, Hfrt, HE, Hx, %hok⟩
  iunfold slotX at Hx
  icases Hx with ⟨%f, %RP, Hf, -, Hrp, Hrpm, Hvo, Hta, %hx⟩
  unfold ftH
  ihave %hf := ghostVar_agree _ _ _ _ _ $$ Hf Hft
  subst hf
  icombine HF Hfr gives %hF
  obtain ⟨e, he, hem, hes⟩ := slot_entry hok.fl γc m .pend hF
  subst hem
  -- (helper he: D1, §11 C2) the answered entry is open: a closed pending entry holds its fragment
  by_cases hecl : e.cl = true
  · ihave ⟨Hk, -⟩ := (BigSepM.bigSepM_lookup_acc (Φ := fun k e => entB (GF := GF) ac.γ i k e)
      ((gmap_get?_eq EE γc).trans he)).1 $$ HE
    ihave ⟨Hf2, -⟩ := entB_pendClosed ac.γ i γc e hes hecl $$ Hk
    ihave %hv := ghostMapElem_valid_2 _ _ _ _ _ _ $$ Hfr Hf2
    exfalso
    have := DFrac.valid_op_own hv.1
    simp at this
  have hecl' : e.cl = false := by cases h : e.cl <;> simp_all
  have ho : o = some γc := (hok.opn γc e he).1 hecl'
  -- (#68 H2b, helper hx: §12.8.d K1; helper ia: §12.8.f T-1) at a TimeoutNow, the token granted (X3's mirror and
  -- `ready`, the role invariant), raft's half parked and the answer recorded (the slot's half of `taH`)
  ihave Hta : taH ac.γ i none $$ [Hta]
  · rw [ho, taOf_open he, hes, taOfM_pend]; iexact Hta
  imod ant_tnGrant ac.γ ac.γg γr (γo i) γd rc rc' i hel _ b γc _ roleRN_respA $$ [Hsi Htn Hcx Hta] with ⟨Htn, Hta, Hxo⟩
  · iframe Hsi Htn Hcx Hta
  -- (D1) the flight token absorbed: both halves at `none`
  imod ghostVar_update_halves (none : Option NetMsg) (ac.γ.ft i) _ _ $$ Hf Hft with ⟨Hf, Hft⟩
  -- (C4) no deposit: a deposit's quarter is of the tied record, raft's half at `none`
  by_cases hD : ∃ j g, Md.lookup j = some g
  · obtain ⟨j, g, hj⟩ := hD
    ihave ⟨Hj, -⟩ := (BigSepM.bigSepM_lookup_acc (Φ := fun (_ : Nat) (g : GName) => depE (GF := GF) ac.γ i g)
      ((gmap_get?_eq Md j).trans hj)).1 $$ Hmd
    unfold depE tieF
    icases Hj with ⟨%p, Hj, #Ht⟩
    ihave %hg := dghostVar_agree _ _ _ _ _ $$ Htie Ht
    simp only [Option.some.injEq] at hg
    subst hg
    icombine Hpw Hj gives %hc
    exact absurd hc.2 (by simp)
  have hmd : ∀ j, Md.lookup j = none := by
    intro j
    cases h : Md.lookup j with
    | none => rfl
    | some g => exact absurd ⟨j, g, h⟩ hD
  have hfd : FD.lookup γc = none := by
    cases h : FD.lookup γc with
    | none => rfl
    | some x =>
      obtain ⟨e0, he0, -, hp⟩ := hok.fdm γc x h
      rw [he] at he0; cases he0; exact absurd hes hp
  imod ghost_map_update (e.m, FSt.ans) $$ HF Hfr with ⟨HF, Hfr⟩
  imod ghost_map_insert_persist γc (e.m, ok, rt, m0) hfd $$ HFD with ⟨HFD, #Hdone⟩
  ihave ⟨Hk, HE⟩ := (BigSepM.bigSepM_delete (Φ := fun k e => entB (GF := GF) ac.γ i k e)
    ((gmap_get?_eq EE γc).trans he)).1 $$ HE
  ihave Hk := entB_pend ac.γ i γc e hes hecl' $$ Hk
  ihave Hk := entB_mkAns ac.γ i γc e.m e.cl $$ [Hk Hpw]
  · iframe Hk
    unfold parked
    iexists rc.dur.pw
    iframe Hpw Htie
  ihave HE := (BigSepM.bigSepM_insert (Φ := fun k e => entB (GF := GF) ac.γ i k e) (x := ⟨e.m, .ans, e.cl, false⟩)
    ((gmap_get?_eq _ γc).trans (GMap.lookup_delete EE γc))).2 $$ [Hk HE]
  · iframe Hk HE
  imod Hcl $$ Hq0 [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hf Hft Hrp Hrpm Hvo Hta] with -
  · unfold srvSlot
    iexists a, Md, kc, F.insert γc (e.m, FSt.ans), FD.insert γc (e.m, ok, rt, m0), (EE.delete γc).insert γc ⟨e.m, .ans, e.cl, false⟩, o
    iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE
    isplitl [Hf Hft Hrp Hrpm Hvo Hta]
    · unfold slotX
      iexists none, RP
      unfold ftB ftH
      rw [GMap.insert_delete, openMsg_insert_same (e' := ⟨e.m, .ans, e.cl, false⟩) o he rfl, ho,
        taOf_open (GMap.lookup_insert EE γc (⟨e.m, .ans, e.cl, false⟩ : Ent))]
      iframe Hf Hft Hrp Hrpm Hvo Hta
      ipureintro
      exact slotXOk_ans hx.2 γc e ⟨e.m, .ans, e.cl, false⟩ he hecl' hecl' _
    ipureintro
    rw [GMap.insert_delete]
    exact slotOk_ans hok γc e he hes hmd (e.m, ok, rt, m0) rfl (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
  imodintro
  isplitr
  · -- (helper hc: FC1) raft's `done` is the persistent part of the record
    iapply (antDone_persistent (GF := GF) _ _ _ _ _ _).persistent
    unfold antDone
    iexists m0
    isplitr; · ipureintro; exact hfi
    iexact Hdone
  iframe HL HS Hq
  iframe Htn
  -- (D1-D4) at the send: the stage's fragment back, the half returned, the producer's token kept;
  -- (helper hk: X2) the role's quarter, parked until the send, back
  iintro %r Hpr
  imod ant_slotAcc ac γa hlk ⊤ (by simp) i hi $$ Hinv with ⟨%m1, Hq1, Hsl, Hcl⟩
  iunfold srvSlot at Hsl
  icases Hsl with ⟨%a2, %Md2, %kc2, %F2, %FD2, %EE2, %o2, Ha, Hdep, HMd, Hmd, HF, HFD, Hc, Hfrt, HE, Hx, %hok2⟩
  icombine HF Hfr gives %hF2
  obtain ⟨e2, he2, hem2, hes2⟩ := slot_entry hok2.fl γc e.m .ans hF2
  ihave ⟨Hk, HE⟩ := (BigSepM.bigSepM_delete (Φ := fun k e => entB (GF := GF) ac.γ i k e)
    ((gmap_get?_eq EE2 γc).trans he2)).1 $$ HE
  ihave ⟨Hk, Hpk⟩ := entB_ans ac.γ i γc e2 hes2 $$ Hk
  unfold parked tieF
  icases Hpk with ⟨%g, Hpw, #Ht⟩
  ihave %hg := dghostVar_agree _ _ _ _ _ $$ Htie Ht
  simp only [Option.some.injEq] at hg
  subst hg
  imod ghost_map_update (e.m, FSt.sent) $$ HF Hfr with ⟨HF, Hfr⟩
  ihave Hk := entB_mkHome ac.γ i γc e.m e2.cl $$ [Hk Hfr Hpr]
  · iframe Hk Hfr
    iexists r; iexact Hpr
  ihave HE := (BigSepM.bigSepM_insert (Φ := fun k e => entB (GF := GF) ac.γ i k e) (x := ⟨e.m, .sent, e2.cl, false⟩)
    ((gmap_get?_eq _ γc).trans (GMap.lookup_delete EE2 γc))).2 $$ [Hk HE]
  · iframe Hk HE
  -- (helper ia: §12.8.f T-2) raft's half of the TimeoutNow token back, the answered TimeoutNow sent
  ihave ⟨Hta, Hxk⟩ := slotX_setTa ac.γ i FD2 EE2 o2 γc e2 ⟨e.m, .sent, e2.cl, false⟩ he2 hem2.symm rfl
    (by rw [hes2]; simp) (by simp) $$ Hx
  imod ant_tnSendX ac.γ ac.γg γr (γo i) (γd i) rc rc' i hel e.m γc _ _ roleRN_top $$ [Hsi Hxo Hta] with ⟨Hret, Hta⟩
  · iframe Hsi Hxo Hta
  have hts := taOf_sent EE2 o2 γc e2 e2.cl he2 hes2
  rw [hem2] at hts
  ihave Hx := Hxk $$ [Hta]
  · rw [hts]; iexact Hta
  imod Hcl $$ Hq1 [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hx] with -
  · unfold srvSlot
    iexists a2, Md2, kc2, F2.insert γc (e.m, FSt.sent), FD2, (EE2.delete γc).insert γc ⟨e.m, .sent, e2.cl, false⟩, o2
    iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hx
    ipureintro
    rw [GMap.insert_delete]
    exact slotOk_set hok2 γc e2 ⟨e.m, .sent, e2.cl, false⟩ he2 hem2.symm rfl (by rw [hes2]; simp) (by simp)
      (fun h => by cases h)
  imodintro
  iframe Hpw Hro Hret

theorem cellH_agree (γ : AntNames) (i : SID) (o o' : Option SpscNames) :
    cellH (GF := GF) γ i o ∗ cellH γ i o' ⊢ ⌜o = o'⌝ ∗ cellH γ i o ∗ cellH γ i o' := by
  unfold cellH
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %h
  iframe H1 H2
  ipureintro; exact h.2

/-- (helper ha) **A deposit at the idle cell** (rows H1, G1: lent the null cell's token, no flight is open). -/
theorem ant_depIdle (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (i : SID)
    (hi : i ∈ ac.ids) (g : GName) (p : Pend) :
    antInv ac ∗ tieF ac.γ i g ∗ ghostVar g (1 : Qp).half.half (some p) ∗ cellH ac.γ i none ⊢
      |={⊤}=> cellH ac.γ i none ∗ antWb ac.γ i g := by
  iintro ⟨#Hinv, #Ht, Hq, Hcn⟩
  imod ant_slotAcc ac γa hlk ⊤ (by simp) i hi $$ Hinv with ⟨%m0, Hq0, Hsl, Hcl⟩
  iunfold srvSlot at Hsl
  icases Hsl with ⟨%a, %Md, %kc, %F, %FD, %EE, %o, Ha, Hdep, HMd, Hmd, HF, HFD, Hc, Hfrt, HE, Hx, %hok⟩
  ihave ⟨%ho, Hc, Hcn⟩ := cellH_agree ac.γ i o none $$ [Hc Hcn]
  · iframe Hc Hcn
  subst ho
  imod depM_deposit ac.γ i Md kc hok.kc g p (⊤ \ ↑antN) $$ [HMd Hmd Hq Ht] with ⟨HMd, Hmd, Hw⟩
  · iframe HMd Hmd Hq Ht
  imod Hcl $$ Hq0 [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hx] with -
  · unfold srvSlot
    iexists a, Md.insert kc g, kc + 1, F, FD, EE, none
    iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hx
    ipureintro; exact slotOk_dep hok g (fun k x h _ => by cases h)
  imodintro
  iframe Hcn Hw

/-- (helper ha) **A deposit at the open flight** (rows E2-E6, F1-F3): pending, deposited; answered, refuted (the parked
half); sent home, the producer's token out (with the stage's fragment, which the first wand needs back), the deposit at
the flight's end; sent out, refuted (three halves of the cell). -/
theorem ant_depFlight (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (i : SID)
    (hi : i ∈ ac.ids) (g : GName) (p : Pend) (γi : SpscNames) :
    antInv ac ∗ tieF ac.γ i g ∗ ghostVar g (1 : Qp).half.half (some p) ∗ cellH ac.γ i (some γi) ⊢
      |={⊤}=> (cellH ac.γ i (some γi) ∗ antWb ac.γ i g) ∨
        ∃ r : RPCResponse, spscProducer (V := RPCResponse) γi [r] ∗
          (spscProducer (V := RPCResponse) γi [r] ={⊤}=∗ cellH ac.γ i (some γi)) ∗
          (cellH ac.γ i none ={⊤}=∗ cellH ac.γ i none ∗ antWb ac.γ i g) := by
  iintro ⟨#Hinv, #Ht, Hq, Hcs⟩
  imod ant_slotAcc ac γa hlk ⊤ (by simp) i hi $$ Hinv with ⟨%m0, Hq0, Hsl, Hcl⟩
  iunfold srvSlot at Hsl
  icases Hsl with ⟨%a, %Md, %kc, %F, %FD, %EE, %o, Ha, Hdep, HMd, Hmd, HF, HFD, Hc, Hfrt, HE, Hx, %hok⟩
  ihave ⟨%ho, Hc, Hcs⟩ := cellH_agree ac.γ i o (some γi) $$ [Hc Hcs]
  · iframe Hc Hcs
  subst ho
  obtain ⟨e, he⟩ : ∃ e, EE.lookup γi = some e := by
    cases h : EE.lookup γi with
    | none => exact absurd h (hok.cell γi rfl)
    | some e => exact ⟨e, rfl⟩
  have hcl : e.cl = false := (hok.opn γi e he).2 rfl
  rcases hst : e.st with _ | _ | _
  · -- pending: deposited
    have hfz : ∀ k x, some γi = some k → FD.lookup k = some x → False := by
      intro k x hk hx
      cases hk
      obtain ⟨e0, he0, -, hp⟩ := hok.fdm γi x hx
      rw [he] at he0; cases he0; exact hp hst
    imod depM_deposit ac.γ i Md kc hok.kc g p (⊤ \ ↑antN) $$ [HMd Hmd Hq Ht] with ⟨HMd, Hmd, Hw⟩
    · iframe HMd Hmd Hq Ht
    imod Hcl $$ Hq0 [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hx] with -
    · unfold srvSlot
      iexists a, Md.insert kc g, kc + 1, F, FD, EE, some γi
      iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hx
      ipureintro; exact slotOk_dep hok g hfz
    imodintro
    ileft
    iframe Hcs Hw
  · -- answered: the parked half refutes the quarter (E3)
    ihave ⟨Hk, -⟩ := (BigSepM.bigSepM_lookup_acc (Φ := fun k e => entB (GF := GF) ac.γ i k e)
      ((gmap_get?_eq EE γi).trans he)).1 $$ HE
    ihave ⟨-, Hpk⟩ := entB_ans ac.γ i γi e hst $$ Hk
    unfold parked tieF
    icases Hpk with ⟨%g', Hpw, #Ht'⟩
    ihave %hg := dghostVar_agree _ _ _ _ _ $$ Ht Ht'
    simp only [Option.some.injEq] at hg
    subst hg
    icombine Hpw Hq gives %hc
    exact absurd hc.2 (by simp)
  · cases hou : e.out
    · -- sent home: the producer's token out
      ihave ⟨Hk, HE⟩ := (BigSepM.bigSepM_delete (Φ := fun k e => entB (GF := GF) ac.γ i k e)
        ((gmap_get?_eq EE γi).trans he)).1 $$ HE
      ihave ⟨Hk, Hfr, %r, Hpr⟩ := entB_home ac.γ i γi e hst hcl hou $$ Hk
      ihave Hk := entB_mkOut ac.γ i γi e.m e.cl hcl $$ [Hk Hcs]
      · iframe Hk Hcs
      ihave HE := (BigSepM.bigSepM_insert (Φ := fun k e => entB (GF := GF) ac.γ i k e) (x := ⟨e.m, .sent, e.cl, true⟩)
        ((gmap_get?_eq _ γi).trans (GMap.lookup_delete EE γi))).2 $$ [Hk HE]
      · iframe Hk HE
      ihave Hx := slotX_set ac.γ i FD EE (some γi) γi e ⟨e.m, .sent, e.cl, true⟩ he rfl rfl (by rw [hst]; simp) (by simp)
        (by rw [hst]) $$ Hx
      imod Hcl $$ Hq0 [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hx] with -
      · unfold srvSlot
        iexists a, Md, kc, F, FD, (EE.delete γi).insert γi ⟨e.m, .sent, e.cl, true⟩, some γi
        iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hx
        ipureintro
        have h1 := slotOk_set hok γi e ⟨e.m, .sent, e.cl, true⟩ he rfl rfl (by rw [hst]; simp) (by simp)
          (fun _ => ⟨rfl, hcl⟩)
        have h2 : F.insert γi (e.m, FSt.sent) = F := by
          apply GMap.insert_id
          rw [hok.fl γi, he]; simp [hst]
        rw [h2] at h1
        rw [GMap.insert_delete]
        exact h1
      imodintro
      iright
      iexists r
      iframe Hpr
      isplitl [Hfr]
      · -- (F1-F3) the token back: the entry was out (else two fragments)
        iintro Hpr'
        imod ant_slotAcc ac γa hlk ⊤ (by simp) i hi $$ Hinv with ⟨%m1, Hq1, Hsl, Hcl⟩
        iunfold srvSlot at Hsl
        icases Hsl with ⟨%a2, %Md2, %kc2, %F2, %FD2, %EE2, %o2, Ha, Hdep, HMd, Hmd, HF, HFD, Hc, Hfrt, HE, Hx, %hok2⟩
        icombine HF Hfr gives %hF2
        obtain ⟨e2, he2, hem2, hes2⟩ := slot_entry hok2.fl γi e.m .sent hF2
        by_cases hout2 : e2.cl = false ∧ e2.out = true
        · ihave ⟨Hk, HE⟩ := (BigSepM.bigSepM_delete (Φ := fun k e => entB (GF := GF) ac.γ i k e)
            ((gmap_get?_eq EE2 γi).trans he2)).1 $$ HE
          ihave ⟨Hk, Hch⟩ := entB_out ac.γ i γi e2 hes2 hout2.1 hout2.2 $$ Hk
          ihave Hk := entB_mkHome ac.γ i γi e.m e2.cl $$ [Hk Hfr Hpr']
          · iframe Hk Hfr
            iexists r; iexact Hpr'
          ihave HE := (BigSepM.bigSepM_insert (Φ := fun k e => entB (GF := GF) ac.γ i k e)
            (x := ⟨e.m, .sent, e2.cl, false⟩) ((gmap_get?_eq _ γi).trans (GMap.lookup_delete EE2 γi))).2 $$ [Hk HE]
          · iframe Hk HE
          ihave Hx := slotX_set ac.γ i FD2 EE2 o2 γi e2 ⟨e.m, .sent, e2.cl, false⟩ he2 hem2.symm rfl (by rw [hes2]; simp)
            (by simp) (by rw [hes2]) $$ Hx
          imod Hcl $$ Hq1 [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hx] with -
          · unfold srvSlot
            iexists a2, Md2, kc2, F2, FD2, (EE2.delete γi).insert γi ⟨e.m, .sent, e2.cl, false⟩, o2
            iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hx
            ipureintro
            have h1 := slotOk_set hok2 γi e2 ⟨e.m, .sent, e2.cl, false⟩ he2 hem2.symm rfl (by rw [hes2]; simp)
              (by simp) (fun h => by cases h)
            have h2 : F2.insert γi (e.m, FSt.sent) = F2 := GMap.insert_id _ _ _ hF2
            rw [h2] at h1
            rw [GMap.insert_delete]
            exact h1
          imodintro
          iexact Hch
        · have hfo : e2.cl = true ∨ e2.out = false := by
            cases hc2 : e2.cl <;> cases ho2 : e2.out <;> simp_all
          ihave ⟨Hk, -⟩ := (BigSepM.bigSepM_lookup_acc (Φ := fun k e => entB (GF := GF) ac.γ i k e)
            ((gmap_get?_eq EE2 γi).trans he2)).1 $$ HE
          ihave ⟨Hf2, -⟩ := entB_sentFrag ac.γ i γi e2 hes2 hfo $$ Hk
          ihave %hv := ghostMapElem_valid_2 _ _ _ _ _ _ $$ Hfr Hf2
          exfalso
          have := DFrac.valid_op_own hv.1
          simp at this
      · iintro Hcn
        iapply ant_depIdle ac γa hlk i hi g p
        iframe Hinv Ht Hq Hcn
    · -- sent out: the lent half, the slot's and the entry's
      ihave ⟨Hk, -⟩ := (BigSepM.bigSepM_lookup_acc (Φ := fun k e => entB (GF := GF) ac.γ i k e)
        ((gmap_get?_eq EE γi).trans he)).1 $$ HE
      ihave ⟨-, Hch⟩ := entB_out ac.γ i γi e hst hcl hou $$ Hk
      unfold cellH
      ihave Hf := ghostVar_three (ac.γ.cell i) _ _ _ $$ [Hc Hch Hcs]
      · iframe Hc Hch Hcs
      icases Hf with ⟨⟩

/-- (helper ha, design (b)) **A writer's flush** (`flushArg`'s client part, from the window's second quarter of the tied
record `g`): the deposit's receipt `antWb`. -/
theorem ant_flushDep (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (tc : TracerCtx GF)
    (i : SID) (hi : i ∈ ac.ids) (hcell : tc.cellR = cellH ac.γ i) (g : GName) (p : Pend) :
    antInv ac ∗ tieF ac.γ i g ∗ ghostVar g (1 : Qp).half.half (some p) ⊢ flushArg tc (antWb ac.γ i g) := by
  iintro ⟨#Hinv, #Ht, Hq⟩
  unfold flushArg flushSent
  rw [hcell]
  isplit
  · iintro %b Hb Hcn
    imod ant_depIdle ac γa hlk i hi g p $$ [Hq Hcn] with ⟨Hcn, Hw⟩
    · iframe Hinv Ht Hq Hcn
    imodintro
    iframe Hb Hcn Hw
  · iintro %γi Hcs
    iapply ant_depFlight ac γa hlk i hi g p γi
    iframe Hinv Ht Hq Hcs

/-- (#68 H2b, helper ia: §12.8.f T-6) **A flush at the idle cell**, for a flusher whose `P'` the role invariant gives at
an answered TimeoutNow not sent (`Φ`, at the slot's half of `taH`): the idle cell has none. -/
theorem ant_flushIdleTa (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (i : SID)
    (hi : i ∈ ac.ids) (P' : IProp GF) :
    antInv ac ∗ (∀ a, ⌜∀ k, a ≠ some (true, k)⌝ -∗ taH ac.γ i a ={⊤ \ ↑antN}=∗ taH ac.γ i a ∗ P') ∗
      cellH ac.γ i none ⊢ |={⊤}=> cellH ac.γ i none ∗ P' := by
  iintro ⟨#Hinv, HΦ, Hcn⟩
  imod ant_slotAcc ac γa hlk ⊤ (by simp) i hi $$ Hinv with ⟨%m0, Hq0, Hsl, Hcl⟩
  iunfold srvSlot at Hsl
  icases Hsl with ⟨%a, %Md, %kc, %F, %FD, %EE, %o, Ha, Hdep, HMd, Hmd, HF, HFD, Hc, Hfrt, HE, Hx, %hok⟩
  ihave ⟨%ho, Hc, Hcn⟩ := cellH_agree ac.γ i o none $$ [Hc Hcn]
  · iframe Hc Hcn
  subst ho
  iunfold slotX at Hx
  icases Hx with ⟨%f, %RP, Hf, Hfb, Hrp, Hrpm, Hvo, Hta, %hx⟩
  rw [taOf_none]
  imod HΦ $$ %none %(fun k h => by cases h) Hta with ⟨Hta, HP⟩
  imod Hcl $$ Hq0 [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hf Hfb Hrp Hrpm Hvo Hta] with -
  · unfold srvSlot
    iexists a, Md, kc, F, FD, EE, none
    iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE
    isplitl [Hf Hfb Hrp Hrpm Hvo Hta]
    · unfold slotX
      iexists f, RP
      rw [taOf_none]
      iframe Hf Hfb Hrp Hrpm Hvo Hta
      ipureintro; exact hx
    ipureintro; exact hok
  imodintro
  iframe Hcn HP

/-- (helper ia) **A sent answer's producer token back** to its entry (it was out with a flusher), the cell's half
back (helper ha's rows F1-F3, as in `ant_depFlight`). -/
theorem ant_sentBack (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (i : SID)
    (hi : i ∈ ac.ids) (γi : SpscNames) (m : NetMsg) (r : RPCResponse) :
    antInv ac ∗ γi ↪[ac.γ.fl i] (m, FSt.sent) ∗ spscProducer (V := RPCResponse) γi [r] ⊢
      |={⊤}=> cellH ac.γ i (some γi) := by
  iintro ⟨#Hinv, Hfr, Hpr'⟩
  imod ant_slotAcc ac γa hlk ⊤ (by simp) i hi $$ Hinv with ⟨%m1, Hq1, Hsl, Hcl⟩
  iunfold srvSlot at Hsl
  icases Hsl with ⟨%a2, %Md2, %kc2, %F2, %FD2, %EE2, %o2, Ha, Hdep, HMd, Hmd, HF, HFD, Hc, Hfrt, HE, Hx, %hok2⟩
  icombine HF Hfr gives %hF2
  obtain ⟨e2, he2, hem2, hes2⟩ := slot_entry hok2.fl γi m .sent hF2
  by_cases hout2 : e2.cl = false ∧ e2.out = true
  · ihave ⟨Hk, HE⟩ := (BigSepM.bigSepM_delete (Φ := fun k e => entB (GF := GF) ac.γ i k e)
      ((gmap_get?_eq EE2 γi).trans he2)).1 $$ HE
    ihave ⟨Hk, Hch⟩ := entB_out ac.γ i γi e2 hes2 hout2.1 hout2.2 $$ Hk
    ihave Hk := entB_mkHome ac.γ i γi m e2.cl $$ [Hk Hfr Hpr']
    · iframe Hk Hfr
      iexists r; iexact Hpr'
    ihave HE := (BigSepM.bigSepM_insert (Φ := fun k e => entB (GF := GF) ac.γ i k e)
      (x := ⟨m, .sent, e2.cl, false⟩) ((gmap_get?_eq _ γi).trans (GMap.lookup_delete EE2 γi))).2 $$ [Hk HE]
    · iframe Hk HE
    ihave Hx := slotX_set ac.γ i FD2 EE2 o2 γi e2 ⟨m, .sent, e2.cl, false⟩ he2 hem2.symm rfl (by rw [hes2]; simp)
      (by simp) (by rw [hes2]) $$ Hx
    imod Hcl $$ Hq1 [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hx] with -
    · unfold srvSlot
      iexists a2, Md2, kc2, F2, FD2, (EE2.delete γi).insert γi ⟨m, .sent, e2.cl, false⟩, o2
      iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hx
      ipureintro
      have h1 := slotOk_set hok2 γi e2 ⟨m, .sent, e2.cl, false⟩ he2 hem2.symm rfl (by rw [hes2]; simp)
        (by simp) (fun h => by cases h)
      have h2 : F2.insert γi (m, FSt.sent) = F2 := GMap.insert_id _ _ _ hF2
      rw [h2] at h1
      rw [GMap.insert_delete]
      exact h1
    imodintro
    iexact Hch
  · have hfo : e2.cl = true ∨ e2.out = false := by
      cases hc2 : e2.cl <;> cases ho2 : e2.out <;> simp_all
    ihave ⟨Hk, -⟩ := (BigSepM.bigSepM_lookup_acc (Φ := fun k e => entB (GF := GF) ac.γ i k e)
      ((gmap_get?_eq EE2 γi).trans he2)).1 $$ HE
    ihave ⟨Hf2, -⟩ := entB_sentFrag ac.γ i γi e2 hes2 hfo $$ Hk
    ihave %hv := ghostMapElem_valid_2 _ _ _ _ _ _ $$ Hfr Hf2
    exfalso
    have := DFrac.valid_op_own hv.1
    simp at this

/-- (#68 H2b, helper ia: §12.8.f T-6, T-6', T-6'', S-7) **A flush whose `P'` the role invariant gives** (`Φ`, at the
slot's half of the answered TimeoutNow, not sent): at the idle cell, or a flight pending or answered, `P'` at once; at a
sent answer (the stage `sent`, home), the producer's token out (the flusher reports the reply and ends the flight), then
`P'` at the idle cell; a sent answer out with another flusher is refuted (three halves of the cell). -/
theorem ant_flushTa (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (tc : TracerCtx GF)
    (i : SID) (hi : i ∈ ac.ids) (hcell : tc.cellR = cellH ac.γ i) (P' : IProp GF) :
    antInv ac ∗ (∀ a, ⌜∀ k, a ≠ some (true, k)⌝ -∗ taH ac.γ i a ={⊤ \ ↑antN}=∗ taH ac.γ i a ∗ P') ⊢
      flushArg tc P' := by
  iintro ⟨#Hinv, HΦ⟩
  unfold flushArg flushSent
  rw [hcell]
  isplit
  · iintro %b Hb Hcn
    imod ant_flushIdleTa ac γa hlk i hi P' $$ [HΦ Hcn] with ⟨Hcn, HP⟩
    · iframe Hinv HΦ Hcn
    imodintro
    iframe Hb Hcn HP
  · iintro %γi Hcs
    imod ant_slotAcc ac γa hlk ⊤ (by simp) i hi $$ Hinv with ⟨%m0, Hq0, Hsl, Hcl⟩
    iunfold srvSlot at Hsl
    icases Hsl with ⟨%a, %Md, %kc, %F, %FD, %EE, %o, Ha, Hdep, HMd, Hmd, HF, HFD, Hc, Hfrt, HE, Hx, %hok⟩
    ihave ⟨%ho, Hc, Hcs⟩ := cellH_agree ac.γ i o (some γi) $$ [Hc Hcs]
    · iframe Hc Hcs
    subst ho
    obtain ⟨e, he⟩ : ∃ e, EE.lookup γi = some e := by
      cases h : EE.lookup γi with
      | none => exact absurd h (hok.cell γi rfl)
      | some e => exact ⟨e, rfl⟩
    have hcl : e.cl = false := (hok.opn γi e he).2 rfl
    by_cases hst : e.st = .sent
    · cases hou : e.out
      · -- sent home: the producer's token out
        ihave ⟨Hk, HE⟩ := (BigSepM.bigSepM_delete (Φ := fun k e => entB (GF := GF) ac.γ i k e)
          ((gmap_get?_eq EE γi).trans he)).1 $$ HE
        ihave ⟨Hk, Hfr, %r, Hpr⟩ := entB_home ac.γ i γi e hst hcl hou $$ Hk
        ihave Hk := entB_mkOut ac.γ i γi e.m e.cl hcl $$ [Hk Hcs]
        · iframe Hk Hcs
        ihave HE := (BigSepM.bigSepM_insert (Φ := fun k e => entB (GF := GF) ac.γ i k e)
          (x := ⟨e.m, .sent, e.cl, true⟩) ((gmap_get?_eq _ γi).trans (GMap.lookup_delete EE γi))).2 $$ [Hk HE]
        · iframe Hk HE
        ihave Hx := slotX_set ac.γ i FD EE (some γi) γi e ⟨e.m, .sent, e.cl, true⟩ he rfl rfl (by rw [hst]; simp)
          (by simp) (by rw [hst]) $$ Hx
        imod Hcl $$ Hq0 [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hx] with -
        · unfold srvSlot
          iexists a, Md, kc, F, FD, (EE.delete γi).insert γi ⟨e.m, .sent, e.cl, true⟩, some γi
          iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hx
          ipureintro
          have h1 := slotOk_set hok γi e ⟨e.m, .sent, e.cl, true⟩ he rfl rfl (by rw [hst]; simp) (by simp)
            (fun _ => ⟨rfl, hcl⟩)
          have h2 : F.insert γi (e.m, FSt.sent) = F := by
            apply GMap.insert_id
            rw [hok.fl γi, he]; simp [hst]
          rw [h2] at h1
          rw [GMap.insert_delete]
          exact h1
        imodintro
        iright
        iexists r
        iframe Hpr
        isplitl [Hfr]
        · iintro Hpr'
          iapply ant_sentBack ac γa hlk i hi γi e.m r
          iframe Hinv Hfr Hpr'
        · iintro Hcn
          iapply ant_flushIdleTa ac γa hlk i hi P'
          iframe Hinv HΦ Hcn
      · -- sent out: the lent half, the slot's and the entry's
        ihave ⟨Hk, -⟩ := (BigSepM.bigSepM_lookup_acc (Φ := fun k e => entB (GF := GF) ac.γ i k e)
          ((gmap_get?_eq EE γi).trans he)).1 $$ HE
        ihave ⟨-, Hch⟩ := entB_out ac.γ i γi e hst hcl hou $$ Hk
        unfold cellH
        ihave Hf := ghostVar_three (ac.γ.cell i) _ _ _ $$ [Hc Hch Hcs]
        · iframe Hc Hch Hcs
        icases Hf with ⟨⟩
    · -- pending or answered: `P'` now
      iunfold slotX at Hx
      icases Hx with ⟨%f, %RP, Hf, Hfb, Hrp, Hrpm, Hvo, Hta, %hx⟩
      have hns : ∀ k, taOf EE (some γi) ≠ some (true, k) := by
        intro k h
        rw [taOf_open he] at h
        rcases hm : e.m with _ | _ | _ | c | _ <;> rcases hs : e.st with _ | _ | _ <;>
          simp [taOfM, hm, hs] at h hst
      imod HΦ $$ %(taOf EE (some γi)) %hns Hta with ⟨Hta, HP⟩
      imod Hcl $$ Hq0 [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hf Hfb Hrp Hrpm Hvo Hta] with -
      · unfold srvSlot
        iexists a, Md, kc, F, FD, EE, some γi
        iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE
        isplitl [Hf Hfb Hrp Hrpm Hvo Hta]
        · unfold slotX
          iexists f, RP
          iframe Hf Hfb Hrp Hrpm Hvo Hta
          ipureintro; exact hx
        ipureintro; exact hok
      imodintro
      ileft
      iframe Hcs HP

end defs

end HraftAnt
end EtcdGrove
end Perennial
