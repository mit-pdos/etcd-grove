/-
Lean-first (no Rocq counterpart).

# k8s-dist K10: the far model and lintest's, modulo lintest's pending writes

K10-0's §1 (`/shared/tmp/k10/DESIGN-K10-0.md`; `notes/k8s-dist-k10.md`). The store's history on the shared
cluster has two copies of `pMF`'s state: the far one (`kStateD`'s, stepped at each firing of the server's
update, `Serve`) and lintest's (stepped at each client's commit). A client whose write got no answer commits
lintest at once with an error (the write becomes pending there), while the server fires it later or never.
So the far state is not a subset of lintest's (K10-0 §1.1); it is one modulo lintest's pending writes `P`
whose far firing has not happened: every far configuration that does not wrap, with `P` appended to its
pending list (`liftP P`), is one of lintest's (`FRel P`).

Pure lemmas, no trusted text:

- L0: `liftP` commutes with the silent steps and with an operation's step (`SSilent.lift`, `SReach.lift`,
  `pstep_lift`); a silent run ending at a non-wrapping configuration starts at one (`SReach.noWrap_src`);
- L1 (`fpost_lift`, `FRel.fpost_both`, `FRel.pSeqF_step`, `FRel.pMF_step`): an operation both sides take keeps the
  relation, and lintest's step is defined when the far one is;
- L2 (`fpost_read_sub`, `FRel.read_far`): a non-write firing on the far side (a retry, or a read whose client
  already committed) keeps the relation, lintest unchanged;
- L3 (`fpost_land`, `FRel.land`): the far firing of one of lintest's pending writes takes it out of `P`;
- L4 (`FRel.commitW`, `FRel.commitR`, and their `pSeqF_step` forms): a client's commit with no answer (a
  write's error puts it in `P`; a read's step that keeps every configuration leaves `P`), lintest's step
  defined when some far configuration does not wrap.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.SharedPend
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.SharedHist

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open k8s_etcd3
open github_com.anishathalye.porcupine.Theory
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output)

section go
variable [GooseExts]

/-- A configuration with the writes `P` appended to its pending list. -/
def liftP (P : List Input) (c : GCfg) : GCfg := ⟨c.st, c.pend ++ P⟩

/-- **The far state and lintest's, modulo lintest's pending writes `P`**: every far configuration that does
not wrap, with `P` pending as well, is one of lintest's. -/
def FRel (P : List Input) (Sf Sl : linkv.PSet HSt Input) : Prop :=
  ∀ c, Sf c → NoWrap c → Sl (liftP P c)

theorem noWrap_liftP (P : List Input) (c : GCfg) : NoWrap (liftP P c) ↔ NoWrap c := Iff.rfl

/-- A write is no observation. -/
theorem isObs_of_write {h0 : HSt} {i : Input} (hw : isWriteL i = true) :
    (kSpec h0).isObs i = false := by
  simp only [isWriteL, Bool.or_eq_true, decide_eq_true_eq] at hw
  simp only [kSpec, decide_eq_false_iff_not]
  rcases hw with h | h | h <;> rw [h] <;> decide

/-- **A step that is no write keeps the configuration** (`pstep_read_keep`). -/
theorem pstep_read_keep {h0 : HSt} {c c₁ : GCfg} {x : Input} {a : linkv.Ans Output}
    (hw : isWriteL x = false) (h : linkv.PStep (kSpec h0) c x a c₁) : c₁ = c := by
  cases h with
  | ok _ => show (⟨(kstepL x c.st).1, c.pend⟩ : GCfg) = c; rw [kstepL_nonwrite x c.st hw]
  | errW h' _ => rw [show isWriteL x = true from h'] at hw; cases hw
  | errR _ _ => rfl
  | obs _ _ _ => rfl

/-! ### L0: lifting -/

theorem SSilent.lift {h0 : HSt} (P : List Input) {c d : GCfg} (h : SSilent h0 c d) :
    SSilent h0 (liftP P c) (liftP P d) := by
  cases h with
  | pend hw hs =>
    refine .pend hw ?_
    cases hs with
    | apply i hi =>
      have e : liftP P ⟨((kSpec h0).step i c.st).1, c.pend.erase i⟩ =
          ⟨((kSpec h0).step i (liftP P c).st).1, (liftP P c).pend.erase i⟩ := by
        simp only [liftP, List.erase_append_left P hi]
      rw [e]
      exact .apply _ i (List.mem_append_left P hi)
    | perm p hp => exact .perm _ (p ++ P) (hp.append_right P)
  | foreign hw => exact .foreign (liftP P c) hw

theorem SReach.lift {h0 : HSt} (P : List Input) {c d : GCfg} (h : SReach h0 c d) :
    SReach h0 (liftP P c) (liftP P d) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (hs.lift P) ih

theorem pstep_lift {h0 : HSt} (P : List Input) {c d : GCfg} {x : Input} {a : linkv.Ans Output}
    (h : linkv.PStep (kSpec h0) c x a d) : linkv.PStep (kSpec h0) (liftP P c) x a (liftP P d) := by
  cases h with
  | ok ho => exact .ok (liftP P c) x ho
  | errW hw ho => exact .errW (liftP P c) x hw ho
  | errR hw ho => exact .errR (liftP P c) x hw ho
  | obs o hob ho => exact .obs (liftP P c) x o hob ho

/-- **L0'**: a silent run that ends at a non-wrapping configuration starts at one. -/
theorem SReach.noWrap_src {h0 : HSt} {c₀ c : GCfg} (h : SReach h0 c₀ c) (hw : NoWrap c) : NoWrap c₀ := by
  cases h with
  | refl _ => exact hw
  | step hs _ =>
    cases hs with
    | pend hw' _ => exact hw'
    | foreign hw' => exact hw'

/-! ### L1: an operation both sides take -/

/-- **L1**: the far side's next configurations, lifted, are lintest's. -/
theorem fpost_lift {h0 : HSt} {P : List Input} {Sf Sl : linkv.PSet HSt Input} {x : Input}
    {a : linkv.Ans Output} (hR : FRel P Sf Sl) {c' : GCfg} (h : fpost h0 Sf x a c') :
    fpost h0 Sl x a (liftP P c') := by
  obtain ⟨c₀, c, c₁, hS, hr, hw, hs, hr'⟩ := h
  exact ⟨liftP P c₀, liftP P c, liftP P c₁, hR c₀ hS (hr.noWrap_src hw), hr.lift P, hw, pstep_lift P hs,
    hr'.lift P⟩

theorem FRel.fpost_both {h0 : HSt} {P : List Input} {Sf Sl : linkv.PSet HSt Input} {x : Input}
    {a : linkv.Ans Output} (hR : FRel P Sf Sl) : FRel P (fpost h0 Sf x a) (fpost h0 Sl x a) :=
  fun _ hc _ => fpost_lift hR hc

/-- L1 through the model's step: lintest's step is defined when the far one is, and keeps the relation. -/
theorem FRel.pSeqF_step {h0 : HSt} {P : List Input} {Sf Sl Sf' : linkv.PSet HSt Input} {x : Input}
    {a : linkv.Ans Output} (hR : FRel P Sf Sl) (h : (pSeqF h0).step Sf (x, a) = some Sf') :
    ∃ Sl', (pSeqF h0).step Sl (x, a) = some Sl' ∧ FRel P Sf' Sl' := by
  have e := pSeqF_step_some h
  subst e
  have hne : ∃ c, fpost h0 Sf x a c := by
    simp only [pSeqF] at h
    split at h
    · next hx => exact hx
    · cases h
  obtain ⟨c', hc'⟩ := hne
  refine ⟨fpost h0 Sl x a, ?_, hR.fpost_both⟩
  simp only [pSeqF]
  split
  · rfl
  · next hn => exact absurd ⟨_, fpost_lift hR hc'⟩ hn

/-- L1 on porcupine's operations (the same value on both sides). -/
theorem FRel.pMF_step {h0 : HSt} {α : Type} {dec : α → Option (Input × linkv.Ans Output)}
    {P : List Input} {Sf Sl Sf' : linkv.PSet HSt Input} {v : α} (hR : FRel P Sf Sl)
    (h : (pMF h0 dec).step Sf v = some Sf') :
    ∃ Sl', (pMF h0 dec).step Sl v = some Sl' ∧ FRel P Sf' Sl' := by
  cases hd : dec v with
  | none => simp [pMF, hd] at h
  | some xa =>
    obtain ⟨x, a⟩ := xa
    rw [k8s_dist.pMF_step h0 dec Sf v x a hd] at h
    rw [k8s_dist.pMF_step h0 dec Sl v x a hd]
    exact hR.pSeqF_step h

/-! ### L2: an extra firing of a non-write on the far side -/

/-- **L2**: a non-write's step from a closed state stays in it. -/
theorem fpost_read_sub {h0 : HSt} {S : linkv.PSet HSt Input} {x : Input} {a : linkv.Ans Output}
    (hw : isWriteL x = false) (hS : FClosed h0 S) {c' : GCfg} (h : fpost h0 S x a c') : S c' := by
  obtain ⟨c₀, c, c₁, hc₀, hr, _, hs, hr'⟩ := h
  rw [pstep_read_keep hw hs] at hr'
  exact hS _ _ hc₀ (hr.trans hr')

theorem FRel.read_far {h0 : HSt} {P : List Input} {Sf Sl : linkv.PSet HSt Input} {x : Input}
    {a : linkv.Ans Output} (hR : FRel P Sf Sl) (hw : isWriteL x = false) (hS : FClosed h0 Sf) :
    FRel P (fpost h0 Sf x a) Sl :=
  fun c hc hcw => hR c (fpost_read_sub hw hS hc) hcw

/-- L2 through the model's step. -/
theorem FRel.read_far_step {h0 : HSt} {P : List Input} {Sf Sl Sf' : linkv.PSet HSt Input} {x : Input}
    {a : linkv.Ans Output} (hR : FRel P Sf Sl) (hw : isWriteL x = false) (hS : FClosed h0 Sf)
    (h : (pSeqF h0).step Sf (x, a) = some Sf') : FRel P Sf' Sl := by
  rw [pSeqF_step_some h]; exact hR.read_far hw hS

/-! ### L3: the far firing of one of lintest's pending writes -/

/-- **L3**: the far firing of `i`, one of lintest's pending writes (`P ~ i :: P'`), lands in lintest's
closed state with `i` out of the lifted pending list: by a reordering and `i`'s late effect (the far side
answered), or by a reordering only (the far side's own error: the write stays pending, now on its side). -/
theorem fpost_land {h0 : HSt} {P P' : List Input} {Sf Sl : linkv.PSet HSt Input} {i : Input}
    {a : linkv.Ans Output} (hR : FRel P Sf Sl) (hw : isWriteL i = true) (hP : P.Perm (i :: P'))
    (hSl : FClosed h0 Sl) {c' : GCfg} (h : fpost h0 Sf i a c') : Sl (liftP P' c') := by
  obtain ⟨c₀, c, c₁, hS, hr, hcw, hs, hr'⟩ := h
  have hl : Sl (liftP P c) := hSl _ _ (hR c₀ hS (hr.noWrap_src hcw)) (hr.lift P)
  -- the reordering that puts `i` first
  have hperm : (i :: (c.pend ++ P')).Perm (c.pend ++ P) :=
    (List.perm_middle).symm.trans ((hP.append_left c.pend).symm)
  have hmid : SSilent h0 (liftP P c) ⟨c.st, i :: (c.pend ++ P')⟩ :=
    .pend hcw (.perm (liftP P c) _ hperm)
  have hreach : SReach h0 (liftP P c) (liftP P' c₁) := by
    cases hs with
    | ok _ =>
      refine .step hmid (.step (.pend hcw ?_) (.refl _))
      have e : liftP P' ⟨((kSpec h0).step i c.st).1, c.pend⟩ =
          ⟨((kSpec h0).step i c.st).1, (i :: (c.pend ++ P')).erase i⟩ := by
        simp only [liftP, List.erase_cons_head]
      rw [e]
      exact .apply ⟨c.st, i :: (c.pend ++ P')⟩ i List.mem_cons_self
    | errW _ _ => exact .step (.pend hcw (.perm (liftP P c) _ hperm)) (.refl _)
    | errR h' _ => rw [show isWriteL i = false from h'] at hw; cases hw
    | obs _ hob _ => rw [isObs_of_write (h0 := h0) hw] at hob; cases hob
  exact hSl _ _ hl (hreach.trans (hr'.lift P'))

theorem FRel.land {h0 : HSt} {P P' : List Input} {Sf Sl : linkv.PSet HSt Input} {i : Input}
    {a : linkv.Ans Output} (hR : FRel P Sf Sl) (hw : isWriteL i = true) (hP : P.Perm (i :: P'))
    (hSl : FClosed h0 Sl) : FRel P' (fpost h0 Sf i a) Sl :=
  fun _ hc _ => fpost_land hR hw hP hSl hc

/-- L3 through the model's step. -/
theorem FRel.land_step {h0 : HSt} {P P' : List Input} {Sf Sl Sf' : linkv.PSet HSt Input} {i : Input}
    {a : linkv.Ans Output} (hR : FRel P Sf Sl) (hw : isWriteL i = true) (hP : P.Perm (i :: P'))
    (hSl : FClosed h0 Sl) (h : (pSeqF h0).step Sf (i, a) = some Sf') : FRel P' Sf' Sl := by
  rw [pSeqF_step_some h]; exact hR.land hw hP hSl

/-! ### L4: the client's commit when no answer will come -/

/-- **L4 (a)**: a write's error on lintest's side makes it pending there. -/
theorem FRel.commitW {h0 : HSt} {P : List Input} {Sf Sl : linkv.PSet HSt Input} {i : Input}
    (hR : FRel P Sf Sl) (hw : isWriteL i = true) : FRel (i :: P) Sf (fpost h0 Sl i .err) := by
  intro c hc hcw
  refine ⟨liftP P c, liftP P c, ⟨c.st, i :: (c.pend ++ P)⟩, hR c hc hcw, .refl _, hcw,
    .errW (liftP P c) i hw (isObs_of_write hw), ?_⟩
  exact .step (.pend hcw (.perm _ _ List.perm_middle)) (.refl _)

/-- **L4 (b)**: a read's commit by a step that keeps every configuration (`errR` of a Get or a List, the
failed watch's observation). -/
theorem FRel.commitR {h0 : HSt} {P : List Input} {Sf Sl : linkv.PSet HSt Input} {x : Input}
    {a : linkv.Ans Output} (hR : FRel P Sf Sl) (hx : ∀ c, linkv.PStep (kSpec h0) c x a c) :
    FRel P Sf (fpost h0 Sl x a) :=
  fun c hc hcw => ⟨liftP P c, liftP P c, liftP P c, hR c hc hcw, .refl _, hcw, hx _, .refl _⟩

/-- A read that is no observation answers an error from every configuration (`errR`). -/
theorem pstep_errR_all {h0 : HSt} {x : Input} (hw : isWriteL x = false) (h5 : x.Kind' ≠ W64 5) :
    ∀ c, linkv.PStep (kSpec h0) c x .err c :=
  fun c => .errR c x hw (by simp only [kSpec, decide_eq_false_iff_not]; exact h5)

open Classical in
/-- **L4 (c), with (a)**: lintest's step is defined when some far configuration does not wrap. -/
theorem FRel.commitW_step {h0 : HSt} {P : List Input} {Sf Sl : linkv.PSet HSt Input} {i : Input}
    (hR : FRel P Sf Sl) (hw : isWriteL i = true) (hne : ∃ c, Sf c ∧ NoWrap c) :
    (pSeqF h0).step Sl (i, .err) = some (fpost h0 Sl i .err) ∧ FRel (i :: P) Sf (fpost h0 Sl i .err) := by
  obtain ⟨c, hc, hcw⟩ := hne
  have hR' := hR.commitW (h0 := h0) hw
  refine ⟨?_, hR'⟩
  simp only [pSeqF]
  split
  · rfl
  · next hn => exact absurd ⟨_, hR' c hc hcw⟩ hn

/-- **L4 (c), with (b)**. -/
theorem FRel.commitR_step {h0 : HSt} {P : List Input} {Sf Sl : linkv.PSet HSt Input} {x : Input}
    {a : linkv.Ans Output} (hR : FRel P Sf Sl) (hx : ∀ c, linkv.PStep (kSpec h0) c x a c)
    (hne : ∃ c, Sf c ∧ NoWrap c) :
    (pSeqF h0).step Sl (x, a) = some (fpost h0 Sl x a) ∧ FRel P Sf (fpost h0 Sl x a) := by
  obtain ⟨c, hc, hcw⟩ := hne
  have hR' := hR.commitR hx
  refine ⟨?_, hR'⟩
  simp only [pSeqF]
  split
  · rfl
  · next hn => exact absurd ⟨_, hR' c hc hcw⟩ hn

end go

end k8s_dist
end EtcdGrove
end Perennial
