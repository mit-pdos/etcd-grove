/-
**The switch-invariant vocabulary of the grpc message models' interface laws** (#81 step S-B;
`ConsensusIface.lean`): the literal premise `pbLit`, lists and options of sub-messages in a sender form
(`repListS`, `optS`), and two lemmas on `repList`. Neither the switch nor the restated models change it.
-/
module

public import QuePaxa.Proof.raxos.replica.src.ConsensusCodecRep
public import QuePaxa.Proof.raxos.MsgFields

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial.raxos.msg

open Iris Iris.BI Iris.ProofMode Perennial.EtcdGrove
open Perennial.raxos.pure (Batch)
open raxos.replica.src

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A Go composite literal's protobuf fields**: `state` unset and no unknown fields (what a `&T{...}` of a
generated message type holds). -/
def pbLit (st : _root_.Perennial.google_golang_org.protobuf.internal.impl.MessageState) (uf : GoSlice) :
    Prop :=
  st = zero_val _root_.Perennial.google_golang_org.protobuf.internal.impl.MessageState ∧ uf = slice.nil

theorem i64Ok_sintZ (w : w64) : i64Ok (sint.Z w) := by
  unfold i64Ok; constructor <;> word

/-! ## Lists and options of sender predicates -/

/-- Pointers `ps` to sub-messages in a sender form `S`, one per value of `xs`. -/
abbrev repListS {A : Type} (S : Loc → A → IProp GF) (ps : List Loc) (xs : List A) : IProp GF :=
  repList (fun p _ x => S p x) ps .discard xs

/-- An optional sub-message at the pointer `l` in a sender form `S` (`nil`: absent). -/
def optS {A : Type} (S : Loc → A → IProp GF) (l : Loc) : Option A → IProp GF
  | none => iprop(⌜l = null⌝)
  | some a => S l a

instance optS_persistent {A : Type} (S : Loc → A → IProp GF) (l : Loc) (o : Option A)
    [h : ∀ l x, Persistent (S l x)] : Persistent (optS S l o) := by
  cases o <;> unfold optS <;> infer_instance

theorem optS_some {A : Type} (S : Loc → A → IProp GF) (l : Loc) (a : A) : S l a ⊢ optS S l (some a) :=
  .rfl

theorem optS_none {A : Type} (S : Loc → A → IProp GF) (l : Loc) (h : l = null) : ⊢ optS S l none := by
  unfold optS; iintro; ipureintro; exact h

theorem repList_mono {A : Type} (rep rep' : Loc → DFrac → A → IProp GF) (dq dq' : DFrac)
    (h : ∀ p x, rep p dq x ⊢ rep' p dq' x) (ps : List Loc) (xs : List A) :
    repList rep ps dq xs ⊢ repList rep' ps dq' xs := by
  unfold repList
  iintro ⟨%Hl, H⟩
  isplitr
  · ipureintro; exact Hl
  iapply BigSepL.bigSepL_mono (Φ := fun i q => iprop(∃ y, ⌜xs[i]? = some y⌝ ∗ rep q dq y))
    (fun {i q} _ => by
      iintro ⟨%y, %Hy, H⟩
      iexists y
      isplitr
      · ipureintro; exact Hy
      iapply h; iexact H) $$ H

theorem repList_pure {A : Type} (rep : Loc → DFrac → A → IProp GF) (dq : DFrac) (P : A → Prop)
    (h : ∀ p x, rep p dq x ⊢ ⌜P x⌝) (ps : List Loc) (xs : List A) :
    repList rep ps dq xs ⊢ ⌜∀ x ∈ xs, P x⌝ := by
  unfold repList
  iintro ⟨%Hl, H⟩
  ihave %H2 := ((BigSepL.bigSepL_mono (Φ := fun i q => iprop(∃ y, ⌜xs[i]? = some y⌝ ∗ rep q dq y))
    (Ψ := fun i _ => iprop(⌜∃ y, xs[i]? = some y ∧ P y⌝))
    (fun {i q} _ => by
      iintro ⟨%y, %Hy, H⟩
      ihave %Hp := h q y $$ H
      ipureintro; exact ⟨y, Hy, Hp⟩)).trans BigSepL.bigSepL_pure_intro) $$ H
  ipureintro
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hp : i < ps.length := Hl ▸ hi
  obtain ⟨y, hy, hpy⟩ := H2 i ps[i] (List.getElem?_eq_getElem hp)
  rw [List.getElem?_eq_getElem hi] at hy
  cases hy
  exact hpy

/-- **A list of existentially packed sub-messages, unpacked**: their contents `ks`, the pointers' cells. -/
theorem repList_ex {A C : Type} (R : Loc → C → IProp GF) (f : C → A) (P : C → Prop) :
    ∀ (ps : List Loc) (xs : List A),
      repList (fun p _ x => iprop(∃ k, R p k ∗ ⌜f k = x ∧ P k⌝)) ps .discard xs ⊢
        ∃ ks : List C, ⌜ks.map f = xs ∧ ∀ k ∈ ks, P k⌝ ∗ [∗list] p;k ∈ ps;ks, R p k
  | [], xs => by
    unfold repList
    iintro ⟨%Hl, -⟩
    have : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using Hl.symm)
    subst this
    iexists []
    isplitr
    · ipureintro; simp
    · iapply BigSepL2.bigSepL2_nil.2; iempintro
  | _ :: _, [] => by
    unfold repList
    iintro ⟨%Hl, -⟩
    simp at Hl
  | p :: ps, x :: xs => by
    unfold repList
    iintro ⟨%Hl, H⟩
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨%y, %Hy, %k, HR, %Hk⟩, Hs⟩
    have hxy : x = y := by simpa using Hy
    ihave Hs' := repList_ex R f P ps xs $$ [Hs]
    · unfold repList
      isplitr
      · ipureintro; simpa using Hl
      iapply BigSepL.bigSepL_mono
        (Φ := fun i q => iprop(∃ y, ⌜(x :: xs)[i + 1]? = some y⌝ ∗ ∃ k, R q k ∗ ⌜f k = y ∧ P k⌝))
        (fun {i q} _ => by
          iintro ⟨%y, %Hy, H⟩
          iexists y
          iframe H
          ipureintro; simpa using Hy) $$ Hs
    icases Hs' with ⟨%ks, %Hks, Hks⟩
    iexists (k :: ks)
    isplitr
    · ipureintro
      refine ⟨by simp [Hk.1, Hks.1, hxy], ?_⟩
      intro k' hk'
      rcases List.mem_cons.1 hk' with rfl | hk'
      · exact Hk.2
      · exact Hks.2 k' hk'
    iapply BigSepL2.bigSepL2_cons.2
    iframe

end defs

end Perennial.raxos.msg
