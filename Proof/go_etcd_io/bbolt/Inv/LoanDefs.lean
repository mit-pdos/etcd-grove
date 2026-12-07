/-
**The writer's loan ledger** (R6, `/shared/...` TEXTS §2; `Spec/go_etcd_io/bbolt/Api.lean`'s
`putLoan`): `Put` keeps its value slice by reference (Go: "the value must remain valid for the life
of the transaction"), so the caller's share of it is lent to the transaction until it is done.

- The writer's ledger is a ghost map `g = r.n.loan` from a loan id to `(v, dv, vb)`: the slice, the
  share lent and its bytes. The auth is in the writer's state at its fraction `q` with every lent
  slice's bytes at `dfScale dv q` (`loanAuth`, fractional); a persistent fragment `i ↪[g]□ x` is the
  entry's source (`Src.loan g i`, `srcOwn`), the half `i ↪[g]{#½} x` is the caller's `putLoan`.
- Every loan source of the writer's records is of its ledger (`loansAt`, carried with the ledger:
  `loanL`), so that a reader of a kept slice finds the loan in the ledger it holds.
- At the close the ledger moves, whole, into the transaction's done entry (`loansBack`), where the
  caller swaps its half for the bytes (`Inv/Loan.lean`'s `putLoan_done`).

`dfScale` and its law are a generic `DFrac` fact (a Perennial candidate,
`notes/perennial-changes.md`).
-/
module

public import Proof.go_etcd_io.bbolt.Model.Wtx
public import Proof.go_etcd_io.bbolt.Inv.Locks

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs
open Iris Iris.BI Iris.ProofMode

/-! ## Scaling a discardable fraction -/

/-- `d` scaled by `q` (the discarded part stays discarded). -/
def dfScale : DFrac → Qp → DFrac
  | .own a, q => .own (QpMul a q)
  | .discard, _ => .discard
  | .ownDiscard a, q => .ownDiscard (QpMul a q)

private theorem QpMul_one_r (a : Qp) : QpMul a 1 = a := Subtype.ext (by simp [QpMul])

private theorem QpMul_add_r (a p q : Qp) : QpMul a (p + q) = QpMul a p + QpMul a q :=
  Subtype.ext (by simp only [QpMul, Qp.val_add]; grind)

theorem dfScale_one (d : DFrac) : dfScale d 1 = d := by
  cases d <;> simp [dfScale, QpMul_one_r]

theorem dfScale_add (d : DFrac) (p q : Qp) : dfScale d (p + q) = dfScale d p • dfScale d q := by
  cases d <;> simp [dfScale, QpMul_add_r] <;> rfl

/-! ## Loans of the records -/

/-- A loan entry: the lent slice, the share lent, its bytes. -/
abbrev LoanX := GoSlice × DFrac × List w8

/-- A source that is a loan is one of the ledger `g`'s. -/
def srcAt (g : GName) : Src → Prop
  | .loan γ _ => γ = g
  | _ => True

section loans
variable [GooseExts]

/-- **Every loan source of the records' buckets `bs` is one of the ledger `g`'s** (its nodes'
entries' values; keys are never lent, `Src.live`). -/
def loansAt (g : GName) (bs : GMap Loc BRec) : Prop :=
  ∀ bl B l rn, bs !! bl = some B → B.ns !! l = some rn → ∀ w ∈ rn.ws, srcAt g w.vs

theorem srcAt_ne_loan (g : GName) (s : Src) (h : ∀ γ i, s ≠ .loan γ i) : srcAt g s := by
  cases s <;> simp_all [srcAt]

/-- A key no entry of a map over `Nat` has (a new loan's id). -/
theorem gmapNat_fresh {V : Type} (L : GMap Nat V) : ∃ i, L !! i = none := by
  refine ⟨L.domList.foldr (· + ·) 0 + 1, ?_⟩
  cases h : L !! (L.domList.foldr (· + ·) 0 + 1) with
  | none => rfl
  | some v =>
    exfalso
    have hm := (GMap.mem_dom_list L _).2 (by rw [h]; rfl)
    have key : ∀ (xs : List Nat) (x : Nat), x ∈ xs → x ≤ xs.foldr (· + ·) 0 := by
      intro xs x hx
      induction xs with
      | nil => cases hx
      | cons y ys ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · have := ih hx; omega
    have := key _ _ hm
    omega

end loans

section ledger
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The lent slice `x` at the share `x.2.1` scaled by `q`. -/
def loanBytes (q : Qp) (x : LoanX) : IProp GF := iprop(x.1 ↦*{dfScale x.2.1 q} x.2.2)

/-- **The ledger `g` at fraction `q`**: its auth and every lent slice's bytes at its share scaled
by `q`. -/
def loanAuth (g : GName) (q : Qp) : IProp GF :=
  iprop(∃ L : GMap Nat LoanX, ghostMapAuth g q L ∗ [∗map] _i ↦ x ∈ L, loanBytes q x)

/-- **The writer's ledger at `q`, with its records' buckets `bs`** (`wtxCoreQ`'s and `wtxFrac`'s
last part, of `X.t.bs`): every loan source of `bs` is the ledger's. -/
def loanL (g : GName) (q : Qp) (bs : GMap Loc BRec) : IProp GF :=
  iprop(⌜loansAt g bs⌝ ∗ loanAuth g q)

/-- **A done writer's ledger** (its done entry): every loan's bytes, or the caller's half token
given back for them. -/
def loansBack (g : GName) : IProp GF :=
  iprop(∃ L : GMap Nat LoanX, ghostMapAuth g 1 L ∗
    [∗map] i ↦ x ∈ L, (x.1 ↦*{x.2.1} x.2.2 ∨ i ↪[g]{#(1 : Qp).half} x))

instance loanAuth_timeless (g : GName) (q : Qp) : Timeless (loanAuth (GF := GF) g q) := by
  unfold loanAuth loanBytes; infer_instance

instance loanL_timeless (g : GName) (q : Qp) (X : GMap Loc BRec) :
    Timeless (loanL (GF := GF) g q X) := by
  unfold loanL; infer_instance

instance loansBack_timeless (g : GName) : Timeless (loansBack (GF := GF) g) := by
  unfold loansBack; infer_instance

omit hos in
theorem loanBytes_fractional (x : LoanX) : Fractional (fun q => loanBytes (GF := GF) q x) :=
  ⟨fun p q => by
    unfold loanBytes; rw [dfScale_add]
    exact (ownSlice_dfractional (GF := GF) x.1 x.2.2).dfractional _ _⟩

theorem loanAuth_fractional (g : GName) : Fractional (fun q => loanAuth (GF := GF) g q) := by
  unfold loanAuth
  refine fracEx _ (fun L => ?_) (fun L1 L2 q1 q2 => ?_)
  · have := fun x => loanBytes_fractional (GF := GF) x
    infer_instance
  · iintro ⟨⟨H1, -⟩, ⟨H2, -⟩⟩
    ihave %h := ghostMapAuth_agree g q1 q2 L1 L2 $$ H1 H2
    ipureintro; exact h

theorem loanL_fractional (g : GName) (X : GMap Loc BRec) : Fractional (fun q => loanL (GF := GF) g q X) := by
  have := loanAuth_fractional (GF := GF) g
  unfold loanL; infer_instance

/-- The ledger's records may change to `X'` whose loans are the ledger's. -/
theorem loanL_congr (g : GName) (q : Qp) (X X' : GMap Loc BRec) (h : loansAt g X') :
    loanL (GF := GF) g q X ⊢ loanL g q X' := by
  unfold loanL; iintro ⟨-, H⟩; iframe H; ipureintro; exact h

/-- The ledger's loans fact. -/
theorem loanL_loansAt (g : GName) (q : Qp) (X : GMap Loc BRec) :
    loanL (GF := GF) g q X ⊢ ⌜loansAt g X⌝ ∗ loanL g q X := by
  unfold loanL; iintro ⟨%h, H⟩; iframe H; isplitr <;> ipureintro <;> exact h

/-- **A ledger at `q` lends the slice of one of its loans** (a reader of a kept slice). -/
theorem loanAuth_acc (g : GName) (q : Qp) (i : Nat) (x : LoanX) :
    loanAuth (GF := GF) g q ∗ i ↪[g]□ x ⊢
      x.1 ↦*{dfScale x.2.1 q} x.2.2 ∗ (x.1 ↦*{dfScale x.2.1 q} x.2.2 -∗ loanAuth g q) := by
  unfold loanAuth
  iintro ⟨⟨%L, Ha, Hm⟩, #Hf⟩
  icombine Ha Hf gives %hl
  icases (BigSepM.bigSepM_delete (Φ := fun _ x => loanBytes (GF := GF) q x) hl).1 $$ Hm
    with ⟨Hx, Hm⟩
  have hb : loanBytes (GF := GF) q x = iprop(x.1 ↦*{dfScale x.2.1 q} x.2.2) := rfl
  rw [hb]
  iframe Hx
  iintro Hx
  iexists L
  iframe Ha
  iapply (BigSepM.bigSepM_delete (Φ := fun _ x => loanBytes (GF := GF) q x) hl).2
  rw [hb]
  iframe

/-- **The whole ledger, given back at the close**: every lent slice's bytes at its share. -/
theorem loanAuth_back (g : GName) : loanAuth (GF := GF) g 1 ⊢ loansBack g := by
  unfold loanAuth loansBack
  iintro ⟨%L, Ha, Hm⟩
  iexists L
  iframe Ha
  iapply (BigSepM.bigSepM_mono (Φ := fun _ x => loanBytes (GF := GF) 1 x)
    (Ψ := fun i x => iprop(x.1 ↦*{x.2.1} x.2.2 ∨ i ↪[g]{#(1 : Qp).half} x)) ?_) $$ Hm
  intro i x _
  unfold loanBytes
  rw [dfScale_one]
  exact or_intro_l

/-- **`Put` lends a slice to the ledger** (a new loan): its bytes go into the ledger, the caller
keeps a half token, a persistent fragment is the entry's source. -/
theorem loanAuth_lend (g : GName) (v : GoSlice) (dv : DFrac) (vb : List w8) :
    loanAuth (GF := GF) g 1 ∗ v ↦*{dv} vb ⊢ |==> ∃ i : Nat,
      loanAuth g 1 ∗ i ↪[g]{#(1 : Qp).half} ((v, dv, vb) : LoanX) ∗ i ↪[g]□ ((v, dv, vb) : LoanX) := by
  unfold loanAuth
  iintro ⟨⟨%L, Ha, Hm⟩, Hv⟩
  obtain ⟨i, hi⟩ := gmapNat_fresh L
  imod ghost_map_insert i ((v, dv, vb) : LoanX) hi $$ Ha with ⟨Ha, Hf⟩
  icases (ghostMapElem_halves g i ((v, dv, vb) : LoanX)).1 $$ Hf with ⟨H1, H2⟩
  imod ghostMapElem_persist i g _ ((v, dv, vb) : LoanX) $$ H2 with #H2
  imodintro
  iexists i
  iframe H1 H2
  iexists (L.insert i ((v, dv, vb) : LoanX))
  iframe Ha
  iapply (BigSepM.bigSepM_insert (M := GMap Nat) (Φ := fun _ x => loanBytes (GF := GF) 1 x) hi).2
  iframe Hm
  unfold loanBytes
  rw [dfScale_one]
  iexact Hv

end ledger

end bbolt
end EtcdGrove
end Perennial
