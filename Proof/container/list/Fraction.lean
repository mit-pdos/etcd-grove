/- Splitting list ownership and recovering agreement on elements and values. -/
module

public import Proof.container.list.Defs

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.list
open Iris Iris.BI Iris.ProofMode container.list

variable [GooseExts] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]

omit [GooseExts] [GooseInterp] [GoGlobalContext] in
private theorem sep_frac {P Q : Qp → IProp GF} (hp : Fractional P) (hq : Fractional Q) :
    Fractional (fun q => iprop(P q ∗ Q q)) := by
  haveI := hp
  haveI := hq
  infer_instance

omit [GooseExts] [GooseInterp] [GoGlobalContext] in
private theorem pt_frac {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (a : Loc) (v : V) :
    Fractional (fun q => typedPointsto (GF := GF) a v (DFrac.own q)) :=
  fractional_of_dfractional (fun dq => typedPointsto a v dq)

private theorem edge_frac (a b : Loc) :
    Fractional (fun q => edge (GF := GF) q a b) := by
  unfold edge
  exact sep_frac (pt_frac _ _) (pt_frac _ _)

private theorem path_frac (l a b : Loc) (xs : List Entry) :
    Fractional (fun q => path (GF := GF) l q a b xs) := by
  induction xs generalizing a with
  | nil => exact edge_frac a b
  | cons x xs ih =>
    simp only [path]
    exact sep_frac (edge_frac _ _) (sep_frac (pt_frac _ _) (sep_frac (pt_frac _ _) (ih _)))

variable [GooseSemantics]

instance ownList_fractional (l : Loc) (xs : List Entry) :
    Fractional (ownList (GF := GF) l xs) := by
  unfold ownList
  refine sep_frac ?_ (sep_frac (pt_frac _ _) (path_frac _ _ _ _))
  exact ⟨fun _ _ => ⟨persistent_sep_dup.1, sep_elim_left⟩⟩

omit [GooseSemantics] in
private theorem path_agree (l a b : Loc) (xs ys : List Entry) (q r : Qp)
    (hlen : xs.length = ys.length) :
    path (GF := GF) l q a b xs ∗ path l r a b ys ⊢ ⌜xs = ys⌝ := by
  induction xs generalizing a ys with
  | nil =>
    have hy := List.eq_nil_of_length_eq_zero hlen.symm
    iintro -
    ipureintro; exact hy.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      obtain ⟨e,v⟩ := x
      obtain ⟨f,w⟩ := y
      simp only [path, edge]
      iintro ⟨⟨⟨Hn, -⟩, -, Hv, Hxs⟩, ⟨⟨Hn', -⟩, -, Hw, Hys⟩⟩
      ihave %he := typedPointsto_agree_wand _ _ _ _ _ $$ Hn Hn'
      subst f
      ihave %hv := typedPointsto_agree_wand _ _ _ _ _ $$ Hv Hw
      subst w
      ihave %ht := ih e ys (by simpa using hlen) $$ [$Hxs $Hys]
      ipureintro; rw [ht]

theorem ownList_agree (l : Loc) (xs ys : List Entry) (q r : Qp) :
    ownList (GF := GF) l xs q ∗ ownList l ys r ⊢ ⌜xs = ys⌝ := by
  unfold ownList
  iintro ⟨⟨%hx, Hn, Hxs⟩, ⟨%hy, Hm, Hys⟩⟩
  ihave %he := typedPointsto_agree_wand _ _ _ _ _ $$ Hn Hm
  have bx := hx.2.2.1
  have bys := hy.2.2.1
  iapply path_agree l _ _ xs ys q r (by word) $$ [$Hxs $Hys]

end Perennial.EtcdGrove.list
