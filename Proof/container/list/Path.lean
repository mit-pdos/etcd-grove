/- Borrowing and redirecting the links of a doubly linked list. -/
module

public import Proof.container.list.Defs

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.list
open Iris Iris.BI Iris.ProofMode container.list

variable [GooseExts]

def front (b : Loc) : List Entry → Loc
  | [] => b
  | x :: _ => x.1

def back (a : Loc) : List Entry → Loc
  | [] => a
  | x :: xs => back x.1 xs

@[simp] theorem back_snoc (a : Loc) (xs : List Entry) (x : Entry) :
    back a (xs ++ [x]) = x.1 := by
  induction xs generalizing a with
  | nil => rfl
  | cons y ys ih => exact ih y.1

variable [GooseInterp] [GoGlobalContext] {hlc : HasLC} {GF : BundledGFunctors}
variable [HeapGS hlc GF] [go.Semantics]

/-- Cut the first edge. A different predecessor may be attached in its place. -/
theorem path_first (l : Loc) (q : Qp) (a b : Loc) (xs : List Entry) :
    path (GF := GF) l q a b xs ⊢ edge q a (front b xs) ∗
      (∀ p : Loc, edge q p (front b xs) -∗ path l q p b xs) := by
  cases xs with
  | nil =>
    simp only [front, path]
    iintro H
    iframe H
    iintro %p H
    iexact H
  | cons x xs =>
    simp only [front, path]
    iintro ⟨H, Hr⟩
    iframe H
    iintro %p H
    iframe H Hr

/-- Lend the final edge, including the sentinel's prev when b is the sentinel. -/
theorem path_last (l : Loc) (q : Qp) (a b : Loc) (xs : List Entry) :
    path (GF := GF) l q a b xs ⊢ edge q (back a xs) b ∗
      (edge q (back a xs) b -∗ path l q a b xs) := by
  induction xs generalizing a with
  | nil =>
    simp only [back, path]
    iintro H
    iframe H
    iintro H
    iexact H
  | cons x xs ih =>
    simp only [back, path]
    iintro ⟨H1, H2, H3, Hr⟩
    icases ih x.1 $$ Hr with ⟨He, Hw⟩
    iframe He
    iintro He
    iframe H1 H2 H3
    iapply Hw $$ He

private theorem links_ne (e a x y : Loc) :
    (e.[container.list.Element, go!"next"] ↦ x : IProp GF) ⊢
      a.[container.list.Element, go!"next"] ↦ y -∗ ⌜e ≠ a⌝ := by
  iintro H1 H2
  by_cases h : e = a
  · subst a
    ihave A : heapPointsto (e.[container.list.Element, go!"next"]) (DFrac.own 1) (#x) $$ [H1]
    · icases typedPointsto_split _ _ _ $$ H1 with H
      iExactEq H; rfl
    ihave B : heapPointsto (e.[container.list.Element, go!"next"]) (DFrac.own 1) (#y) $$ [H2]
    · icases typedPointsto_split _ _ _ $$ H2 with H
      iExactEq H; rfl
    icombine A B gives %hv
    exact absurd (DFrac.valid_op_own hv.1) (by simp)
  · ipureintro; exact h

/-- A newly allocated node is disjoint from the path, including its source. -/
theorem path_fresh (l a b : Loc) (xs : List Entry) (e x : Loc) :
    path (GF := GF) l 1 a b xs ⊢
      e.[container.list.Element, go!"next"] ↦ x -∗ ⌜e ∉ a :: xs.map Prod.fst⌝ := by
  induction xs generalizing a with
  | nil =>
    simp only [path, edge]
    iintro ⟨Ha, -⟩ He
    ihave %hne := links_ne e a x b $$ He Ha
    ipureintro; simpa using hne
  | cons y ys ih =>
    simp only [path, edge]
    iintro ⟨⟨Ha, -⟩, -, -, Hr⟩ He
    ihave %hne := links_ne e a x y.1 $$ He Ha
    ihave %ht := ih y.1 $$ Hr He
    ipureintro
    exact fun h => (List.mem_cons.1 h).elim hne ht

/-- Lend a member's list pointer and its payload, without changing any links. -/
theorem path_member (l : Loc) (q : Qp) (a b : Loc) (pre post : List Entry)
    (e : Loc) (v : GoInterface) :
    path (GF := GF) l q a b (pre ++ (e,v) :: post) ⊢
      e.[container.list.Element, go!"list"] ↦{DFrac.own q} l ∗
      e.[container.list.Element, go!"Value"] ↦{DFrac.own q} v ∗
      (e.[container.list.Element, go!"list"] ↦{DFrac.own q} l -∗
       e.[container.list.Element, go!"Value"] ↦{DFrac.own q} v -∗
       path l q a b (pre ++ (e,v) :: post)) := by
  induction pre generalizing a with
  | nil =>
    simp only [List.nil_append, path]
    iintro ⟨He, Hl, Hv, Hr⟩
    iframe Hl Hv
    iintro Hl Hv
    iframe He Hl Hv Hr
  | cons x xs ih =>
    simp only [List.cons_append, path]
    iintro ⟨He, Hl, Hv, Hr⟩
    icases ih x.1 $$ Hr with ⟨Hlist, Hval, Hw⟩
    iframe Hlist Hval
    iintro Hlist Hval
    iframe He Hl Hv
    iapply Hw $$ Hlist Hval

/-- Cut a member's two edges. Reconnecting its neighbors restores the
path with exactly that member removed. -/
theorem path_cut (l a b : Loc) (pre post : List Entry) (e : Loc) (v : GoInterface) :
    path (GF := GF) l 1 a b (pre ++ (e,v) :: post) ⊢
      edge 1 (back a pre) e ∗ edge 1 e (front b post) ∗
      e.[container.list.Element, go!"list"] ↦ l ∗
      e.[container.list.Element, go!"Value"] ↦ v ∗
      (edge 1 (back a pre) (front b post) -∗ path l 1 a b (pre ++ post)) := by
  induction pre generalizing a with
  | nil =>
    simp only [List.nil_append, path, back]
    iintro ⟨He, Hl, Hv, Hr⟩
    icases path_first l 1 _ _ post $$ Hr with ⟨Hnext, Hw⟩
    iframe He Hl Hv Hnext
    iintro H
    iapply Hw $$ %a H
  | cons x xs ih =>
    simp only [List.cons_append, path, back]
    iintro ⟨He, Hl, Hv, Hr⟩
    icases ih x.1 $$ Hr with ⟨Hp, Hn, Hlist, Hval, Hw⟩
    iframe Hp Hn Hlist Hval
    iintro H
    iframe He Hl Hv
    iapply Hw $$ H

variable [GooseSemantics]

/-- Address facts used by the cache's map from keys to list nodes. -/
theorem ownList_nodes (l : Loc) (xs : List Entry) (q : Qp) :
    ownList (GF := GF) l xs q ⊢
      ⌜l ≠ null ∧ (xs.map Prod.fst).Nodup ∧ null ∉ xs.map Prod.fst⌝ := by
  unfold ownList
  iintro ⟨%h, -⟩
  ipureintro
  exact ⟨h.1, (List.nodup_cons.1 h.2.2.2.1).2, h.2.2.2.2⟩

/-- Read the payload of an element selected by the LRU's index. -/
theorem ownList_value (l : Loc) (pre post : List Entry) (e : Loc) (v : GoInterface) (q : Qp) :
    ownList (GF := GF) l (pre ++ (e,v) :: post) q ⊢
      e.[container.list.Element, go!"Value"] ↦{DFrac.own q} v ∗
      (e.[container.list.Element, go!"Value"] ↦{DFrac.own q} v -∗
        ownList l (pre ++ (e,v) :: post) q) := by
  unfold ownList
  iintro ⟨%h, Hlen, Hpath⟩
  icases path_member l q _ _ pre post e v $$ Hpath with ⟨Hl, Hv, Hw⟩
  iframe Hv
  iintro Hv
  iframe Hlen
  isplitr
  · ipureintro; exact h
  iapply Hw $$ Hl Hv

end Perennial.EtcdGrove.list
