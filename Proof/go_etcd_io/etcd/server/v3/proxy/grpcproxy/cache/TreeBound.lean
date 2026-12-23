/- One parent pointer per interval-tree node bounds the number of entries
by the address space, leaving room to increment the signed Go count. -/
module

public import Perennial.Golang.Theory.SliceBounds
public import Proof.go_etcd_io.etcd.pkg.v3.adt.Defs

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode BigSepL
open go_etcd_io.etcd.pkg.v3.adt (intervalNode)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]

private theorem pointer_count_bound (ps : List (Loc × Loc)) :
    ([∗list] p ∈ ps, (p.1 ↦ p.2 : IProp GF)) ⊢ ⌜ps.length + 1 < 2^63⌝ := by
  let f (i : Nat) := (ps[i]?.getD (null, null)).1
  iintro H
  ihave Hcells : [∗list] i ↦ v ∈ ps.map Prod.snd, heapPointsto (f i) (DFrac.own 1) #v $$ [H]
  · rw [bigSepL_map]
    iapply bigSepL_mono ?_ $$ H
    intro i p hi
    simp only [f, hi, Option.getD_some]
    exact typedPointsto_split _ _ _
  icases own_cells_addrs f (ps.map Prod.snd) (fun _ v => #v) $$ Hcells with %h
  obtain ⟨hnd, hbound⟩ := h
  ipureintro
  have hlt := nodup_length_lt_of_bounded _ maxAddr.toNat (by simp [maxAddr]) hnd (by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have := hbound i (List.mem_range.mp hi)
    omega)
  simp only [List.length_map, List.length_range, maxAddr] at hlt
  omega

variable [go_etcd_io.etcd.pkg.v3.adt.Assumptions]

private theorem ownNode_parents (s p n : Loc) (T : adt.RbT adt.Entry) :
    adt.ownNode (GF := GF) adt.strKey s (.own 1) p n T ⊢
      ∃ ps : List (Loc × Loc), ⌜ps.length = T.inorder.length⌝ ∗ [∗list] z ∈ ps, z.1 ↦ z.2 := by
  induction T generalizing p n with
  | leaf =>
    iintro -
    iexists []
    isplitr
    · ipureintro; rfl
    iapply bigSepL_nil.2
    itrivial
  | node c l e r ihl ihr =>
    rw [adt.ownNode_node]
    iintro ⟨%lp, %rp, -, -, -, -, -, Hparent, -, Hl, Hr⟩
    icases ihl n lp $$ Hl with ⟨%ls, %hl, Hls⟩
    icases ihr n rp $$ Hr with ⟨%rs, %hr, Hrs⟩
    iexists (ls ++ (structFieldRef intervalNode go!"parent" n, p) :: rs)
    isplitr
    · ipureintro; simp [hl, hr]
    iapply bigSepL_append.2
    isplitl [Hls]
    · iexact Hls
    iapply bigSepL_cons.2
    iframe Hparent Hrs

theorem ownIvt_insert_bound (t : Loc) (L : List adt.Entry) :
    adt.ownIvt (GF := GF) t L 1 ⊢ ⌜L.length + 1 < 2^63⌝ := by
  unfold adt.ownIvt adt.ownIvtK
  iintro ⟨%tv, %T, -, -, Hnodes, %ht⟩
  icases ownNode_parents _ _ _ T $$ Hnodes with ⟨%ps, %hlen, Hps⟩
  rw [ht.1] at hlen
  rw [← hlen]
  iapply pointer_count_bound ps $$ Hps

end Perennial.EtcdGrove.grpcproxy
