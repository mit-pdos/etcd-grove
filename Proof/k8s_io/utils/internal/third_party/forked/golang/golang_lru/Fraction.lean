module

public import Proof.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Defs
public import Proof.container.list.Fraction

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.innerLru
open Iris Iris.BI Iris.ProofMode k8s_io.utils.internal.third_party.forked.golang.golang_lru

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [k8s_io.utils.internal.third_party.forked.golang.golang_lru.Assumptions]

attribute [local instance high] sync.mapStrKeys

omit [GooseExts] [GooseInterp] [GoGlobalContext] [GooseSemantics] in
private theorem sep_frac {P Q : Qp → IProp GF} (hp : Fractional P) (hq : Fractional Q) :
    Fractional (fun q => iprop(P q ∗ Q q)) := by
  haveI := hp
  haveI := hq
  infer_instance

omit [GooseExts] [GooseInterp] [GoGlobalContext] [GooseSemantics] in
private theorem pt_frac {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (a : Loc) (v : V) :
    Fractional (fun q => typedPointsto (GF := GF) a v (DFrac.own q)) :=
  fractional_of_dfractional (fun dq => typedPointsto a v dq)

private theorem cells_frac (xs : List Row) :
    Fractional (fun q => (iprop([∗list] r ∈ xs, r.ptr ↦{DFrac.own q} r.cell) : IProp GF)) := by
  induction xs with
  | nil =>
    exact ⟨fun _ _ => ⟨persistent_sep_dup.1, sep_elim_left⟩⟩
  | cons x xs ih =>
    exact sep_frac (pt_frac x.ptr x.cell) ih

instance ownCache_fractional (c : Loc) (max : w64) (s : State) :
    Fractional (ownCache (GF := GF) c max s) := by
  unfold ownCache
  refine sep_frac ?_ (sep_frac (pt_frac _ _) (sep_frac (ownMap_fractional _ _)
    (sep_frac (list.ownList_fractional _ _) (cells_frac _))))
  exact ⟨fun _ _ => ⟨persistent_sep_dup.1, sep_elim_left⟩⟩

private theorem cells_agree (xs ys : List Row) (q r : Qp)
    (hn : xs.map Row.node = ys.map Row.node) :
    (iprop(([∗list] x ∈ xs, x.ptr ↦{DFrac.own q} x.cell) ∗
      [∗list] y ∈ ys, y.ptr ↦{DFrac.own r} y.cell) : IProp GF) ⊢ ⌜xs = ys⌝ := by
  induction xs generalizing ys with
  | nil =>
    iintro -
    ipureintro
    simpa using hn
  | cons x xs ih =>
    cases ys with
    | nil => simp at hn
    | cons y ys =>
      obtain ⟨e,p,k,v⟩ := x
      obtain ⟨f,u,j,w⟩ := y
      simp only [List.map_cons, List.cons.injEq, Row.node, Prod.mk.injEq] at hn
      obtain ⟨⟨rfl, hp⟩, hn⟩ := hn
      have hu : p = u := go.intoVal_inj ((interface_mkOk_inj _ _ _ _).1 hp).2
      subst u
      iintro ⟨⟨Hx, Hxs⟩, ⟨Hy, Hys⟩⟩
      ihave %he := typedPointsto_agree_wand _ _ _ _ _ $$ Hx Hy
      injection he with hk hv
      change v = w at hv
      have hj : k = j := go.intoVal_inj ((interface_mkOk_inj _ _ _ _).1 hk).2
      ihave %ht := ih ys hn $$ [$Hxs $Hys]
      ipureintro; rw [hj, hv, ht]

theorem ownCache_agree (c : Loc) (max : w64) (s1 s2 : State) (q1 q2 : Qp) :
    ownCache (GF := GF) c max s1 q1 ∗ ownCache c max s2 q2 ⊢ ⌜s1 = s2⌝ := by
  obtain ⟨l, t, m, xs⟩ := s1
  obtain ⟨l', t', m', ys⟩ := s2
  simp only [ownCache]
  iintro ⟨⟨-, Hc, Hm, Hl, Hxs⟩, ⟨-, Hc', Hm', Hl', Hys⟩⟩
  ihave %hc := typedPointsto_agree_wand _ _ _ _ _ $$ Hc Hc'
  injection hc with _ _ hl ht
  subst l' t'
  ihave %hm := ownMap_agree t _ _ m m' $$ [$Hm $Hm']
  ihave %hn := list.ownList_agree _ _ _ _ _ $$ [$Hl $Hl']
  ihave %hs := cells_agree xs ys q1 q2 hn $$ [$Hxs $Hys]
  ipureintro; rw [hm, hs]

end Perennial.EtcdGrove.innerLru
