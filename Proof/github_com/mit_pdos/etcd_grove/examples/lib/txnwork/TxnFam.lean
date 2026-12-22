/-
Lean-first (no Rocq counterpart).

# txnwork: the model family `lintest` runs `Apply` and the model against (D1, kv scw)

`lintest`'s `LinFam`: the decodings are `D := InM × linkv.Ans OutM` (an input and the call's answer:
not the output, whose fields a failed call does not fix at its linearization point), stepped by
`tSeq`; the checker's family is `linkvtxnS L` over the decoding tables `L`. A decoding `d` of the
values `(i, o)` (`txnDOk i o d`): `i` boxes an `Input` holding `d.1`, of the workload (`WorkIn`), and
`o` an `Output` holding some `ym` whose answer is `d.2`.

`tab`: decodings with their `txnDOk` fit one table, the list of their values with their inputs and
outputs (`tab_lift`): two entries of one operation agree (`entOk_agree`: the boxes are injective,
`boxIn_inj`/`boxOut_inj`, and the memory an `Input`/`Output` points to determines its model,
`inOwn_agree`/`outOwn_agree`), so the table decodes each operation as its own decoding and gives its
`ioOk` (`decL_one`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Defs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open github_com.anishathalye.porcupine (OpV)

/-! ## The decodings are countable -/

section countable
variable [GooseExts]

instance ropt_countable : Pos.Countable ROpt :=
  .ofInjective (fun r => Pos.Countable.encode (r.Target', r.Order', r.Limit', r.KeysOnly'))
    (fun a b h => by have := Pos.encode_inj h; cases a; cases b; simp_all)

instance cmp_countable : Pos.Countable Cmp :=
  .ofInjective (fun r => Pos.Countable.encode (r.Kind', r.Result', r.Key', r.Val', r.Num', r.End'))
    (fun a b h => by have := Pos.encode_inj h; cases a; cases b; simp_all)

instance top_countable : Pos.Countable TOp :=
  .ofInjective (fun r => Pos.Countable.encode (r.Kind', r.Key', r.Val', r.End', r.Ign', r.Opt', r.Sub'))
    (fun a b h => by have := Pos.encode_inj h; cases a; cases b; simp_all)

instance vr_countable : Pos.Countable VR :=
  .ofInjective (fun r => Pos.Countable.encode (r.Val', r.Mod', r.Ver', r.Create'))
    (fun a b h => by have := Pos.encode_inj h; cases a; cases b; simp_all)

instance kv_countable : Pos.Countable KV :=
  .ofInjective (fun r => Pos.Countable.encode (r.Key', r.R'))
    (fun a b h => by have := Pos.encode_inj h; cases a; cases b; simp_all)

instance nodeM_countable : Pos.Countable NodeM :=
  .ofInjective (fun r => Pos.Countable.encode (r.cmps, r.thn, r.els))
    (fun a b h => by have := Pos.encode_inj h; cases a; cases b; simp_all)

instance inM_countable : Pos.Countable InM :=
  .ofInjective (fun r => Pos.Countable.encode
      (r.kind, r.key, r.val, r.end_, r.ign, r.opt, r.cmps, r.thn, r.els, r.subs, r.prev))
    (fun a b h => by have := Pos.encode_inj h; cases a; cases b; simp_all)

instance tresM_countable : Pos.Countable TResM :=
  .ofInjective (fun r => Pos.Countable.encode (r.kind, r.n, r.ok, r.kvs, r.count, r.more))
    (fun a b h => by have := Pos.encode_inj h; cases a; cases b; simp_all)

instance outM_countable : Pos.Countable OutM :=
  .ofInjective (fun r => Pos.Countable.encode
      (r.err, r.fail, r.rev, r.n, r.ok, r.res, r.kvs, r.count, r.more, r.prev))
    (fun a b h => by have := Pos.encode_inj h; cases a; cases b; simp_all)

/-- An answer as an option (`err` is `none`). -/
def ansOpt : linkv.Ans OutM → Option OutM
  | .ok o => some o
  | .err => none

instance ans_countable : Pos.Countable (linkv.Ans OutM) :=
  .ofInjective (fun a => Pos.Countable.encode (ansOpt a))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a <;> cases b <;> simp_all [ansOpt])

end countable

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-! ## The boxes are injective -/

/-- A deterministic field load: equal values have equal fields. -/
theorem field_eq {V F : Type} {t : _} {op : _} (g : V → F)
    (H : ∀ z : V, go.IsGoStepPureDetTagged t op #z (Val #(g z))) {x y : V} (h : #x = #y) :
    #(g x) = #(g y) := by
  have e1 := (H x).isGoStep_det_internal.isGoStep_pure_det
  rw [h, (H y).isGoStep_det_internal.isGoStep_pure_det] at e1
  have h2 : Val #(g y) = Val #(g x) := cast (congrFun e1 (Val #(g x))).symm rfl
  injection h2 with h3
  exact h3.symm

include hG sem package_sem in
theorem ropt_intoVal_inj : Function.Injective (intoVal (V := ROpt)) := by
    intro x y h
    have f1 := go.intoVal_inj (field_eq ROpt.Target' ROpt.TypeAssumptions.get_Target h)
    have f2 := go.intoVal_inj (field_eq ROpt.Order' ROpt.TypeAssumptions.get_Order h)
    have f3 := go.intoVal_inj (field_eq ROpt.Limit' ROpt.TypeAssumptions.get_Limit h)
    have f4 := go.intoVal_inj (field_eq ROpt.KeysOnly' ROpt.TypeAssumptions.get_KeysOnly h)
    cases x; cases y
    simp_all

include hG sem package_sem in
theorem input_intoVal_inj : Function.Injective (intoVal (V := Input)) := by
    intro x y h
    have f1 := go.intoVal_inj (field_eq Input.Kind' Input.TypeAssumptions.get_Kind h)
    have f2 := go.intoVal_inj (field_eq Input.Key' Input.TypeAssumptions.get_Key h)
    have f3 := go.intoVal_inj (field_eq Input.Val' Input.TypeAssumptions.get_Val h)
    have f4 := go.intoVal_inj (field_eq Input.End' Input.TypeAssumptions.get_End h)
    have f5 := go.intoVal_inj (field_eq Input.Ign' Input.TypeAssumptions.get_Ign h)
    have f6 := ropt_intoVal_inj (GF := GF) (field_eq Input.Opt' Input.TypeAssumptions.get_Opt h)
    have f7 := go.intoVal_inj (field_eq Input.Cmps' Input.TypeAssumptions.get_Cmps h)
    have f8 := go.intoVal_inj (field_eq Input.Then' Input.TypeAssumptions.get_Then h)
    have f9 := go.intoVal_inj (field_eq Input.Else' Input.TypeAssumptions.get_Else h)
    have f10 := go.intoVal_inj (field_eq Input.Subs' Input.TypeAssumptions.get_Subs h)
    have f11 := go.intoVal_inj (field_eq Input.Prev' Input.TypeAssumptions.get_Prev h)
    cases x; cases y
    simp_all

include hG sem package_sem in
theorem output_intoVal_inj : Function.Injective (intoVal (V := Output)) := by
    intro x y h
    have f1 := go.intoVal_inj (field_eq Output.Err' Output.TypeAssumptions.get_Err h)
    have f2 := go.intoVal_inj (field_eq Output.Fail' Output.TypeAssumptions.get_Fail h)
    have f3 := go.intoVal_inj (field_eq Output.Rev' Output.TypeAssumptions.get_Rev h)
    have f4 := go.intoVal_inj (field_eq Output.N' Output.TypeAssumptions.get_N h)
    have f5 := go.intoVal_inj (field_eq Output.Ok' Output.TypeAssumptions.get_Ok h)
    have f6 := go.intoVal_inj (field_eq Output.Res' Output.TypeAssumptions.get_Res h)
    have f7 := go.intoVal_inj (field_eq Output.KVs' Output.TypeAssumptions.get_KVs h)
    have f8 := go.intoVal_inj (field_eq Output.Count' Output.TypeAssumptions.get_Count h)
    have f9 := go.intoVal_inj (field_eq Output.More' Output.TypeAssumptions.get_More h)
    have f10 := go.intoVal_inj (field_eq Output.Prev' Output.TypeAssumptions.get_Prev h)
    cases x; cases y
    simp_all

include hG sem package_sem in
theorem boxIn_inj (x x' : Input) (h : boxIn x = boxIn x') : x = x' := by
  simp only [boxIn, interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq, true_and] at h
  exact input_intoVal_inj (GF := GF) h

include hG sem package_sem in
theorem boxOut_inj (y y' : Output) (h : boxOut y = boxOut y') : y = y' := by
  simp only [boxOut, interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq, true_and] at h
  exact output_intoVal_inj (GF := GF) h

/-! ## The memory determines the model -/

/-- Two lists related to one list by a functional relation are equal. -/
theorem bigSepL2_agree {A B : Type} (P : A → B → IProp GF)
    (hP : ∀ a b1 b2, P a b1 ⊢ P a b2 -∗ ⌜b1 = b2⌝) :
    ∀ (l : List A) (m1 m2 : List B),
      ([∗list] a;b ∈ l;m1, P a b) ⊢ ([∗list] a;b ∈ l;m2, P a b) -∗ ⌜m1 = m2⌝
  | [], m1, m2 => by
    iintro H1 H2
    icases BigSepL2.bigSepL2_nil_inv_left $$ H1 with %h1
    icases BigSepL2.bigSepL2_nil_inv_left $$ H2 with %h2
    ipureintro; rw [h1, h2]
  | a :: l, m1, m2 => by
    iintro H1 H2
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H1 with ⟨%b1, %r1, %h1, Ha1, H1⟩
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H2 with ⟨%b2, %r2, %h2, Ha2, H2⟩
    icases hP a b1 b2 $$ Ha1 Ha2 with %hb
    icases bigSepL2_agree P hP l r1 r2 $$ H1 H2 with %hr
    ipureintro; rw [h1, h2, hb, hr]

theorem nodeOwn_agree (n : Node) (m1 m2 : NodeM) :
    nodeOwn (GF := GF) n m1 ⊢ nodeOwn n m2 -∗ ⌜m1 = m2⌝ := by
  unfold nodeOwn
  iintro ⟨#Hc1, #Ht1, #He1⟩ ⟨#Hc2, #Ht2, #He2⟩
  icases ownSlice_agree _ _ _ _ _ $$ Hc1 Hc2 with %h1
  icases ownSlice_agree _ _ _ _ _ $$ Ht1 Ht2 with %h2
  icases ownSlice_agree _ _ _ _ _ $$ He1 He2 with %h3
  ipureintro
  cases m1; cases m2
  simp_all

theorem inOwn_agree (x : Input) (m1 m2 : InM) :
    inOwn (GF := GF) x m1 ⊢ inOwn x m2 -∗ ⌜m1 = m2⌝ := by
  unfold inOwn
  iintro ⟨%hp1, #Hc1, #Ht1, #He1, %ns1, #Hs1, #Hn1⟩ ⟨%hp2, #Hc2, #Ht2, #He2, %ns2, #Hs2, #Hn2⟩
  icases ownSlice_agree _ _ _ _ _ $$ Hc1 Hc2 with %h1
  icases ownSlice_agree _ _ _ _ _ $$ Ht1 Ht2 with %h2
  icases ownSlice_agree _ _ _ _ _ $$ He1 He2 with %h3
  icases ownSlice_agree _ _ _ _ _ $$ Hs1 Hs2 with %hns
  subst hns
  icases bigSepL2_agree (fun n nm => nodeOwn (GF := GF) n nm) nodeOwn_agree ns1 _ _ $$ Hn1 Hn2
    with %h4
  ipureintro
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hp1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hp2
  cases m1; cases m2
  simp_all

theorem tresOwn_agree (r : TRes) (m1 m2 : TResM) :
    tresOwn (GF := GF) r m1 ⊢ tresOwn r m2 -∗ ⌜m1 = m2⌝ := by
  unfold tresOwn
  iintro ⟨%hp1, #Hk1⟩ ⟨%hp2, #Hk2⟩
  icases ownSlice_agree _ _ _ _ _ $$ Hk1 Hk2 with %h1
  ipureintro
  obtain ⟨a1, a2, a3, a4, a5⟩ := hp1
  obtain ⟨b1, b2, b3, b4, b5⟩ := hp2
  cases m1; cases m2
  simp_all

theorem outOwn_agree (y : Output) (m1 m2 : OutM) :
    outOwn (GF := GF) y m1 ⊢ outOwn y m2 -∗ ⌜m1 = m2⌝ := by
  unfold outOwn
  iintro ⟨%hp1, ⟨%rs1, #Hr1, #Hrs1⟩, #Hk1, #Hq1⟩ ⟨%hp2, ⟨%rs2, #Hr2, #Hrs2⟩, #Hk2, #Hq2⟩
  icases ownSlice_agree _ _ _ _ _ $$ Hk1 Hk2 with %h1
  icases ownSlice_agree _ _ _ _ _ $$ Hq1 Hq2 with %h1p
  icases ownSlice_agree _ _ _ _ _ $$ Hr1 Hr2 with %hrs
  subst hrs
  icases bigSepL2_agree (fun r rm => tresOwn (GF := GF) r rm) tresOwn_agree rs1 _ _ $$ Hrs1 Hrs2
    with %h2
  ipureintro
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hp1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hp2
  cases m1; cases m2
  simp_all

/-! ## The family -/

/-- **A decoding of `(i, o)`** (see the file header). -/
def txnDOk (i o : GoInterface) (d : InM × linkv.Ans OutM) : IProp GF :=
  iprop(∃ (x : Input) (y : Output) (ym : OutM),
    ⌜i = boxIn x ∧ o = boxOut y ∧ ansOf ym = d.2 ∧ WorkIn d.1⌝ ∗ inOwn x d.1 ∗ outOwn y ym)

instance txnDOk_persistent (i o : GoInterface) (d : InM × linkv.Ans OutM) :
    Persistent (txnDOk (GF := GF) i o d) := by
  unfold txnDOk; infer_instance

/-- A table entry: its values box an `Input` and an `Output` holding its views. -/
def entOk (e : OpV × (InM × OutM)) : IProp GF :=
  iprop(∃ (x : Input) (y : Output),
    ⌜e.1.1 = boxIn x ∧ e.1.2 = boxOut y ∧ WorkIn e.2.1⌝ ∗ inOwn x e.2.1 ∗ outOwn y e.2.2)

instance entOk_persistent (e : OpV × (InM × OutM)) : Persistent (entOk (GF := GF) e) := by
  unfold entOk; infer_instance

/-- An entry's decoding. -/
def entD (e : OpV × (InM × OutM)) : OpV × (InM × linkv.Ans OutM) := (e.1, (e.2.1, ansOf e.2.2))

/-- Two entries of one operation agree. -/
theorem entOk_agree (e e' : OpV × (InM × OutM)) (h : e.1 = e'.1) :
    entOk (GF := GF) e ⊢ entOk e' -∗ ⌜e.2 = e'.2⌝ := by
  unfold entOk
  iintro ⟨%x, %y, ⟨%hi, %ho, -⟩, #Hx, #Hy⟩ ⟨%x', %y', ⟨%hi', %ho', -⟩, #Hx', #Hy'⟩
  have hx : x = x' := boxIn_inj (GF := GF) x x' (by rw [← hi, ← hi', h])
  have hy : y = y' := boxOut_inj (GF := GF) y y' (by rw [← ho, ← ho', h])
  subst hx hy
  icases inOwn_agree x _ _ $$ Hx Hx' with %h1
  icases outOwn_agree y _ _ $$ Hy Hy' with %h2
  ipureintro
  exact Prod.ext h1 h2

/-- Decodings with their `txnDOk` are a table's entries' decodings. -/
theorem tab_lift : ∀ ds : List (OpV × (InM × linkv.Ans OutM)),
    ([∗list] e ∈ ds, txnDOk (GF := GF) e.1.1 e.1.2 e.2) ⊢
      ∃ L : List (OpV × (InM × OutM)), ⌜L.map entD = ds⌝ ∗ [∗list] e ∈ L, entOk e
  | [] => by
    iintro -
    iexists []
    isplitr
    · ipureintro; rfl
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
  | d :: ds => by
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hd, H⟩
    icases tab_lift ds $$ H with ⟨%L, %hL, #HL⟩
    unfold txnDOk
    icases Hd with ⟨%x, %y, %ym, ⟨%hi, %ho, %ha, %hw⟩, #Hx, #Hy⟩
    iexists (d.1, (d.2.1, ym)) :: L
    isplitr
    · ipureintro
      simp only [List.map_cons, hL, entD, ha]
    · iapply BigSepL.bigSepL_cons.2
      isplitl []
      · unfold entOk
        iexists x, y
        isplitr
        · ipureintro; exact ⟨hi, ho, hw⟩
        isplitl []
        · iexact Hx
        · iexact Hy
      · iexact HL

/-- **A table of entries with their `entOk`** decodes each entry's operation as its decoding, and
gives its `ioOk`. -/
theorem decL_one (L : List (OpV × (InM × OutM))) (k : Nat) (e : OpV × (InM × OutM))
    (hk : L[k]? = some e) :
    ([∗list] e ∈ L, entOk (GF := GF) e) ⊢
      ⌜decL L e.1 = some (e.2.1, ansOf e.2.2)⌝ ∗ (linkvtxnS L).ioOk e.1.1 e.1.2 := by
  iintro #HL
  have hm : e ∈ L := List.mem_of_getElem? hk
  obtain ⟨e', hf⟩ : ∃ e', L.find? (fun e'' => decide (e''.1 = e.1)) = some e' := by
    cases hf : L.find? (fun e'' => decide (e''.1 = e.1)) with
    | some e' => exact ⟨e', rfl⟩
    | none => exact absurd (List.find?_eq_none.1 hf e hm) (by simp)
  have hm' : e' ∈ L := List.mem_of_find?_eq_some hf
  have he1 : e'.1 = e.1 := by simpa using List.find?_some hf
  obtain ⟨k', hk'⟩ := List.getElem?_of_mem hm'
  ihave #He := BigSepL.bigSepL_lookup hk $$ HL
  ihave #He' := BigSepL.bigSepL_lookup hk' $$ HL
  icases entOk_agree e' e he1 $$ He' He with %heq
  have hd : decL L e.1 = some (e.2.1, ansOf e.2.2) := by
    unfold decL; rw [hf, Option.map_some, heq]
  isplitr
  · ipureintro; exact hd
  unfold entOk
  icases He with ⟨%x, %y, ⟨%hi, %ho, %hw⟩, #Hx, #Hy⟩
  simp only [linkvtxnS]
  iexists x, y, e.2.1, e.2.2
  isplitr
  · ipureintro
    refine ⟨hi, ho, ?_, hw⟩
    rw [hf, Option.map_some, heq]
  isplitl []
  · iexact Hx
  · iexact Hy

/-- Every entry is decoded as its decoding. -/
theorem decL_all (L : List (OpV × (InM × OutM))) :
    ([∗list] e ∈ L, entOk (GF := GF) e) ⊢ ⌜∀ e ∈ L, decL L e.1 = some (e.2.1, ansOf e.2.2)⌝ := by
  iintro #HL
  iapply (pure_forall (PROP := IProp GF)).2
  iintro %e
  iapply (pure_imp (PROP := IProp GF)).2
  iintro %hm
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hm
  icases decL_one L k e hk $$ HL with ⟨%hd, -⟩
  ipureintro; exact hd

/-- Every entry has its `ioOk`. -/
theorem ioOk_all (L : List (OpV × (InM × OutM))) :
    ([∗list] e ∈ L, entOk (GF := GF) e) ⊢
      [∗list] d ∈ L.map entD, (linkvtxnS L).ioOk d.1.1 d.1.2 := by
  rw [BigSepL.bigSepL_map]
  have h : iprop(□ ([∗list] e ∈ L, entOk (GF := GF) e)) ⊢
      [∗list] e ∈ L, (linkvtxnS L).ioOk (entD e).1.1 (entD e).1.2 :=
    BigSepL.bigSepL_intro fun k e hk =>
      intuitionistically_elim.trans ((decL_one L k e hk).trans sep_elim_right)
  iintro #HL
  iapply h
  imodintro
  iexact HL

/-- `tpost` is monotone in the set it steps from. -/
theorem tpost_mono {S T : linkv.PSet GSt InM} (h : ∀ c, S c → T c) (i : InM) (o : linkv.Ans OutM) :
    ∀ c, tpost S i o c → tpost T i o c := by
  rintro c ⟨c₀, c₁, c₂, h0, hr, hs, hr'⟩
  exact ⟨c₀, c₁, c₂, h c₀ h0, hr, hs, hr'⟩

/-- **`tSeq` is monotone** (sets of configurations ordered by inclusion): a larger set allows every
operation a smaller one does, to a larger set. -/
theorem tSeq_mono (S T : linkv.PSet GSt InM) (d : InM × linkv.Ans OutM) (u : linkv.PSet GSt InM)
    (h : ∀ c, S c → T c) (hs : tSeq.step S d = some u) :
    ∃ u', tSeq.step T d = some u' ∧ ∀ c, u c → u' c := by
  simp only [tSeq] at hs ⊢
  split at hs
  · next hex =>
    cases hs
    obtain ⟨c, hc⟩ := hex
    rw [ite_cond_eq_true _ _ (eq_true ⟨c, tpost_mono h _ _ c hc⟩)]
    exact ⟨_, rfl, tpost_mono h _ _⟩
  · cases hs

/-- **The model family**: decodings stepped by `tSeq`, checked by `linkvtxnS L` (see the file
header); its states ordered by inclusion (`tSeq_mono`). -/
def txnFam : lintest.LinFam GF (linkv.PSet GSt InM) where
  D := InM × linkv.Ans OutM
  D_countable := inferInstance
  M := tSeq
  dOk := txnDOk
  dOk_pers _ _ _ := inferInstance
  T := List (OpV × (InM × OutM))
  S := linkvtxnS
  init _ := rfl
  le S T := ∀ c, S c → T c
  le_refl _ _ h := h
  le_trans _ _ _ h1 h2 c hc := h2 c (h1 c hc)
  mono S T d u h hs := tSeq_mono S T d u h hs
  tab ds := by
    iintro H
    icases tab_lift ds $$ H with ⟨%L, %hL, #HL⟩
    iexists L
    subst hL
    ihave %hall := decL_all L $$ HL
    isplitr
    · ipureintro
      intro d hd s
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
      show (decL L e.1).bind (tSeq.step s) = tSeq.step s (e.2.1, ansOf e.2.2)
      rw [hall e he]; rfl
    · iapply ioOk_all L
      iexact HL

end defs

end etcd_txnlin
end EtcdGrove
end Perennial
