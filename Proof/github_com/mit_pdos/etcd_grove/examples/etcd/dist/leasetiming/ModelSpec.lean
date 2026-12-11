/-
Lean-first (no Rocq counterpart).

# `leasetiming`'s `Model()` as a porcupine `ModelSpec` (2026-12-07)

`ltS ks` is the specification `Model()` meets (`isModelP (ltS ks)`), with `M := ltM` (`ModelDefs.lean`):

- **A state value** (`stRep n v s`) is a boxed `[]reg` (`boxSt sl`), read-only, whose registers are
  `ps : List (GoString × Reg)` (`regsHold`: each `reg`'s key and value, and its `pend` slice read-only),
  read by first match (`absOf`: a missing key is `Reg.init`, as Go's `lookup`). Its keys need not be
  distinct: `setReg` replaces every register of the key. The index `n` (the number of steps from `Init`)
  bounds the slice's length and every `pend`'s (each step adds at most one register and one pending
  value), so `step`'s `len(...)+1` never overflows. `Equal` (`regEqual` register by register) returning
  `true` means the two `ps` are equal, so the states are.
- **An operation** (`ioOk`) is a boxed `Input` and `Output` whose key is in `ks`. The keys' bound is
  what `partSpec` needs of `partition`: it returns one part per key, and porcupine checks the parts in
  `checkParallel`'s goroutines, fewer than `2^32` (`Model.spec`'s premise `ks.length < 2^32`). Nothing
  else bounds the number of keys of a history: this is the weakest premise that does.

The Go functions' pure counterparts: `lookupL` (Go's `lookup`), `setRegL` (`setReg`), `inKey`, `keysOf`,
`partOf` (`partition`: the parts are `(keysOf ops).map (partOf ops)`, and `histOf (partOf ops k)` is
`restrict ltKey k (histOf ops)`, `histOf_partOf`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ModelDefs
public import Proof.github_com.anishathalye.porcupine.PartDefs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

/-! ## Pure counterparts -/

section pure
variable [GooseExts]

/-- Go's `lookup(st, k)`: the first register of key `k`, or `reg{key: k}`. -/
def lookupL (rs : List reg) (k : GoString) : reg :=
  (rs.find? (fun r => decide (r.key' = k))).getD ⟨k, [], slice.nil⟩

/-- Go's `setReg(st, r)`: every register of `r`'s key replaced by `r`, and `r` appended if there
was none. -/
def setRegL (rs : List reg) (r : reg) : List reg :=
  rs.map (fun x => if x.key' = r.key' then r else x) ++
    (if rs.any (fun x => decide (x.key' = r.key')) then [] else [r])

/-- `setRegL` on the abstract registers. -/
def setRegP (ps : List (GoString × Reg)) (k : GoString) (R : Reg) : List (GoString × Reg) :=
  ps.map (fun p => if p.1 = k then (k, R) else p) ++
    (if ps.any (fun p => decide (p.1 = k)) then [] else [(k, R)])

/-- The state of a list of registers: each key's first register, `Reg.init` if none. -/
def absOf (ps : List (GoString × Reg)) : LtSt := fun k =>
  ((ps.find? (fun p => decide (p.1 = k))).map Prod.snd).getD Reg.init

theorem absOf_setRegP (ps : List (GoString × Reg)) (k : GoString) (R : Reg) :
    absOf (setRegP ps k R) = setR (absOf ps) k R := by
  funext k'
  unfold absOf setRegP setR
  rw [List.find?_append, List.find?_map]
  by_cases hk : k' = k
  · subst hk
    simp only [if_true]
    have hc : ((fun p : GoString × Reg => decide (p.1 = k')) ∘
        (fun p => if p.1 = k' then (k', R) else p)) = fun p => decide (p.1 = k') := by
      funext p; by_cases h : p.1 = k' <;> simp [h]
    rw [hc]
    cases hf : ps.find? (fun p => decide (p.1 = k')) with
    | some p =>
      have hp := List.find?_some hf
      simp only [decide_eq_true_eq] at hp
      simp [hp]
    | none =>
      have hany : ps.any (fun p => decide (p.1 = k')) = false := by
        rw [Bool.eq_false_iff]; intro h
        obtain ⟨q, hq, hqk⟩ := List.any_eq_true.1 h
        exact List.find?_eq_none.1 hf q hq hqk
      simp [hany]
  · simp only [hk, if_false]
    have hc : ((fun p : GoString × Reg => decide (p.1 = k')) ∘
        (fun p => if p.1 = k then (k, R) else p)) = fun p => decide (p.1 = k') := by
      funext p; by_cases h : p.1 = k
      · simp [h, Ne.symm hk]
      · simp [h]
    rw [hc]
    cases hf : ps.find? (fun p => decide (p.1 = k')) with
    | some p =>
      have hp := List.find?_some hf
      simp only [decide_eq_true_eq] at hp
      have : ¬ p.1 = k := fun h => hk (hp ▸ h)
      simp [this]
    | none =>
      split <;> simp [Ne.symm hk]

theorem setR_self (s : LtSt) (k : GoString) : setR s k (s k) = s := by
  funext k'; unfold setR; split <;> simp_all

theorem setRegL_length (rs : List reg) (r : reg) : (setRegL rs r).length ≤ rs.length + 1 := by
  unfold setRegL; split <;> simp

theorem setRegP_pend (ps : List (GoString × Reg)) (k : GoString) (R : Reg) (n : Nat)
    (h : ∀ p ∈ ps, p.2.pend.length ≤ n) (hR : R.pend.length ≤ n) :
    ∀ p ∈ setRegP ps k R, p.2.pend.length ≤ n := by
  intro p hp
  unfold setRegP at hp
  simp only [List.mem_append, List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩ | hp
  · split
    · exact hR
    · exact h q hq
  · split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp; subst hp; exact hR

theorem absOf_pend (ps : List (GoString × Reg)) (k : GoString) (n : Nat)
    (h : ∀ p ∈ ps, p.2.pend.length ≤ n) : (absOf ps k).pend.length ≤ n := by
  unfold absOf
  cases hf : ps.find? (fun p => decide (p.1 = k)) with
  | none => simp [Reg.init]
  | some p => exact h p (List.mem_of_find?_eq_some hf)

/-- `without`'s loop on a list extended by one: the first `v` goes, later ones stay. -/
theorem withoutL_snoc (v : GoString) (l : List GoString) (x : GoString) :
    withoutL v (l ++ [x]) =
      if (withoutL v l).2 then ((withoutL v l).1 ++ [x], true)
      else if x = v then ((withoutL v l).1, true) else ((withoutL v l).1 ++ [x], false) := by
  induction l with
  | nil => by_cases h : x = v <;> simp [withoutL, h]
  | cons y l ih =>
    by_cases hy : y = v
    · simp [withoutL, hy]
    · simp only [List.cons_append, withoutL, hy, if_false, ih]
      split <;> (try split) <;> simp_all

variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

theorem withoutL_length (v : GoString) (l : List GoString) : (withoutL v l).1.length ≤ l.length := by
  induction l with
  | nil => simp [withoutL]
  | cons y l ih =>
    by_cases h : y = v
    · simp [withoutL, h]
    · simp only [withoutL, h, ↓reduceIte, List.length_cons]; omega

/-- A part of a history: the operations whose input is a boxed `Input`, keyed by its key (`[]` for
any other, which `ioOk` excludes). -/
def inKeyOf (i : GoInterface) : GoString :=
  open Classical in
  if h : ∃ x : Input, i = interface.mkOk Input.ty #x then h.choose.Key' else []

/-- An operation's key (Go's `op.Input.(Input).Key`). -/
def inKey (o : Operation) : GoString := inKeyOf o.Input'

/-- The keys of a history, in the order of their first operation (`partition`'s `parts` order). -/
def keysOf (ops : List Operation) : List GoString :=
  ops.foldl (fun ks o => if inKey o ∈ ks then ks else ks ++ [inKey o]) []

/-- The operations of key `k`, in order (`partition`'s part of `k`). -/
def partOf (ops : List Operation) (k : GoString) : List Operation :=
  ops.filter (fun o => decide (inKey o = k))

/-- `keysOf`'s step. -/
def keyStep (ks : List GoString) (o : Operation) : List GoString :=
  if inKey o ∈ ks then ks else ks ++ [inKey o]

theorem keysOf_eq (ops : List Operation) : keysOf ops = ops.foldl keyStep [] := rfl

theorem keysOf_snoc (ops : List Operation) (o : Operation) :
    keysOf (ops ++ [o]) =
      if inKey o ∈ keysOf ops then keysOf ops else keysOf ops ++ [inKey o] := by
  rw [keysOf_eq, keysOf_eq, List.foldl_append]
  rfl

theorem foldl_keyStep_nodup (ops : List Operation) :
    ∀ acc : List GoString, acc.Nodup → (ops.foldl keyStep acc).Nodup := by
  induction ops with
  | nil => intro acc h; exact h
  | cons o ops ih =>
    intro acc h
    apply ih
    unfold keyStep
    split
    · exact h
    · next hn =>
      refine List.nodup_append.2 ⟨h, by simp, ?_⟩
      intro a ha b hb he
      simp only [List.mem_singleton] at hb
      subst hb; subst he; exact hn ha

theorem keysOf_nodup (ops : List Operation) : (keysOf ops).Nodup :=
  foldl_keyStep_nodup ops [] List.nodup_nil

theorem mem_foldl_keyStep (k : GoString) (ops : List Operation) :
    ∀ acc : List GoString, k ∈ ops.foldl keyStep acc ↔ k ∈ acc ∨ ∃ o ∈ ops, inKey o = k := by
  induction ops with
  | nil => intro acc; simp
  | cons o ops ih =>
    intro acc
    rw [List.foldl_cons, ih]
    have : k ∈ keyStep acc o ↔ k ∈ acc ∨ inKey o = k := by
      unfold keyStep
      split
      · next h =>
        constructor
        · exact Or.inl
        · rintro (h' | h')
          · exact h'
          · exact h' ▸ h
      · simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (h' | h')
          · exact Or.inl h'
          · exact Or.inr h'.symm
        · rintro (h' | h')
          · exact Or.inl h'
          · exact Or.inr h'.symm
    rw [this]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

theorem mem_keysOf (ops : List Operation) (k : GoString) :
    k ∈ keysOf ops ↔ ∃ o ∈ ops, inKey o = k := by
  rw [keysOf_eq, mem_foldl_keyStep]
  simp

theorem keysOf_length_le (ops : List Operation) (ks : List GoString)
    (h : ∀ o ∈ ops, inKey o ∈ ks) : (keysOf ops).length ≤ ks.length := by
  refine List.Nodup.length_le_of_subset (keysOf_nodup ops) ?_
  intro k hk
  obtain ⟨o, ho, rfl⟩ := (mem_keysOf ops k).1 hk
  exact h o ho

theorem keysOf_length_ops (ops : List Operation) : (keysOf ops).length ≤ ops.length := by
  have := keysOf_length_le ops (ops.map inKey) (fun o ho => List.mem_map_of_mem ho)
  simpa using this

/-- `partition`'s map from keys to part indices: `ks`'s `i`-th key to `i`. -/
def idxInv (m : GMap GoString w64) (ks : List GoString) : Prop :=
  ∀ k, m.lookup k = if k ∈ ks then some (W64 (ks.idxOf k)) else none

theorem idxInv_empty : idxInv (∅ : GMap GoString w64) [] := by
  intro k; simp

theorem idxInv_insert (m : GMap GoString w64) (ks : List GoString) (k : GoString)
    (h : idxInv m ks) (hk : k ∉ ks) :
    idxInv (GMap.insert k (W64 ks.length) m) (ks ++ [k]) := by
  intro k'
  rw [show (GMap.insert k (W64 ks.length) m).lookup k' =
    if k = k' then some (W64 ks.length) else m.lookup k' from rfl, h k']
  by_cases e : k = k'
  · subst e; simp [hk, List.idxOf_append]
  · have : k' ≠ k := Ne.symm e
    by_cases hm : k' ∈ ks
    · simp [e, hm, List.idxOf_append]
    · simp [e, hm, this]

theorem partOf_snoc (ops : List Operation) (o : Operation) (k : GoString) :
    partOf (ops ++ [o]) k = if inKey o = k then partOf ops k ++ [o] else partOf ops k := by
  unfold partOf
  rw [List.filter_append]
  by_cases h : inKey o = k <;> simp [h]

/-- The parts after one more operation `o` whose key is `keysOf ops`'s `i`-th: that part grows. -/
theorem parts_snoc_at (ops : List Operation) (o : Operation) (i : Nat)
    (hi : (keysOf ops)[i]? = some (inKey o)) :
    (keysOf ops).map (partOf (ops ++ [o])) =
      ((keysOf ops).map (partOf ops)).set i (partOf ops (inKey o) ++ [o]) := by
  apply List.ext_getElem?
  intro n
  simp only [List.getElem?_map, List.getElem?_set]
  have hnd := keysOf_nodup ops
  by_cases hn : i = n
  · subst hn
    have hlt : i < (keysOf ops).length := (List.getElem?_eq_some_iff.1 hi).1
    have he : (keysOf ops)[i] = inKey o := (List.getElem?_eq_some_iff.1 hi).2
    simp [hi, hlt, partOf_snoc, he]
  · simp only [hn, if_false, List.getElem?_map]
    cases hk : (keysOf ops)[n]? with
    | none => rfl
    | some k =>
      simp only [Option.map_some, partOf_snoc]
      have : ¬ inKey o = k := by
        intro he; subst he
        obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hi
        obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 hk
        exact hn ((List.Nodup.getElem_inj hnd (hi := h1) (hj := h3)).1 (h2.trans h4.symm))
      simp [this]

/-- The operation's input key, when the input is a boxed `Input`. -/
theorem inKeyOf_box (x : Input)
    (hinj : Function.Injective (intoVal (V := Input))) :
    inKeyOf (interface.mkOk Input.ty #x) = x.Key' := by
  have h : ∃ y : Input, interface.mkOk Input.ty #x = interface.mkOk Input.ty #y := ⟨x, rfl⟩
  unfold inKeyOf
  rw [dif_pos h]
  have hs := h.choose_spec
  have := (GoInterfaceOk.mk.inj (GoInterface.ok.inj hs)).2
  exact (congrArg Input.Key' (hinj this)).symm

end pure

/-! ## Injectivity of the boxes -/

section inj
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

/-- Two values with a field's deterministic projection have equal projections. -/
theorem proj_eq {t : Tag} {f : GoInstruction} {a b : val} {ea eb : Expr}
    (ha : go.IsGoStepPureDetTagged t f a ea) (hb : go.IsGoStepPureDetTagged t f b eb)
    (h : a = b) : ea = eb := by
  have h1 := ha.isGoStep_det_internal.isGoStep_pure_det
  have h2 := hb.isGoStep_det_internal.isGoStep_pure_det
  subst h
  rw [h2] at h1
  exact cast (congrFun h1 eb) rfl

include sem package_sem in
theorem Input_intoVal_inj : Function.Injective (intoVal (V := Input)) := by
  intro x y h
  have h : (#x : val) = #y := h
  have e1 := go.intoVal_inj (Expr.Val.inj
    (proj_eq (Input.TypeAssumptions.get_Kind x) (Input.TypeAssumptions.get_Kind y) h))
  have e2 := go.intoVal_inj (Expr.Val.inj
    (proj_eq (Input.TypeAssumptions.get_Key x) (Input.TypeAssumptions.get_Key y) h))
  have e3 := go.intoVal_inj (Expr.Val.inj
    (proj_eq (Input.TypeAssumptions.get_Val x) (Input.TypeAssumptions.get_Val y) h))
  have e4 := go.intoVal_inj (Expr.Val.inj
    (proj_eq (Input.TypeAssumptions.get_TTL x) (Input.TypeAssumptions.get_TTL y) h))
  have e5 := go.intoVal_inj (Expr.Val.inj
    (proj_eq (Input.TypeAssumptions.get_Wait x) (Input.TypeAssumptions.get_Wait y) h))
  cases x; cases y; simp_all

include sem package_sem in
theorem Output_intoVal_inj : Function.Injective (intoVal (V := Output)) := by
  intro x y h
  have h : (#x : val) = #y := h
  have e1 := GoGlobalContext.intoVal_inj_bool (Expr.Val.inj
    (proj_eq (Output.TypeAssumptions.get_Unknown x) (Output.TypeAssumptions.get_Unknown y) h))
  have e2 := go.intoVal_inj (Expr.Val.inj
    (proj_eq (Output.TypeAssumptions.get_Ev x) (Output.TypeAssumptions.get_Ev y) h))
  have e3 := go.intoVal_inj (Expr.Val.inj
    (proj_eq (Output.TypeAssumptions.get_Val x) (Output.TypeAssumptions.get_Val y) h))
  cases x; cases y; simp_all

include sem package_sem in
theorem ltDec_box (x : Input) (y : Output) : ltDec (boxIn x, boxOut y) = some (x, y) := by
  have h : ∃ p : Input × Output, (boxIn x, boxOut y) = (boxIn p.1, boxOut p.2) := ⟨(x, y), rfl⟩
  unfold ltDec
  rw [dif_pos h]
  have hs : (boxIn x, boxOut y) = (boxIn h.choose.1, boxOut h.choose.2) := h.choose_spec
  have h1 := (GoInterfaceOk.mk.inj (GoInterface.ok.inj (congrArg Prod.fst hs))).2
  have h2 := (GoInterfaceOk.mk.inj (GoInterface.ok.inj (congrArg Prod.snd hs))).2
  have e : h.choose = (x, y) :=
    Prod.ext (Input_intoVal_inj (sem := sem) (package_sem := package_sem) h1).symm
      (Output_intoVal_inj (sem := sem) (package_sem := package_sem) h2).symm
  rw [e]

include sem package_sem in
theorem ltM_step_box (s : LtSt) (x : Input) (y : Output) :
    ltM.step s (boxIn x, boxOut y) = ltStep s x y := by
  simp only [ltM, ltDec_box (sem := sem) (package_sem := package_sem), Option.bind_some]

include sem package_sem in
/-- A part of a history of boxed operations is the history's restriction to its key. -/
theorem histOf_partOf (ops : List Operation)
    (hops : ∀ o ∈ ops, ∃ x y, o.Input' = boxIn x ∧ o.Output' = boxOut y) (k : GoString) :
    histOf (partOf ops k) = restrict ltKey k (histOf ops) := by
  unfold histOf partOf restrict
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro o ho
  obtain ⟨x, y, hx, hy⟩ := hops o ho
  simp only [Function.comp, atKey, opOf, ltKey, hx, hy, ltDec_box (sem := sem) (package_sem := package_sem),
    Option.map_some, Option.some.injEq, inKey,
    inKeyOf_box x (Input_intoVal_inj (sem := sem) (package_sem := package_sem))]

end inj

/-! ## The state values -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

/-- The state slice `sl`, boxed (`any([]reg(sl))`). -/
abbrev boxSt (sl : GoSlice) : GoInterface := interface.mkOk (go.GoType.SliceType reg.ty) #sl

/-- A Go register holds the key and register `p` (its `pend` read-only). -/
def regHold (r : reg) (p : GoString × Reg) : IProp GF :=
  iprop(⌜r.key' = p.1 ∧ r.cur' = p.2.cur⌝ ∗ r.pend' ↦*□ p.2.pend)

instance regHold_persistent (r : reg) (p : GoString × Reg) : Persistent (regHold (GF := GF) r p) := by
  unfold regHold; infer_instance

/-- Go registers hold the registers `ps`. -/
def regsHold (rs : List reg) (ps : List (GoString × Reg)) : IProp GF :=
  iprop([∗list] r;p ∈ rs;ps, regHold r p)

instance regsHold_persistent (rs : List reg) (ps : List (GoString × Reg)) :
    Persistent (regsHold (GF := GF) rs ps) := by
  unfold regsHold; infer_instance

/-- **A state value** (see the file header). -/
def stRep (n : Nat) (v : GoInterface) (s : LtSt) : IProp GF :=
  iprop(∃ (sl : GoSlice) (rs : List reg) (ps : List (GoString × Reg)),
    ⌜v = boxSt sl ∧ s = absOf ps ∧ rs.length ≤ n ∧ ∀ p ∈ ps, p.2.pend.length ≤ n⌝ ∗
    sl ↦*□ rs ∗ regsHold rs ps)

instance stRep_persistent (n : Nat) (v : GoInterface) (s : LtSt) :
    Persistent (stRep (GF := GF) n v s) := by
  unfold stRep; infer_instance

/-- **The model's specification**, over the keys `ks` (see the file header). -/
def ltS (ks : List GoString) : ModelSpec GF LtSt where
  M := ltM
  rep := stRep
  ioOk i o := iprop(⌜∃ x y, i = boxIn x ∧ o = boxOut y ∧ x.Key' ∈ ks⌝)
  ioOk_pers _ _ := by infer_instance

/-- What `ioOk` says of an operation. -/
def ioP (ks : List GoString) (o : Operation) : Prop :=
  ∃ x y, o.Input' = boxIn x ∧ o.Output' = boxOut y ∧ x.Key' ∈ ks

/-- `opsIoOk` is pure. -/
theorem opsIoOk_iff (ks : List GoString) (ops : List Operation) :
    opsIoOk (ltS (GF := GF) ks) ops ⊣⊢ ⌜∀ o ∈ ops, ioP ks o⌝ := by
  unfold opsIoOk
  simp only [ltS]
  refine (BigSepL.bigSepL_pure (PROP := IProp GF)).trans ⟨pure_mono ?_, pure_mono ?_⟩
  · intro h o ho
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ho
    exact h i o hi
  · intro h i o hi
    exact h o (List.mem_of_getElem? hi)

theorem regsHold_nil : ⊢ regsHold (GF := GF) [] [] := by
  unfold regsHold
  iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2
  iempintro

theorem regsHold_cons (r : reg) (rs : List reg) (p : GoString × Reg) (ps : List (GoString × Reg)) :
    regsHold (GF := GF) (r :: rs) (p :: ps) ⊣⊢ regHold r p ∗ regsHold rs ps := by
  unfold regsHold
  exact BigSepL2.bigSepL2_cons

theorem regsHold_cons_inv (r : reg) (rs : List reg) (ps : List (GoString × Reg)) :
    regsHold (GF := GF) (r :: rs) ps ⊢
      ∃ p ps', ⌜ps = p :: ps'⌝ ∗ regHold r p ∗ regsHold rs ps' := by
  unfold regsHold
  iintro H
  icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H with ⟨%p, %ps', %he, H1, H2⟩
  iexists p, ps'
  iframe
  ipureintro; exact he

theorem regsHold_nil_inv (ps : List (GoString × Reg)) :
    regsHold (GF := GF) [] ps ⊢ ⌜ps = []⌝ := by
  unfold regsHold
  exact BigSepL2.bigSepL2_nil_inv_left

/-- The registers' keys. -/
theorem regsHold_keys (rs : List reg) :
    ∀ ps, regsHold (GF := GF) rs ps ⊢ ⌜rs.map (·.key') = ps.map (·.1)⌝ := by
  induction rs with
  | nil =>
    intro ps
    iintro H
    ihave %h := regsHold_nil_inv ps $$ H
    ipureintro; simp [h]
  | cons r rs ih =>
    intro ps
    iintro H
    icases regsHold_cons_inv r rs ps $$ H with ⟨%p, %ps', %he, Hr, Hrs⟩
    subst he
    iunfold regHold at Hr
    icases Hr with ⟨%hr, -⟩
    ihave %h := ih ps' $$ Hrs
    ipureintro; simp [h, hr.1]

/-- **`lookup`'s register holds the state's register** of its key. -/
theorem regsHold_lookup (rs : List reg) (k : GoString) :
    ∀ ps, regsHold (GF := GF) rs ps ⊢
      ⌜(lookupL rs k).key' = k ∧ (lookupL rs k).cur' = (absOf ps k).cur⌝ ∗
      (lookupL rs k).pend' ↦*□ (absOf ps k).pend := by
  induction rs with
  | nil =>
    intro ps
    iintro H
    ihave %h := regsHold_nil_inv ps $$ H
    subst h
    ihave Hn := ownSlice_nil (V := GoString) (GF := GF) DFrac.discard
    isplitr
    · ipureintro; simp [lookupL, absOf, Reg.init]
    · simp only [lookupL, absOf, List.find?_nil, Option.getD_none, Option.map_none, Reg.init]
      iexact Hn
  | cons r rs ih =>
    intro ps
    iintro H
    icases regsHold_cons_inv r rs ps $$ H with ⟨%p, %ps', %he, Hr, Hrs⟩
    subst he
    by_cases hk : r.key' = k
    · iunfold regHold at Hr
      icases Hr with ⟨%hr, Hp⟩
      have hp : p.1 = k := hr.1 ▸ hk
      simp only [lookupL, absOf, List.find?_cons, hk, hp, decide_true, Option.getD_some,
        Option.map_some]
      isplitr
      · ipureintro; simp [hr.2]
      · iexact Hp
    · iunfold regHold at Hr
      icases Hr with ⟨%hr, -⟩
      have hp : ¬ p.1 = k := fun h => hk (hr.1.trans h)
      have h1 : lookupL (r :: rs) k = lookupL rs k := by
        simp [lookupL, List.find?_cons, hk]
      have h2 : absOf (p :: ps') k = absOf ps' k := by
        simp [absOf, List.find?_cons, hp]
      rw [h1, h2]
      iapply ih ps'
      iexact Hrs

theorem regsHold_map (rs : List reg) (r : reg) (k : GoString) (R : Reg) :
    ∀ ps, regHold (GF := GF) r (k, R) ∗ regsHold rs ps ⊢
      regsHold (rs.map (fun x => if x.key' = r.key' then r else x))
        (ps.map (fun p => if p.1 = k then (k, R) else p)) := by
  induction rs with
  | nil =>
    intro ps
    iintro ⟨-, H⟩
    ihave %h := regsHold_nil_inv ps $$ H
    subst h
    simp only [List.map_nil]
    iapply regsHold_nil
  | cons x rs ih =>
    intro ps
    iintro ⟨#Hr, H⟩
    icases regsHold_cons_inv x rs ps $$ H with ⟨%p, %ps', %he, Hx, Hrs⟩
    subst he
    simp only [List.map_cons]
    iapply (regsHold_cons _ _ _ _).2
    ihave #Hr0 := Hr
    iunfold regHold at Hr0 Hx
    icases Hr0 with ⟨%hr, -⟩
    icases Hx with ⟨%hx, Hxp⟩
    isplitl [Hxp]
    · by_cases h : x.key' = r.key'
      · have hp : p.1 = k := by rw [← hx.1, h, hr.1]
        simp only [h, hp, if_true]
        iexact Hr
      · have hp : ¬ p.1 = k := by intro hp; apply h; rw [hx.1, hp]; exact hr.1.symm
        simp only [h, hp, if_false]
        iunfold regHold
        isplitr
        · ipureintro; exact hx
        · iexact Hxp
    · iapply ih ps'
      isplitl []
      · iexact Hr
      · iexact Hrs

/-- **`setReg`'s registers hold `setRegP`'s.** -/
theorem regsHold_setReg (rs : List reg) (ps : List (GoString × Reg)) (r : reg) (k : GoString)
    (R : Reg) :
    regsHold (GF := GF) rs ps ∗ regHold r (k, R) ⊢ regsHold (setRegL rs r) (setRegP ps k R) := by
  iintro ⟨#H, #Hr⟩
  ihave %hkeys := regsHold_keys rs ps $$ H
  ihave #Hr0 := Hr
  iunfold regHold at Hr0
  icases Hr0 with ⟨%hr, -⟩
  have hany : rs.any (fun x => decide (x.key' = r.key')) = ps.any (fun p => decide (p.1 = k)) := by
    have h1 : rs.any (fun x => decide (x.key' = r.key')) =
        (rs.map (·.key')).any (fun a => decide (a = r.key')) := by rw [List.any_map]; rfl
    have h2 : ps.any (fun p => decide (p.1 = k)) =
        (ps.map (·.1)).any (fun a => decide (a = k)) := by rw [List.any_map]; rfl
    rw [h1, h2, hkeys, hr.1]
  have hlen : rs.length = ps.length := by
    have := congrArg List.length hkeys; simpa using this
  unfold setRegL setRegP
  rw [hany]
  unfold regsHold
  iapply (BigSepL2.bigSepL2_append (PROP := IProp GF) (Or.inl (by simp [hlen]))).2
  isplitl []
  · ihave Hm := regsHold_map rs r k R ps $$ [Hr H]
    · isplitl []
      · iexact Hr
      · iunfold regsHold; iexact H
    iunfold regsHold at Hm
    iexact Hm
  · split
    · iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2
      iempintro
    · iapply (BigSepL2.bigSepL2_singleton (PROP := IProp GF)).2
      iexact Hr

end defs

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming
end Perennial
