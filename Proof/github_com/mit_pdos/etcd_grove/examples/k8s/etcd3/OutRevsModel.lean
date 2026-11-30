/-
Lean-first (no Rocq counterpart).

# k8setcd3: the model's answers name only revisions below the store's next (K10-24)

`OutRevsBelow B x y` (`Calls.lean`) of the store model's answers, the pure half of `Serve.spec`'s
`OutRevsBelow storeRevBound` (K10-21's plan, item 2):

- `outRevsBelow_of_fields`: an answer with no list and no watch events whose four revision fields
  (`RV`, `ErrRV`, `ListRV`, `rvOfMsg` of its message) are below `B`, and whose message, if a failed
  resource-version precondition's, names an object below `B`, has every clause;
- `outRevsBelow_kStep`: on a store state whose items' revisions are at most its own, the answer to
  any input (`kStep`) names only revisions below `ks.rv + 2`;
- `outRevsBelow_lOut` (K10-27): a list's answer at a store state whose revisions are below `B` (its items'
  revisions through `encItemsL_rvs_eq`, the item count from `kvKeysShortP regP`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Calls
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.InvP

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris k8s
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj item)

section pure
variable [GooseExts]

/-- `rvOfMsg` of the empty message is `0`. -/
theorem rvOfMsgL_nil : rvOfMsgL [] = 0 := by
  simp only [rvOfMsgL, rvFindL, List.length_nil, List.range_zero, List.find?_nil, ite_self]

/-- A precondition message is never empty. -/
theorem preMsgL_ne_nil (x : Input) (o : Obj) : preMsgL x o ≠ [] := by
  unfold preMsgL; split <;> simp

/-- **An answer with no list and no watch events** whose revision fields are below `B` names only
revisions below `B`. -/
theorem outRevsBelow_of_fields (B : Nat) (x : Input) (y : Output)
    (hit : y.Items' = []) (hev : y.WEvents' = [])
    (hrv : uint.nat y.RV' < B) (herv : uint.nat y.ErrRV' < B) (hlrv : uint.nat y.ListRV' < B)
    (hpm : ∀ o : Obj, y.ErrMsg' = preMsgL x o → (x.HasPreUID' && !decide (x.PreUID' = o.UID')) = false →
      uint.nat o.ResourceVersion' < B)
    (hmsg : uint.nat (rvOfMsgL y.ErrMsg') < B) : OutRevsBelow B x y := by
  refine ⟨hrv, fun _ _ evs hd e he _ => ?_, fun _ => ⟨herv, hlrv, fun _ _ os hos o ho => ?_,
    hpm, hmsg, fun _ _ os hos o ho => ?_⟩⟩
  · rw [hev] at hd; simp [decWEventsL] at hd; subst hd; simp at he
  · rw [hit] at hos
    cases os with
    | nil => simp at ho
    | cons o' os' =>
      exfalso; rw [encItemsL_eq] at hos
      simp [encItemL, rvBytes] at hos
  · rw [hit] at hos; simp [decItemRVsL] at hos; subst hos; simp at ho

/-- `OutRevsBelow` is monotone in its bound. -/
theorem outRevsBelow_mono {B B' : Nat} {x : Input} {y : Output} (h : OutRevsBelow B x y) (hB : B ≤ B') :
    OutRevsBelow B' x y := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, fun a b evs hd e he ht => by have := h2 a b evs hd e he ht; omega, fun hk => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h3 hk
  exact ⟨by omega, by omega, fun a b os ho o hm => by have := a3 a b os ho o hm; omega,
    fun o hm hb => by have := a4 o hm hb; omega, by omega,
    fun a b os ho o hm => by have := a6 a b os ho o hm; omega⟩

/-- `uint.nat` of a small natural number's word. -/
theorem uint_nat_w64_nat (r : Nat) (h : r < 2 ^ 64) : uint.nat (W64 (r : Int)) = r := by
  simp only [W64]; word

/-- **A failed precondition's message is `preMsg`'s** of the object at its revision. -/
theorem preD_msg (x : Input) (o : DObj) (r : Nat) (hp : (preD x) o r = false) :
    (preD x).msg o r = preMsgL x (o.toObj (W64 (r : Int))) := by
  simp only [preD, ObjCodec.preF, driverCodec, KPre.failMsg, kpreOf, preMsgL, DObj.toObj,
    ObjCodec.preOk, KPre.ok] at hp ⊢
  by_cases h1 : x.HasPreUID' = true <;> by_cases h3 : x.HasPreRV' = true <;>
    by_cases h2 : x.PreUID' = o.uid <;> simp_all

/-- What a precondition message must satisfy for an answer carrying it to name only revisions below
`B`: `rvOfMsg` of it is below `B`, and so is the object it names on the resource-version branch. -/
def MsgBelow (B : Nat) (x : Input) (m : GoString) : Prop :=
  uint.nat (rvOfMsgL m) < B ∧
  ∀ o : Obj, m = preMsgL x o → (x.HasPreUID' && !decide (x.PreUID' = o.UID')) = false →
    uint.nat o.ResourceVersion' < B

/-- **A failed precondition's message names only revisions below `B`** when the object's revision is
(any precondition string: `rvOfMsgL_preMsgL_cases`, `preMsgL_rv_eq`). -/
theorem msgBelow_preD (x : Input) (o : DObj) (r B : Nat) (hp : (preD x) o r = false)
    (hr : r < B) (h64 : r < 2 ^ 64) : MsgBelow B x ((preD x).msg o r) := by
  rw [preD_msg x o r hp]
  refine ⟨?_, fun o' hm hb' => ?_⟩
  · rcases rvOfMsgL_preMsgL_cases x (o.toObj (W64 (r : Int))) with h | h <;> rw [h]
    · have : 0 < B := by omega
      word
    · rw [uint_nat_w64_nat r h64]; exact hr
  · have hb : (x.HasPreUID' && !decide (x.PreUID' = (o.toObj (W64 (r : Int))).UID')) = false := by
      cases hc : (x.HasPreUID' && !decide (x.PreUID' = (o.toObj (W64 (r : Int))).UID'))
      · rfl
      · exfalso
        apply not_preRVHead_uid x _ hc
        rw [hm, preMsgL_rv_app x o' hb']; exact List.prefix_append _ _
    rw [(preMsgL_rv_eq x _ o' hm hb).2, uint_nat_w64_nat r h64]; exact hr

/-- The answer of a store response whose revisions are below `B` (`B ≤ 2^64`). -/
def RespBelow {E : Type} (B : Nat) (x : Input) : KResp DObj E → Prop
  | .obj _ rv => rv < B
  | .err (.notFound _ rv) => rv < B
  | .err (.invalidObj _ m) => MsgBelow B x m
  | _ => True

theorem outRevsBelow_outOf {E : Type} (x : Input) (B : Nat) (r : KResp DObj E) (hB : B ≤ 2 ^ 64)
    (hB0 : 0 < B) (hr : RespBelow B x r) :
    OutRevsBelow B x (outOf r) := by
  have h0 : uint.nat (W64 0) < B := by word
  have hm0 : uint.nat (rvOfMsgL []) < B := by rw [rvOfMsgL_nil]; exact h0
  have hp0 : ∀ o : Obj, ([] : GoString) = preMsgL x o →
      (x.HasPreUID' && !decide (x.PreUID' = o.UID')) = false → uint.nat o.ResourceVersion' < B :=
    fun o h _ => absurd h.symm (preMsgL_ne_nil x o)
  rcases r with ⟨o, rv⟩ | _ | ⟨e⟩
  · simp only [RespBelow] at hr
    exact outRevsBelow_of_fields B x _ rfl rfl
      (by simp only [outOf, objOutL]; rw [uint_nat_w64_nat rv (by omega)]; exact hr)
      h0 h0 hp0 hm0
  · exact outRevsBelow_of_fields B x _ rfl rfl h0 h0 h0 hp0 hm0
  · rcases e with ⟨k, rv⟩ | ⟨k⟩ | _ | ⟨_, _⟩ | ⟨k, m⟩ | ⟨_⟩ <;> simp only [RespBelow] at hr
    · exact outRevsBelow_of_fields B x _ rfl rfl h0
        (by simp only [outOf, errOutL]; rw [uint_nat_w64_nat rv (by omega)]; exact hr) h0 hp0 hm0
    all_goals first
      | exact outRevsBelow_of_fields B x _ rfl rfl h0 h0 h0 hp0 hm0
      | exact outRevsBelow_of_fields B x _ rfl rfl h0 h0 h0 hr.2 hr.1

/-- **The model's answer names only revisions below the next one** (K10-21's plan, item 2): on a store
state whose items' revisions are at most its own, the answer to any input. -/
theorem outRevsBelow_kStep (eD eU : GoInterface) (x : Input) (ks : KSt DObj) (hrv : ks.rv + 1 < 2 ^ 64)
    (hits : ∀ k it, ks.items k = some it → it.rv ≤ ks.rv) :
    OutRevsBelow (ks.rv + 2) x (kStep eD eU x ks).2 := by
  have hB : ks.rv + 2 ≤ 2 ^ 64 := by omega
  unfold kStep
  have hR : ∀ {E : Type} (r : KResp DObj E), RespBelow (ks.rv + 2) x r →
      OutRevsBelow (ks.rv + 2) x (outOf r) := fun r h => outRevsBelow_outOf x _ r hB (by omega) h
  have cur_le : ∀ {k ign z o r}, ks.current k ign z = some (o, r) → r ≤ ks.rv := by
    intro k ign z o r h
    unfold KSt.current at h
    split at h
    · cases h; exact hits _ _ ‹_›
    · split at h
      · cases h; omega
      · cases h
  by_cases h0 : x.Kind' = W64 0
  · simp only [h0, ↓reduceIte]; apply hR; unfold KSt.create
    repeat' split
    all_goals (simp only [RespBelow]; try omega)
  by_cases h1 : x.Kind' = W64 1
  · simp only [h1, ↓reduceIte]; apply hR; unfold KSt.delete
    repeat' split
    all_goals simp only [RespBelow]
    all_goals first
    | omega
    | exact msgBelow_preD x _ _ _ ‹_› (by have := hits _ _ ‹_›; omega)
        (by have := hits _ _ ‹_›; omega)
  by_cases h2 : x.Kind' = W64 2
  · simp only [h2, ↓reduceIte]; apply hR; unfold KSt.update
    repeat' split
    all_goals simp only [RespBelow]
    all_goals first
    | omega
    | (have := hits _ _ ‹ks.items _ = some _›; omega)
    | exact msgBelow_preD x _ _ _ ‹_› (by have := cur_le ‹_›; omega)
        (by have := cur_le ‹_›; omega)
  simp only [h0, h1, h2, ↓reduceIte]; apply hR; unfold KSt.get
  repeat' split
  all_goals simp only [RespBelow]
  all_goals first
    | omega
    | (have := hits _ _ ‹_›; omega)

/-- **The model's answer names only revisions up to its next state's** (K10-25): a write that takes
effect answers at the new revision, every other answer at or below the old one; so on a step that
leaves the state unchanged (a read, a declined write) the bound is the state's revision plus one. -/
theorem outRevsBelow_kStep_next (eD eU : GoInterface) (x : Input) (ks : KSt DObj) (hrv : ks.rv + 1 < 2 ^ 64)
    (hits : ∀ k it, ks.items k = some it → it.rv ≤ ks.rv) :
    OutRevsBelow ((kStep eD eU x ks).1.rv + 1) x (kStep eD eU x ks).2 := by
  have hR : ∀ {E : Type} (s : KSt DObj) (r : KResp DObj E), s.rv ≤ ks.rv + 1 →
      RespBelow (s.rv + 1) x r → OutRevsBelow (s.rv + 1) x (outOf r) :=
    fun s r hs h => outRevsBelow_outOf x _ r (by omega) (by omega) h
  have cur_le : ∀ {k ign z o r}, ks.current k ign z = some (o, r) → r ≤ ks.rv := by
    intro k ign z o r h
    unfold KSt.current at h
    split at h
    · cases h; exact hits _ _ ‹_›
    · split at h
      · cases h; omega
      · cases h
  unfold kStep
  by_cases h0 : x.Kind' = W64 0
  · simp only [h0, ↓reduceIte]; apply hR <;> unfold KSt.create
    all_goals (repeat' split)
    all_goals (simp only [RespBelow]; try omega)
  by_cases h1 : x.Kind' = W64 1
  · simp only [h0, ↓reduceIte]; simp only [h1, ↓reduceIte]; apply hR <;> unfold KSt.delete
    all_goals (repeat' split)
    all_goals simp only [RespBelow]
    all_goals first
    | omega
    | exact msgBelow_preD x _ _ _ ‹_› (by have := hits _ _ ‹_›; omega)
        (by have := hits _ _ ‹_›; omega)
  by_cases h2 : x.Kind' = W64 2
  · simp only [h0, h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; apply hR <;> unfold KSt.update
    all_goals (repeat' split)
    all_goals simp only [RespBelow]
    all_goals first
    | omega
    | (have := hits _ _ ‹ks.items _ = some _›; omega)
    | exact msgBelow_preD x _ _ _ ‹_› (by have := cur_le ‹_›; omega)
        (by have := cur_le ‹_›; omega)
  simp only [h0, h1, h2, ↓reduceIte]; apply hR
  · omega
  unfold KSt.get
  repeat' split
  all_goals simp only [RespBelow]
  all_goals first
    | omega
    | (have := hits _ _ ‹_›; omega)

/-- **An unknown input's answer** (`otherL`) names only revisions below any positive `B` (K10-27, (e)). -/
theorem outRevsBelow_otherL (B : Nat) (x : Input) (hB : 0 < B) : OutRevsBelow B x otherL := by
  have h0 : uint.nat (W64 0) < B := by word
  exact outRevsBelow_of_fields B x _ rfl rfl h0 h0 h0
    (fun o h _ => absurd h.symm (preMsgL_ne_nil x o)) (by rw [show otherL.ErrMsg' = [] from rfl, rvOfMsgL_nil]; exact h0)

/-- **A list above the store's revision** (`tooLargeL`) names only revisions below any positive `B`. -/
theorem outRevsBelow_tooLargeL (B : Nat) (x : Input) (hB : 0 < B) : OutRevsBelow B x tooLargeL := by
  have h0 : uint.nat (W64 0) < B := by word
  exact outRevsBelow_of_fields B x _ rfl rfl h0 h0 h0
    (fun o h _ => absurd h.symm (preMsgL_ne_nil x o)) (by rw [show tooLargeL.ErrMsg' = [] from rfl, rvOfMsgL_nil]; exact h0)

end pure

section abs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- On a well-formed state, every item's revision is at most the state's (`KWf`'s mod revisions). -/
theorem abs_items_rv_le (c : StoreCfg GF DObj) (σ : KVState) (h : kvWf c σ) :
    ∀ k it, (c.abs σ).items k = some it → it.rv ≤ (c.abs σ).rv := by
  intro k it hk
  obtain ⟨-, -, hmod, -⟩ := h
  simp only [StoreCfg.abs, absK] at hk ⊢
  split at hk
  · cases hv : (linkv.absSt σ).kv k with
    | none => rw [hv] at hk; cases hk
    | some v =>
      rw [hv] at hk
      simp only [Option.bind_some, itemOf, Option.map_eq_some_iff] at hk
      obtain ⟨oc, -, rfl⟩ := hk
      exact (hmod k v hv).2
  · cases hk

/-- **The answer to `x` at a firing's state names only revisions below `B`**, given the state's next
revision is (K10-21's plan, items 1-2; any precondition string, K10-25). -/
theorem outRevsBelow_kStep_abs (c : StoreCfg GF DObj) (σ : KVState) (eD eU : GoInterface) (x : Input)
    (B : Nat) (hwf : kvWf c σ) (hB : (c.abs σ).rv + 2 ≤ B) (h64 : B ≤ 2 ^ 64) :
    OutRevsBelow B x (kStep eD eU x (c.abs σ)).2 :=
  outRevsBelow_mono (outRevsBelow_kStep eD eU x (c.abs σ) (by omega) (abs_items_rv_le c σ hwf)) hB

/-- **The answer to `x` at a firing's state names only revisions up to the state after it** (K10-25): for
`σ'` the state the firing leaves (its abstraction the model's next state: `σ` itself for a read or a
declined write, `kvOpStep op σ` for a write), every revision of the answer is at most `σ'.rev`. -/
theorem outRevsBelow_kStep_post (c : StoreCfg GF DObj) (σ σ' : KVState) (eD eU : GoInterface) (x : Input)
    (B : Nat) (hwf : kvWf c σ) (hrv : σ.rev + 1 < 2 ^ 64)
    (habs : c.abs σ' = (kStep eD eU x (c.abs σ)).1) (hB : σ'.rev + 1 ≤ B) :
    OutRevsBelow B x (kStep eD eU x (c.abs σ)).2 := by
  have h := outRevsBelow_kStep_next eD eU x (c.abs σ) (by simpa [StoreCfg.abs, absK, linkv.absSt] using hrv)
    (abs_items_rv_le c σ hwf)
  rw [← habs] at h
  refine outRevsBelow_mono h ?_
  simpa [StoreCfg.abs, absK, linkv.absSt] using hB

/-! ## A list's answer (K10-27) -/

/-- One item's encoding is self-delimiting when each encoding's length fits a word: the resource versions
agree, and so do the rests (`Codec.encItemL_prefix` without `itemOk`). -/
theorem encItemL_prefix_rv (a b : Obj) (ra rb : GoString) (ha : (encodeWith tagV1 a).length < 2 ^ 64)
    (hb : (encodeWith tagV1 b).length < 2 ^ 64) (h : encItemL a ++ ra = encItemL b ++ rb) :
    a.ResourceVersion' = b.ResourceVersion' ∧ ra = rb := by
  have hlen : ∀ o : Obj, (encodeWith tagV1 o).length < 2 ^ 64 →
      (W64 ((encodeWith tagV1 o).length : Int)).toNat = (encodeWith tagV1 o).length := by
    intro o ho; simp only [W64, BitVec.toNat_ofInt]; omega
  unfold encItemL at h
  simp only [List.append_assoc] at h
  have h1 := congrArg (List.take 8) h
  rw [List.take_left' (rvBytes_length _), List.take_left' (rvBytes_length _)] at h1
  have hrv := rvBytes_inj _ _ h1
  have h2 := congrArg (List.drop 8) h
  rw [List.drop_left' (rvBytes_length _), List.drop_left' (rvBytes_length _)] at h2
  have h3 := congrArg (List.take 8) h2
  rw [List.take_left' (rvBytes_length _), List.take_left' (rvBytes_length _)] at h3
  have hn := congrArg BitVec.toNat (rvBytes_inj _ _ h3)
  rw [hlen a ha, hlen b hb] at hn
  have h4 := congrArg (List.drop 8) h2
  rw [List.drop_left' (rvBytes_length _), List.drop_left' (rvBytes_length _)] at h4
  have he : encodeWith tagV1 a = encodeWith tagV1 b := by
    have := congrArg (List.take (encodeWith tagV1 a).length) h4
    rw [List.take_left' rfl, hn, List.take_left' rfl] at this
    exact this
  refine ⟨hrv, ?_⟩
  rw [he] at h4; exact List.append_cancel_left h4

/-- **Two item lists with one encoding have the same resource versions**, when the encoding fits a word
(any lists, not only `itemOk` ones: `OutRevsBelow`'s items clause). -/
theorem encItemsL_rvs_eq (xs ys : List Obj) (h : encItemsL xs = encItemsL ys)
    (hl : (encItemsL xs).length < 2 ^ 64) :
    xs.map (·.ResourceVersion') = ys.map (·.ResourceVersion') := by
  have hl' : (encItemsL ys).length < 2 ^ 64 := h ▸ hl
  simp only [encItemsL_eq] at h hl hl'
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys => simp [encItemL] at h; exact absurd h.1 (by simp [rvBytes])
  | cons a xs ih =>
    cases ys with
    | nil => simp [encItemL] at h; exact absurd h.1 (by simp [rvBytes])
    | cons b ys =>
      simp only [List.map_cons, List.flatten_cons, List.length_append] at h hl hl'
      have hea : (encodeWith tagV1 a).length < 2 ^ 64 := by
        simp only [encItemL, List.length_append, rvBytes_length] at hl; omega
      have heb : (encodeWith tagV1 b).length < 2 ^ 64 := by
        simp only [encItemL, List.length_append, rvBytes_length] at hl'; omega
      obtain ⟨hr, hrest⟩ := encItemL_prefix_rv a b _ _ hea heb h
      rw [List.map_cons, List.map_cons, hr, ih ys hrest (by omega) (by omega)]

/-- An item list's encoding is at most its count times a bound on each item's. -/
theorem encItemsL_length_le (os : List Obj) (m : Nat) (h : ∀ o ∈ os, (encItemL o).length ≤ m) :
    (encItemsL os).length ≤ os.length * m := by
  rw [encItemsL_eq]
  induction os with
  | nil => simp
  | cons o os ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    have := h o (by simp)
    have := ih (fun o' ho => h o' (by simp [ho]))
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- A store object's item with a short value is short. -/
theorem encItemL_toObj_length (d : DObj) (n : w64) (hv : d.val.length ≤ 2 ^ 20) :
    (encItemL (d.toObj n)).length ≤ 2 ^ 22 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := d.fits
  simp [encItemL, rvBytes_length, encodeWith, putF, tagV1]; omega

/-- The loop keeps at most its scope's items. -/
theorem loop_items_length_le {α O : Type} (sel : O → Bool) (lim : Nat) (sc : List (List α × O)) :
    (ListModel.loop sel lim sc).items.length ≤ sc.length := by
  have : ∀ (sc : List (List α × O)) (s : ListModel.LState α O),
      (sc.foldl (ListModel.lstep sel lim) s).items.length ≤ s.items.length + sc.length := by
    intro sc
    induction sc with
    | nil => intro s; simp
    | cons ko sc ih =>
      intro s
      rw [List.foldl_cons]
      refine Nat.le_trans (ih _) ?_
      simp only [ListModel.lstep, List.length_cons]
      split <;> (try split) <;> simp <;> omega
  simpa [ListModel.loop] using this sc ⟨[], none, false, 0⟩

/-- **A list's answer names only revisions below `B`**: its items are below `B`, few and short, and so is its
list revision. -/
theorem outRevsBelow_listOutDriver (x : Input) (R : w64) (a : ListModel.LState w8 (DObj × Nat)) (B : Nat)
    (h64 : B ≤ 2 ^ 64) (hR : uint.nat R < B) (hits : ∀ p ∈ a.items, p.2 < B ∧ p.1.val.length ≤ 2 ^ 20)
    (hcnt : a.items.length < 2 ^ 41) : OutRevsBelow B x (listOutDriver x R a) := by
  have h0 : uint.nat (W64 0) < B := by word
  obtain ⟨os0, hos0⟩ : ∃ os0 : List Obj, os0 = a.items.reverse.map fun p => p.1.toObj (W64 (p.2 : Int)) :=
    ⟨_, rfl⟩
  have hos : ∀ o ∈ os0, uint.nat o.ResourceVersion' < B := by
    intro o ho
    rw [hos0] at ho
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho
    have hp := hits p (List.mem_reverse.1 hp)
    rw [uint_nat_w64_nat p.2 (by omega)]; exact hp.1
  have hl : (encItemsL os0).length < 2 ^ 64 := by
    have := encItemsL_length_le os0 (2 ^ 22) (fun o ho => by
      rw [hos0] at ho
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho
      exact encItemL_toObj_length _ _ (hits p (List.mem_reverse.1 hp)).2)
    have hlen : os0.length = a.items.length := by simp [hos0]
    rw [hlen] at this
    have : a.items.length * 2 ^ 22 < 2 ^ 41 * 2 ^ 22 := Nat.mul_lt_mul_of_pos_right hcnt (Nat.two_pow_pos 22)
    have e : (2 : Nat) ^ 41 * 2 ^ 22 < 2 ^ 64 := by decide
    omega
  have hit : ∀ os : List Obj, encItemsL os0 = encItemsL os → ∀ o ∈ os, uint.nat o.ResourceVersion' < B := by
    intro os he o ho
    have hm : o.ResourceVersion' ∈ os.map (·.ResourceVersion') := List.mem_map_of_mem ho
    rw [← encItemsL_rvs_eq os0 os he hl] at hm
    obtain ⟨o', ho', he'⟩ := List.mem_map.1 hm
    rw [← he']; exact hos o' ho'
  have hdec : ∀ ds, decItemRVsL (encItemsL os0) = some ds → ∀ o ∈ ds, uint.nat o.ResourceVersion' < B := by
    intro ds hd o ho
    obtain ⟨ds', hd', hm⟩ := decItemRVsL_encItemsL os0 hl (by rw [hd]; rfl)
    rw [hd] at hd'; cases hd'
    have hm' : o.ResourceVersion' ∈ ds.map (·.ResourceVersion') := List.mem_map_of_mem ho
    rw [hm] at hm'
    obtain ⟨o', ho', he'⟩ := List.mem_map.1 hm'
    rw [← he']; exact hos o' ho'
  have hm0 : uint.nat (rvOfMsgL []) < B := by rw [rvOfMsgL_nil]; exact h0
  have hp0 : ∀ o : Obj, ([] : GoString) = preMsgL x o →
      (x.HasPreUID' && !decide (x.PreUID' = o.UID')) = false → uint.nat o.ResourceVersion' < B :=
    fun o h _ => absurd h.symm (preMsgL_ne_nil x o)
  unfold listOutDriver
  rw [← hos0]
  split <;>
  · refine ⟨h0, fun _ _ evs hd e he _ => ?_, fun _ => ⟨h0, hR, fun _ _ => hit, hp0, hm0, fun _ _ => hdec⟩⟩
    simp [decWEventsL] at hd; subst hd; simp at he

/-- `listRevL` reads the list's resource version or the latest. -/
theorem listRevL_cases (m : GoString) (r : Bool) (lim n : w64) :
    listRevL m r lim n = n ∨ listRevL m r lim n = W64 0 := by
  unfold listRevL
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · exact .inr rfl

/-- **A list's answer at a state of the store's names only revisions below `B`** (K10-27, (c)): the state's
revisions decode with mod revisions at most their own (`kvWfHist`), few keys under `/registry/`
(`kvKeysShortP`), short values (`valsOkP`), and its revision below `B`. -/
theorem outRevsBelow_lOut (c : StoreCfg GF DObj) (x : Input) (σ : KVState) (B : Nat)
    (hwh : kvWfHist c σ) (hks : kvKeysShortP regP σ) (hv : valsOkP σ) (hB : σ.rev + 1 ≤ B)
    (h64 : B ≤ 2 ^ 63) : OutRevsBelow B x (lOut x σ) := by
  have h0 : uint.nat (W64 0) < B := by word
  have hm0 : uint.nat (rvOfMsgL []) < B := by rw [rvOfMsgL_nil]; exact h0
  have hp0 : ∀ o : Obj, ([] : GoString) = preMsgL x o →
      (x.HasPreUID' && !decide (x.PreUID' = o.UID')) = false → uint.nat o.ResourceVersion' < B :=
    fun o h _ => absurd h.symm (preMsgL_ne_nil x o)
  unfold lOut
  split
  · rename_i n k hn hk
    dsimp only
    by_cases hlt : σ.rev < uint.nat n
    · rw [if_pos hlt]
      exact outRevsBelow_of_fields B x _ rfl rfl h0 h0 h0 hp0 hm0
    rw [if_neg hlt]
    generalize hR : listRevL (matchOptL x) x.Recursive' x.Limit' n = R
    have hRle : uint.Z R ≠ 0 → uint.nat R ≤ σ.rev := by
      intro hz
      rcases listRevL_cases (matchOptL x) x.Recursive' x.Limit' n with h | h <;> rw [hR] at h
      · subst h; omega
      · subst h; simp at hz
    have hst : ∃ r ≤ σ.rev,
        (if uint.Z R = 0 then σ.store else σ.at (uint.nat R)) = σ.at r := by
      by_cases hz : uint.Z R = 0
      · exact ⟨σ.rev, Nat.le_refl _, by rw [if_pos hz]; rfl⟩
      · exact ⟨uint.nat R, hRle hz, by rw [if_neg hz]⟩
    obtain ⟨r, hr, hs⟩ := hst
    rw [hs]
    have hkp : regP <+: go!"/registry" ++ k := by
      have h := prepareKeyM_prefix go!"/registry" _ _ _ _ hk
      exact (show regP <+: go!"/registry" ++ go!"/objs" from ⟨go!"objs", rfl⟩).trans h
    apply outRevsBelow_listOutDriver x _ _ B (by omega)
    · by_cases hz : uint.Z R = 0
      · rw [if_pos hz]; rw [uint_nat_w64_nat σ.rev (by omega)]; omega
      · rw [if_neg hz]; have := hRle hz; omega
    · intro p hp
      have hm := ListModel.loop_items_mem _ _ _ _ hp
      simp only [List.mem_map, List.mem_filterMap, List.mem_filter, Option.map_eq_some_iff] at hm
      obtain ⟨⟨k', q⟩, ⟨v, ⟨hv1, hsc⟩, d, hd, hq⟩, rfl⟩ := hm
      cases hq
      have hreg : regP <+: v.key := hkp.trans (kInScope_prefix hsc)
      obtain ⟨-, hpos, hle⟩ := hwh r hr v hv1
      refine ⟨?_, hv r hr v hv1 hreg d hd⟩
      dsimp only
      rw [sint_nat_of_lt _ (by simp only [uint.Z, uint.nat] at hle ⊢; omega)]
      omega
    · refine Nat.lt_of_le_of_lt (loop_items_length_le _ _ _) (Nat.lt_of_le_of_lt ?_ (hks r hr).1)
      refine Nat.le_trans (List.length_filterMap_le _ _) ?_
      have e : (σ.at r).kvs.filter (fun v => kInScope (go!"/registry" ++ k) x.Recursive' v.key) =
          ((σ.at r).kvs.filter (fun kv => decide (regP <+: kv.key))).filter
            (fun v => kInScope (go!"/registry" ++ k) x.Recursive' v.key) := by
        rw [List.filter_filter]
        refine List.filter_congr fun v _ => ?_
        cases h : kInScope (go!"/registry" ++ k) x.Recursive' v.key
        · simp
        · simp [hkp.trans (kInScope_prefix h)]
      rw [e]; exact List.length_filter_le _ _
  · exact outRevsBelow_of_fields B x _ rfl rfl h0 h0 h0 hp0 hm0

end abs

end k8s_etcd3
end EtcdGrove
end Perennial
