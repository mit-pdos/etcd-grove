/-
Lean-first (no Rocq counterpart).

# k8setcd3: the model's answers name only revisions below the store's next (K10-24)

`OutRevsBelow B x y` (`Calls.lean`) of the store model's answers, the pure half of `Serve.spec`'s
`OutRevsBelow storeRevBound` (K10-21's plan, item 2):

- `outRevsBelow_of_fields`: an answer with no list and no watch events whose four revision fields
  (`RV`, `ErrRV`, `ListRV`, `rvOfMsg` of its message) are below `B`, and whose message, if a failed
  resource-version precondition's, names an object below `B`, has every clause;
- `outRevsBelow_kStep`: on a store state whose items' revisions are at most its own, the answer to
  any input (`kStep`) names only revisions below `ks.rv + 2`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Calls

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

end abs

end k8s_etcd3
end EtcdGrove
end Perennial
