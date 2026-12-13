/- Lean-first (no Rocq counterpart).

**`localVnode.FindSuccessors`' vocabulary** (the go-chord prover's): the closest-preceding-vnode
iterator's fields (`cpOwn`), and the facts its proof and `fixFingerTable`'s need of the sealed slots
(`isVnodeCore_small`) and of `fmt` (`strErr_argsOk_ss`).
-/
module

public import Chord.Proof.github_com.armon.go_chord.NetErr
import all Chord.Proof.github_com.armon.go_chord.Api

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

/-- **The iterator `cp` over the local vnode `lv`'s copies `succS` and `fingS`, for `key`** (owned):
its fields, its two cursors in bounds (`-1` once exhausted), and its `yielded` set. The slices'
contents are not its own: `Next` takes them. -/
def cpOwn (cp lv : Loc) (key succS fingS : GoSlice) : IProp GF :=
  iprop(∃ (si fi : w64) (ym : Loc) (m : GMap GoString Unit),
    cp.[closestPreceedingVnodeIterator, go!"key"] ↦ key ∗
    cp.[closestPreceedingVnodeIterator, go!"vn"] ↦ lv ∗
    cp.[closestPreceedingVnodeIterator, go!"successors"] ↦ succS ∗
    cp.[closestPreceedingVnodeIterator, go!"finger"] ↦ fingS ∗
    cp.[closestPreceedingVnodeIterator, go!"finger_idx"] ↦ fi ∗
    cp.[closestPreceedingVnodeIterator, go!"successor_idx"] ↦ si ∗
    cp.[closestPreceedingVnodeIterator, go!"yielded"] ↦ ym ∗ ym ↦$ m ∗
    ⌜-1 ≤ sint.Z si ∧ sint.Z si < sint.Z succS.len ∧ -1 ≤ sint.Z fi ∧ sint.Z fi < sint.Z fingS.len⌝)

/-- A vnode core's vnodes are small (H2: `isTCPOut`'s `okSmall`). -/
theorem isVnodeCore_small (ok : VnodeV → Prop) (lv : Loc) :
    isVnodeCore (GF := GF) ok lv ⊢ ⌜okSmall ok⌝ := by
  unfold isVnodeCore isRingShared isRingSharedAt isLocalTr isTCPOut
  iintro ⟨%r, -, %lt, %t, %cfg, %cv, -, -, -, -, -, %lm, -, -, ⟨%sock, %tmo, %mi, -, -, -, -, -, -, %h⟩, -⟩
  ipureintro; exact h

/-- An `ok` vnode's id is small. -/
theorem vnodePtr_small (ok : VnodeV → Prop) (hs : okSmall ok) (p : Loc) :
    vnodePtr (GF := GF) ok p ⊢ ∃ (v : github_com.armon.go_chord.Vnode) (id : List w8),
      ⌜p ≠ null ∧ id.length < 2 ^ 62⌝ ∗ p ↦□ v ∗ v.Id' ↦*□ id := by
  unfold vnodePtr
  iintro ⟨%v, %id, %hn, #Hp, #Hid, %hok⟩
  iexists v, id
  iframe Hp Hid
  ipureintro
  have := (hs _ hok).1
  exact ⟨hn, by simp at this; omega⟩

theorem argWf_string [go.string ↓u go.string] (x : GoString) : fmt.ArgWf ⟨go.string, #x⟩ :=
  ⟨fun _ => ⟨x, rfl⟩, fun h => absurd h fmt.not_isIntArgType_string, Or.inl (Or.inl rfl)⟩

theorem argWf_int (v : w64) : fmt.ArgWf (interface.mk go.int #v) :=
  ⟨fun h => by simp [go.int, go.string] at h, fun _ => ⟨_, .int v⟩,
    Or.inl (Or.inr (Or.inr (Or.inl (by simp [fmt.IsIntType]))))⟩

/-- A string and an error it can format are the arguments of a format whose two directives are
`%s` (`log.Printf("... %s. Got %s", vn.String(), err)`). -/
theorem strErr_argsOk_ss [go.string ↓u go.string] (F : GoString)
    (hF : fmt.fmtDirectives F = some [⟨W8 115, false⟩, ⟨W8 115, false⟩])
    (s : GoString) (e : GoInterface) :
    errOk (GF := GF) e ⊢
      fmt.argsOk fmt.methodVerbs F [interface.ok ⟨go.string, #s⟩, e] := by
  iintro #He
  iapply fmt.argsOk_intro hF
  unfold fmt.argsOkAt fmt.argsOkAt fmt.argsOkAt
  isplitl
  · iapply fmt.argOkAt_of_argWf
    intro ii h; cases h; exact argWf_string s
  isplitl
  · cases e with
    | nil => unfold fmt.argOkAt; itrivial
    | ok ii =>
      unfold fmt.argOkAt
      iright; iright; ileft
      isplitr
      · ipureintro
        refine ⟨by decide, rfl, ?_⟩
        intro h; exact absurd h (by decide)
      · iapply errOk_argOk $$ He
  · itrivial

/-! ### Non-nils then nils -/

/-- `l` is non-nils, then nils. -/
def shapeAB (l : List Loc) : Prop :=
  ∃ a b, l = a ++ b ∧ (∀ p ∈ a, p ≠ null) ∧ ∀ p ∈ b, p = null

theorem shapeAB_take {l : List Loc} (h : shapeAB l) (k : Nat) : shapeAB (l.take k) := by
  obtain ⟨a, b, rfl, ha, hb⟩ := h
  refine ⟨a.take k, b.take (k - a.length), List.take_append, ?_, ?_⟩
  · intro p hp; exact ha p (List.mem_of_mem_take hp)
  · intro p hp; exact hb p (List.mem_of_mem_take hp)

theorem shapeAB_drop {l : List Loc} (h : shapeAB l) (k : Nat) : shapeAB (l.drop k) := by
  obtain ⟨a, b, rfl, ha, hb⟩ := h
  refine ⟨a.drop k, b.drop (k - a.length), List.drop_append, ?_, ?_⟩
  · intro p hp; exact ha p (List.mem_of_mem_drop hp)
  · intro p hp; exact hb p (List.mem_of_mem_drop hp)

/-- The successors' shape with a non-nil first one. -/
theorem succShape_shapeAB {l : List Loc} (h : succShape l) {p : Loc} (hp : l.head? = some p)
    (hn : p ≠ null) : shapeAB l := by
  rcases h with h | h
  · rw [hp] at h; cases h; exact absurd rfl hn
  · exact h

end defs

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- The entries of a sublist (any list of members) of nil-or-`ok` pointers are nil or `ok`. -/
theorem optPtrs_sub (ok : VnodeV → Prop) (l ps : List Loc) (h : ∀ p ∈ ps, p ∈ l) :
    ([∗list] p ∈ l, optVnodePtr (GF := GF) ok p) ⊢ [∗list] p ∈ ps, optVnodePtr (GF := GF) ok p := by
  iintro #H
  iapply BigSepL.bigSepL_forall_elim
  iintro %k %x %hx
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (h x (List.mem_of_getElem? hx))
  iapply (BigSepL.bigSepL_lookup (Φ := fun _ p => optVnodePtr (GF := GF) ok p) hj) $$ H

/-- Nil-or-`ok` pointers, non-nils then nils, are a `vnPrefix`. -/
theorem vnPrefix_of_shape (ok : VnodeV → Prop) (ps : List Loc) (h : shapeAB ps) :
    ([∗list] p ∈ ps, optVnodePtr (GF := GF) ok p) ⊢ vnPrefix ok ps := by
  obtain ⟨a, b, hab, ha, hb⟩ := h
  iintro #H
  unfold vnPrefix
  iexists a, b
  isplitr
  · ipureintro; exact ⟨hab, ha, hb⟩
  ihave #Ha := optPtrs_sub ok ps a (fun p hp => by rw [hab]; exact List.mem_append_left _ hp) $$ H
  iapply BigSepL.bigSepL_forall_elim
  iintro %k %x %hx
  ihave #Hx := (BigSepL.bigSepL_lookup (Φ := fun _ p => optVnodePtr (GF := GF) ok p) hx) $$ Ha
  unfold optVnodePtr
  icases Hx with (%Hn | #Hx)
  · exact absurd Hn (ha x (List.mem_of_getElem? hx))
  · iexact Hx


/-- A `vnPrefix`'s non-nil first pointer is `ok`. -/
theorem vnPrefix_head (ok : VnodeV → Prop) (ps : List Loc) (p : Loc) (hp : ps.head? = some p)
    (hn : p ≠ null) : vnPrefix (GF := GF) ok ps ⊢ vnodePtr ok p := by
  unfold vnPrefix
  iintro ⟨%a, %b, %h, #Ha⟩
  obtain ⟨rfl, ha, hb⟩ := h
  cases a with
  | nil =>
    simp at hp
    exact absurd (hb p (List.mem_of_mem_head? hp)) hn
  | cons x xs =>
    simp at hp
    subst hp
    iapply (BigSepL.bigSepL_lookup (Φ := fun _ p => vnodePtr (GF := GF) ok p) (l := _ :: xs) (i := 0)
      rfl) $$ Ha

end laws

end github_com.armon.go_chord

end Perennial
