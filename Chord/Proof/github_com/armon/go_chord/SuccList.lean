/- Lean-first (no Rocq counterpart).

**Laws of the ordered successor list** (`succList`, `vnodeId`, `ptrsSorted`; `Api.lean`): what the
readers of a vnode's successors need of `succList` (each entry nil or `ok`, the shape `succShape`),
the empty list a new vnode starts with, and the answer of `FindSuccessors` (its successors from a
key in `(vn, succ₀]` are sorted from the key: `succList_ptrsSorted`).
-/
module

public import Chord.Proof.github_com.armon.go_chord.Api

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- A vnode's id is unique: two `vnodeId` of one pointer agree. -/
theorem vnodeId_agree (p : Loc) (a b : List w8) :
    vnodeId (GF := GF) p a ∗ vnodeId p b ⊢ ⌜a = b⌝ := by
  sorry

/-- An `ok` vnode has an id. -/
theorem vnodePtr_vnodeId (ok : VnodeV → Prop) (p : Loc) :
    vnodePtr (GF := GF) ok p ⊢ ∃ id, vnodeId p id := by
  sorry

/-- Every successor is nil or `ok`. -/
theorem succList_opt (ok : VnodeV → Prop) (lv : Loc) (succs : List Loc) :
    succList (GF := GF) ok lv succs ⊢ [∗list] p ∈ succs, optVnodePtr ok p := by
  sorry

/-- The successors are non-nils then nils. -/
theorem succList_shape (ok : VnodeV → Prop) (lv : Loc) (succs : List Loc) :
    succList (GF := GF) ok lv succs ⊢ ⌜succShape succs⌝ := by
  sorry

/-- All nil: a vnode's successors before it joins a ring. -/
theorem succList_nulls (ok : VnodeV → Prop) (lv : Loc) (myId : List w8) (k : Nat) :
    vnodeId (GF := GF) (lv.[localVnode, go!"Vnode"]) myId ⊢ succList ok lv (List.replicate k null) := by
  sorry

/-- **`FindSuccessors`' answer**: with the successor `p₀` at `i` (id `s₀`) not nil and the key `k`
in `(myId, s₀]` (`betweenRightIncl`), the successors from `i` on, and any prefix of them, are sorted
from `k` (`succs[:n]` at `i = 0`; `succs[i:]` and `succs[i:][:n]` past it). -/
theorem succList_ptrsSorted (ok : VnodeV → Prop) (lv : Loc) (succs : List Loc) (myId s0 k : List w8)
    (p0 : Loc) (i n : Nat) (hd : succs[i]? = some p0) (hp0 : p0 ≠ null) (hk : ringBetweenRI myId s0 k) :
    succList (GF := GF) ok lv succs ∗ vnodeId (lv.[localVnode, go!"Vnode"]) myId ∗ vnodeId p0 s0 ⊢
      ptrsSorted k ((succs.drop i).take n) := by
  sorry

/-- A sorted answer stays sorted after trailing nils are trimmed (any prefix). -/
theorem ptrsSorted_take (h : List w8) (ps : List Loc) (n : Nat) :
    ptrsSorted (GF := GF) h ps ⊢ ptrsSorted h (ps.take n) := by
  sorry

end laws

end github_com.armon.go_chord

end Perennial
