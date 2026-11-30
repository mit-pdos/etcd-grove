/-
Lean-first (no Rocq counterpart).

# Laws for the hashicorp raft checker's states and slices (#68 H1, 2026-11-29)

What the proofs of `types.go`, `event.go`, `state.go`, `raft.go`, `binding.go` and `check.go` share,
as etcd's checker's (`Proof/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/check/StateLaws.lean`,
`notes/antithesis-check-design.md` §10.1):
- **a state's shape**: `State.Wf.len_<f>` (the sixteen per-server lists have one entry per server);
- **slices**: an element of a read-only slice (`sliceAt`, read with `wp_load_at` as often as the Go
  reads it), opened from each representation (`<pred>_at`), lengths (`<pred>_len`), sub-slices
  (`<pred>_subslice`), one element replaced (`bigSepL2_set`, for the `set*` helpers);
- **a report's request**: `eventRO_req`, `ev.req()`'s `&ev.Req` read-only;
- **building a successor**: `stateFields` with one field replaced (`stateFields_with_<f>`, the Lean's
  `{ s with f := x }`) and the store `ns.F = x` on an owned successor (`wp_set_<f>`), one pair per
  field the Go writes (every field but `Cfg`); `stateOwn_persist` (a built successor frozen).

Reading a state: `iunfold stateRO at Hs; iNamed Hs; iNamed Hf; iStructNamed Hp` (the last splits
`p ↦□ g` into the field points-tos `wp_auto` loads `s.F` from). Reading `s.F[k]` (the Lean's
`s.f[k]!`): open it once with the field's `<pred>_at` (`undosRO_at`: `∃ v, sliceAt sl k v ∗ undoRO v
us[k]!`), then each read is `wp_apply wp_load_at _ _ v Hk $$ [Hv]`. Building: `wp_apply wp_clone`
(`State.clone.spec`), the `set*` helper, then `wp_apply wp_set_<f> q s out xs (len proof)`.

The pure budget laws (`State.Within.mono`, ...) are in `Within/Laws.lean`, outside this file's
section of Goose instances (which a pure law cannot supply).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Rep

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI Iris.ProofMode

/-! ## A state's shape -/

theorem State.Wf.len_currentTerm {s : State} (h : s.Wf) : s.currentTerm.length = s.cfg.server.length := h.1
theorem State.Wf.len_voteTerm {s : State} (h : s.Wf) : s.voteTerm.length = s.cfg.server.length := h.2.1
theorem State.Wf.len_voteFor {s : State} (h : s.Wf) : s.voteFor.length = s.cfg.server.length := h.2.2.1
theorem State.Wf.len_log {s : State} (h : s.Wf) : s.log.length = s.cfg.server.length := h.2.2.2.1
theorem State.Wf.len_snap {s : State} (h : s.Wf) : s.snap.length = s.cfg.server.length := h.2.2.2.2.1
theorem State.Wf.len_base {s : State} (h : s.Wf) : s.base.length = s.cfg.server.length := h.2.2.2.2.2.1
theorem State.Wf.len_role {s : State} (h : s.Wf) : s.role.length = s.cfg.server.length := h.2.2.2.2.2.2.1
theorem State.Wf.len_commitIndex {s : State} (h : s.Wf) : s.commitIndex.length = s.cfg.server.length := h.2.2.2.2.2.2.2.1
theorem State.Wf.len_lastApplied {s : State} (h : s.Wf) : s.lastApplied.length = s.cfg.server.length := h.2.2.2.2.2.2.2.2.1
theorem State.Wf.len_transfer {s : State} (h : s.Wf) : s.transfer.length = s.cfg.server.length := h.2.2.2.2.2.2.2.2.2.1
theorem State.Wf.len_confirmed {s : State} (h : s.Wf) : s.confirmed.length = s.cfg.server.length := h.2.2.2.2.2.2.2.2.2.2.1
theorem State.Wf.len_undo {s : State} (h : s.Wf) : s.undo.length = s.cfg.server.length := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem State.Wf.len_done {s : State} (h : s.Wf) : s.done.length = s.cfg.server.length := h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem State.Wf.len_pending {s : State} (h : s.Wf) : s.pending.length = s.cfg.server.length := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem State.Wf.len_srvLen {s : State} (h : s.Wf) : s.srvLen.length = s.cfg.server.length := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem State.Wf.len_junk {s : State} (h : s.Wf) : s.junk.length = s.cfg.server.length := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

/-! ## Lists of persistent elements -/

/-- A big separating conjunction of persistent elements with one pair replaced (the `set*`
helpers' `out[k] = v`). -/
theorem bigSepL2_set {A B : Type} (Φ : A → B → IProp GF) [∀ a b, Persistent (Φ a b)]
    (l1 : List A) (l2 : List B) (i : Nat) (y1 : A) (y2 : B) (hi : i < l2.length) :
    ([∗list] x;y ∈ l1;l2, Φ x y) ∗ Φ y1 y2 ⊢ [∗list] x;y ∈ l1.set i y1;l2.set i y2, Φ x y := by
  iintro ⟨H, Hy⟩
  ihave %Hl := BigSepL2.bigSepL2_length $$ H
  obtain ⟨x1, hx1⟩ : ∃ x1, l1[i]? = some x1 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨x2, hx2⟩ : ∃ x2, l2[i]? = some x2 := ⟨_, List.getElem?_eq_getElem hi⟩
  icases (BigSepL2.bigSepL2_insert_acc (Φ := fun _ x y => Φ x y) hx1 hx2) $$ H with ⟨-, Hset⟩
  iapply Hset
  iexact Hy

/-- `Forall₂` with one pair replaced. -/
theorem forall₂_set {A B : Type} {R : A → B → Prop} :
    ∀ {l1 : List A} {l2 : List B}, List.Forall₂ R l1 l2 → ∀ (i : Nat) {a : A} {b : B}, R a b →
      List.Forall₂ R (l1.set i a) (l2.set i b)
  | _, _, .nil, _, _, _, _ => .nil
  | _, _, .cons _ hr, 0, _, _, hab => .cons hab hr
  | _, _, .cons hxy hr, i + 1, _, _, hab => .cons hxy (forall₂_set hr i hab)

/-- `make` then `copy` from a slice of the same length: the copy holds the source's elements. -/
theorem copy_full {V : Type} (ps : List V) (n : Nat) (z : V) (h : ps.length = n) :
    (ps.take (List.replicate n z).length ++ (List.replicate n z).drop ps.length) = ps := by
  subst h; simp

/-- Element `k` of a big separating conjunction of persistent elements. -/
theorem bigSepL2_at {A B : Type} [Inhabited B] (Φ : A → B → IProp GF) [∀ a b, Persistent (Φ a b)]
    (l1 : List A) (l2 : List B) (k : Nat) (hk : k < l2.length) :
    ([∗list] x;y ∈ l1;l2, Φ x y) ⊢ ∃ x, ⌜l1[k]? = some x⌝ ∗ Φ x l2[k]! := by
  iintro #H
  ihave %Hl := BigSepL2.bigSepL2_length $$ H
  have h1 : l1[k]? = some l1[k] := List.getElem?_eq_getElem (by omega)
  have h2 : l2[k]? = some l2[k]! := by rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  iexists l1[k]
  isplitr
  · ipureintro; exact h1
  iapply BigSepL2.bigSepL2_lookup (Φ := fun _ x y => Φ x y) h1 h2
  iexact H

/-- `Forall₂` at an index. -/
theorem forall₂_getElem {A B : Type} {R : A → B → Prop} :
    ∀ {l1 : List A} {l2 : List B}, List.Forall₂ R l1 l2 → ∀ (i : Nat) (h1 : i < l1.length)
      (h2 : i < l2.length), R l1[i] l2[i]
  | _, _, .nil, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _, _, .cons hab _, 0, _, _ => hab
  | _, _, .cons _ hr, i + 1, h1, h2 =>
    forall₂_getElem hr i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

/-! ## Reading an element of a slice -/

/-- `sl[k]` (a load through `IndexRef`), in bounds: element `k` of what `sl` holds. -/
theorem wp_load_index {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {t : go.GoType}
    [IntoValTyped (GF := GF) V t] (sl : GoSlice) (k : w64) (gs : List V) (x : V) (hk : 0 ≤ sint.Z k)
    (hx : gs[sint.nat k]? = some x) :
    {{ (sl ↦*□ gs : IProp GF) }}
      (App (Val (GoInstruction (GoLoad t)))
        (if 0 ≤ sint.Z k ∧ sint.Z k < sint.Z sl.len then Val #(sliceIndexRef V (sint.Z k) sl)
         else Panic "slice index out of bounds"))
    {{ RET #x; True }} := by
  iintro %Φ #Hs HΦ
  ihave %Hl := ownSlice_len $$ Hs
  have hlt : sint.Z k < sint.Z sl.len := by
    have := (List.getElem?_eq_some_iff.1 hx).1
    rw [Hl.1] at this; word
  rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z k ∧ sint.Z k < sint.Z sl.len from ⟨hk, hlt⟩))]
  wp_apply wp_load_slice_index sl (sint.Z k) gs DFrac.discard x hk $$ [Hs] as -
  · isplitr
    · iexact Hs
    ipureintro; exact hx
  iapply HΦ
  iempintro

/-- Element `k` of slice `sl` is `x` (read-only): what `sl[k]` loads (`wp_load_at`), opened once
from the slice's representation (`undosRO_at`, ...) and read as often as the Go reads it. -/
def sliceAt {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (sl : GoSlice) (k : w64) (x : V) : IProp GF :=
  iprop(∃ xs : List V, sl ↦*□ xs ∗ ⌜xs[sint.nat k]? = some x⌝)

instance sliceAt_persistent {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (sl : GoSlice) (k : w64)
    (x : V) : Persistent (sliceAt (GF := GF) sl k x) := by
  unfold sliceAt; infer_instance

/-- `sl[k]`: `x`. -/
theorem wp_load_at {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {t : go.GoType}
    [IntoValTyped (GF := GF) V t] (sl : GoSlice) (k : w64) (x : V) (hk : 0 ≤ sint.Z k) :
    {{ sliceAt (GF := GF) sl k x }}
      (App (Val (GoInstruction (GoLoad t)))
        (if 0 ≤ sint.Z k ∧ sint.Z k < sint.Z sl.len then Val #(sliceIndexRef V (sint.Z k) sl)
         else Panic "slice index out of bounds"))
    {{ RET #x; True }} := by
  iintro %Φ #H HΦ
  iunfold sliceAt at H
  icases H with ⟨%xs, #Hs, %Hx⟩
  wp_apply wp_load_index sl k xs x hk Hx $$ [Hs]
  · iexact Hs
  iapply HΦ
  iempintro

/-- A slice of persistent elements, element `k`. -/
theorem sliceRO_at {V A : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] [Inhabited A]
    (Φ : V → A → IProp GF) [∀ a b, Persistent (Φ a b)] (sl : GoSlice) (gs : List V) (xs : List A)
    (k : w64) (hk : 0 ≤ sint.Z k ∧ sint.Z k < xs.length) :
    sl ↦*□ gs ∗ ([∗list] g;x ∈ gs;xs, Φ g x) ⊢ ∃ g, sliceAt sl k g ∗ Φ g xs[sint.nat k]! := by
  iintro ⟨#Hs, #Hb⟩
  icases bigSepL2_at Φ gs xs (sint.nat k) (by word) $$ Hb with ⟨%g, %Hg, #Hx⟩
  iexists g
  iframe Hx
  iunfold sliceAt
  iexists gs
  iframe Hs
  ipureintro; exact Hg

/-- A slice of values related by `R`, element `k`. -/
theorem sliceRel_at {V A : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] [Inhabited A]
    (R : V → A → Prop) (sl : GoSlice) (gs : List V) (xs : List A)
    (k : w64) (hk : 0 ≤ sint.Z k ∧ sint.Z k < xs.length) (hR : List.Forall₂ R gs xs) :
    sl ↦*□ gs ⊢ ∃ g, sliceAt (GF := GF) sl k g ∗ ⌜R g xs[sint.nat k]!⌝ := by
  iintro #Hs
  have hl := hR.length_eq
  have hk' : sint.nat k < gs.length := by rw [hl]; word
  iexists gs[sint.nat k]
  isplitl
  · iunfold sliceAt
    iexists gs
    iframe Hs
    ipureintro; exact List.getElem?_eq_getElem hk'
  ipureintro
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [← hl]; exact hk')]
  exact forall₂_getElem hR _ hk' (by rw [← hl]; exact hk')

/-- `xs`'s elements equal to the slice's: element `k` (`strsRO`, `boolsRO`). -/
theorem slicePlain_at {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] [Inhabited V]
    (sl : GoSlice) (xs : List V) (k : w64) (hk : 0 ≤ sint.Z k ∧ sint.Z k < xs.length) :
    (sl ↦*□ xs : IProp GF) ⊢ sliceAt sl k xs[sint.nat k]! := by
  iintro #H
  iunfold sliceAt
  iexists xs
  iframe H
  ipureintro
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by word)]; rfl

/-! ## Reading a per-server variable: `s.F[k]`, the Lean's `s.f[k]!` -/

/-- `s.F[k]` for an `[]int` field. -/
theorem intsRO_at (sl : GoSlice) (xs : List Int) (k : w64) (hk : 0 ≤ sint.Z k ∧ sint.Z k < xs.length) :
    intsRO (GF := GF) sl xs ⊢ ∃ w : w64, sliceAt sl k w ∗ ⌜sint.Z w = xs[sint.nat k]!⌝ := by
  iintro #H
  iunfold intsRO at H
  icases H with ⟨%ws, #Hws, %Hx⟩
  have hR : List.Forall₂ (fun (w : w64) (x : Int) => sint.Z w = x) ws xs := by
    subst Hx; clear hk; induction ws with
    | nil => exact .nil
    | cons _ _ ih => exact .cons rfl ih
  iapply sliceRel_at (fun (w : w64) (x : Int) => sint.Z w = x) sl ws xs k hk hR
  iexact Hws

/-- `s.F[k]` for a `[]string` field. -/
theorem strsRO_at (sl : GoSlice) (xs : List Str) (k : w64) (hk : 0 ≤ sint.Z k ∧ sint.Z k < xs.length) :
    strsRO (GF := GF) sl xs ⊢ sliceAt sl k xs[sint.nat k]! := by
  iintro #H
  iunfold strsRO at H
  iapply slicePlain_at sl xs k hk
  iexact H

/-- `s.Transfer[k]`. -/
theorem boolsRO_at (sl : GoSlice) (xs : List Bool) (k : w64) (hk : 0 ≤ sint.Z k ∧ sint.Z k < xs.length) :
    boolsRO (GF := GF) sl xs ⊢ sliceAt sl k xs[sint.nat k]! := by
  iintro #H
  iunfold boolsRO at H
  iapply slicePlain_at sl xs k hk
  iexact H

/-- `s.Log[k]`, `s.Snap[k]`. -/
theorem logsRO_at (sl : GoSlice) (ls : List (List Entry)) (k : w64) (hk : 0 ≤ sint.Z k ∧ sint.Z k < ls.length) :
    logsRO (GF := GF) sl ls ⊢ ∃ v : GoSlice, sliceAt sl k v ∗ logRO v ls[sint.nat k]! := by
  iintro #H
  iunfold logsRO at H
  icases H with ⟨%gs, #Hgs, #Hb⟩
  iapply sliceRO_at (fun g l => logRO (GF := GF) g l) sl gs ls k hk
  iframe Hgs Hb

/-- `s.Confirmed[k]`. -/
theorem confirmedsRO_at (sl : GoSlice) (cs : List Confirmed) (k : w64) (hk : 0 ≤ sint.Z k ∧ sint.Z k < cs.length) :
    confirmedsRO (GF := GF) sl cs ⊢ ∃ v : G.Confirmed, sliceAt sl k v ∗ ⌜confirmedRel v cs[sint.nat k]!⌝ := by
  iintro #H
  iunfold confirmedsRO at H
  icases H with ⟨%gs, #Hgs, %Hr⟩
  iapply sliceRel_at confirmedRel sl gs cs k hk Hr
  iexact Hgs

/-- `s.Undo[k]`. -/
theorem undosRO_at (sl : GoSlice) (us : List (Option Undo)) (k : w64) (hk : 0 ≤ sint.Z k ∧ sint.Z k < us.length) :
    undosRO (GF := GF) sl us ⊢ ∃ v : Loc, sliceAt sl k v ∗ undoRO v us[sint.nat k]! := by
  iintro #H
  iunfold undosRO at H
  icases H with ⟨%ps, #Hps, #Hb⟩
  iapply sliceRO_at (fun p u => undoRO (GF := GF) p u) sl ps us k hk
  iframe Hps Hb

/-- `s.Done[k]`. -/
theorem doneRO_at (sl : GoSlice) (dss : List (List DoneItem)) (k : w64) (hk : 0 ≤ sint.Z k ∧ sint.Z k < dss.length) :
    doneRO (GF := GF) sl dss ⊢ ∃ v : GoSlice, sliceAt sl k v ∗ doneItemsRO v dss[sint.nat k]! := by
  iintro #H
  iunfold doneRO at H
  icases H with ⟨%gs, #Hgs, #Hb⟩
  iapply sliceRO_at (fun g d => doneItemsRO (GF := GF) g d) sl gs dss k hk
  iframe Hgs Hb

/-- `s.Pending[k]`. -/
theorem pendingRO_at (sl : GoSlice) (ps : List (Option Fact)) (k : w64) (hk : 0 ≤ sint.Z k ∧ sint.Z k < ps.length) :
    pendingRO (GF := GF) sl ps ⊢ ∃ v : Loc, sliceAt sl k v ∗ factPtrRO v ps[sint.nat k]! := by
  iintro #H
  iunfold pendingRO at H
  icases H with ⟨%ls, #Hls, #Hb⟩
  iapply sliceRO_at (fun p o => factPtrRO (GF := GF) p o) sl ls ps k hk
  iframe Hls Hb

/-- `s.Msgs[k]` (a fact by index). -/
theorem factsRO_at (sl : GoSlice) (fs : List Fact) (k : w64) (hk : 0 ≤ sint.Z k ∧ sint.Z k < fs.length) :
    factsRO (GF := GF) sl fs ⊢ ∃ g : G.Fact, sliceAt sl k g ∗ factRO g fs[sint.nat k]! := by
  iintro #H
  iunfold factsRO at H
  icases H with ⟨%gs, #Hgs, #Hb⟩
  iapply sliceRO_at (fun g f => factRO (GF := GF) g f) sl gs fs k hk
  iframe Hgs Hb

/-- A log's entry by index. -/
theorem logRO_at (sl : GoSlice) (l : List Entry) (k : w64) (hk : 0 ≤ sint.Z k ∧ sint.Z k < l.length) :
    logRO (GF := GF) sl l ⊢ ∃ g : G.Entry, sliceAt sl k g ∗ ⌜entryRel g l[sint.nat k]!⌝ := by
  iintro #H
  iunfold logRO at H
  icases H with ⟨%es, #Hes, %Hr⟩
  iapply sliceRel_at entryRel sl es l k hk Hr
  iexact Hes

/-! ## Lengths -/

/-- A slice of persistent elements: its length is the list's. -/
theorem sliceRO_len {V A : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]
    (Φ : V → A → IProp GF) (sl : GoSlice) (gs : List V) (xs : List A) :
    sl ↦*□ gs ∗ ([∗list] g;x ∈ gs;xs, Φ g x) ⊢ ⌜sint.Z sl.len = xs.length⌝ := by
  iintro ⟨#Hs, Hb⟩
  ihave %Hel := ownSlice_len $$ Hs
  ihave %Hl := BigSepL2.bigSepL2_length $$ Hb
  ipureintro; rw [← Hl, Hel.1]; word

/-- A slice of values related by `R`: its length is the list's. -/
theorem sliceRel_len {V A : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]
    (R : V → A → Prop) (sl : GoSlice) (gs : List V) (xs : List A) (hR : List.Forall₂ R gs xs) :
    (sl ↦*□ gs : IProp GF) ⊢ ⌜sint.Z sl.len = xs.length⌝ := by
  iintro #Hs
  ihave %Hel := ownSlice_len $$ Hs
  ipureintro; rw [← hR.length_eq, Hel.1]; word

theorem strsRO_len (sl : GoSlice) (xs : List Str) : strsRO (GF := GF) sl xs ⊢ ⌜sint.Z sl.len = xs.length⌝ := by
  iintro #H
  iunfold strsRO at H
  ihave %Hel := ownSlice_len $$ H
  ipureintro; rw [Hel.1]; word

theorem boolsRO_len (sl : GoSlice) (xs : List Bool) : boolsRO (GF := GF) sl xs ⊢ ⌜sint.Z sl.len = xs.length⌝ := by
  iintro #H
  iunfold boolsRO at H
  ihave %Hel := ownSlice_len $$ H
  ipureintro; rw [Hel.1]; word

theorem intsRO_len (sl : GoSlice) (xs : List Int) : intsRO (GF := GF) sl xs ⊢ ⌜sint.Z sl.len = xs.length⌝ := by
  iintro #H
  iunfold intsRO at H
  icases H with ⟨%ws, #Hws, %Hm⟩
  ihave %Hel := ownSlice_len $$ Hws
  ipureintro; rw [← Hm, List.length_map, Hel.1]; word

theorem logRO_len (sl : GoSlice) (l : List Entry) : logRO (GF := GF) sl l ⊢ ⌜sint.Z sl.len = l.length⌝ := by
  iintro #H
  iunfold logRO at H
  icases H with ⟨%es, #Hes, %HR⟩
  iapply sliceRel_len entryRel sl es l HR
  iexact Hes

theorem logsRO_len (sl : GoSlice) (ls : List (List Entry)) : logsRO (GF := GF) sl ls ⊢ ⌜sint.Z sl.len = ls.length⌝ := by
  iintro #H
  iunfold logsRO at H
  icases H with ⟨%gs, #Hgs, #Hb⟩
  iapply sliceRO_len (fun g l => logRO (GF := GF) g l) sl gs ls
  iframe Hgs Hb

theorem factsRO_len (sl : GoSlice) (fs : List Fact) : factsRO (GF := GF) sl fs ⊢ ⌜sint.Z sl.len = fs.length⌝ := by
  iintro #H
  iunfold factsRO at H
  icases H with ⟨%gs, #Hgs, #Hb⟩
  iapply sliceRO_len (fun g f => factRO (GF := GF) g f) sl gs fs
  iframe Hgs Hb

theorem votesRO_len (sl : GoSlice) (vs : List VoteRec) : votesRO (GF := GF) sl vs ⊢ ⌜sint.Z sl.len = vs.length⌝ := by
  iintro #H
  iunfold votesRO at H
  icases H with ⟨%gs, #Hgs, %HR⟩
  iapply sliceRel_len voteRel sl gs vs HR
  iexact Hgs

theorem leadersRO_len (sl : GoSlice) (ls : List LeaderRec) : leadersRO (GF := GF) sl ls ⊢ ⌜sint.Z sl.len = ls.length⌝ := by
  iintro #H
  iunfold leadersRO at H
  icases H with ⟨%gs, #Hgs, %HR⟩
  iapply sliceRel_len leaderRel sl gs ls HR
  iexact Hgs

theorem termLogsRO_len (sl : GoSlice) (f : TermFn (List Entry)) : termLogsRO (GF := GF) sl f ⊢ ⌜sint.Z sl.len = f.length⌝ := by
  iintro #H
  iunfold termLogsRO at H
  icases H with ⟨%gs, #Hgs, #Hb⟩
  iapply sliceRO_len (fun (g : G.TermLog) (p : Int × List Entry) => iprop(⌜sint.Z g.T' = p.1⌝ ∗ logRO (GF := GF) g.L' p.2)) sl gs f
  iframe Hgs Hb

theorem termIntsRO_len (sl : GoSlice) (f : TermFn Int) : termIntsRO (GF := GF) sl f ⊢ ⌜sint.Z sl.len = f.length⌝ := by
  iintro #H
  iunfold termIntsRO at H
  icases H with ⟨%gs, #Hgs, %HR⟩
  iapply sliceRel_len termIntRel sl gs f HR
  iexact Hgs

theorem doneItemsRO_len (sl : GoSlice) (ds : List DoneItem) : doneItemsRO (GF := GF) sl ds ⊢ ⌜sint.Z sl.len = ds.length⌝ := by
  iintro #H
  iunfold doneItemsRO at H
  icases H with ⟨%gs, #Hgs, #Hb⟩
  iapply sliceRO_len (fun g d => doneItemRO (GF := GF) g d) sl gs ds
  iframe Hgs Hb

theorem eventsRO_len (sl : GoSlice) (evs : List Event) : eventsRO (GF := GF) sl evs ⊢ ⌜sint.Z sl.len = evs.length⌝ := by
  iintro #H
  iunfold eventsRO at H
  icases H with ⟨%ps, #Hps, #Hb⟩
  iapply sliceRO_len (fun p ev => eventRO (GF := GF) p ev) sl ps evs
  iframe Hps Hb

/-! ## Sub-slices -/

/-- A big separating conjunction over two lists of the same length holds over their sublists
`[lo, hi)` (etcd's checker's `bigSepL2_subslice`). -/
theorem bigSepL2_subslice {A B : Type} (Φ : A → B → IProp GF) (l1 : List A) (l2 : List B)
    (lo hi : Nat) (hlen : l1.length = l2.length) :
    ([∗list] x;y ∈ l1;l2, Φ x y) ⊢ [∗list] x;y ∈ subslice lo hi l1;subslice lo hi l2, Φ x y := by
  conv => lhs; rw [← List.take_append_drop hi l1, ← List.take_append_drop hi l2]
  refine (BigSepL2.bigSepL2_append (Or.inl (by simp [hlen]))).1.trans (sep_elim_left.trans ?_)
  unfold subslice
  conv => lhs; rw [← List.take_append_drop lo (l1.take hi), ← List.take_append_drop lo (l2.take hi)]
  exact (BigSepL2.bigSepL2_append (Or.inl (by simp [hlen]))).1.trans sep_elim_right

/-- A set's (a `[]string`'s) sub-slice `sl[lo:hi]` (`SetAdd`'s `s[:k]`, `s[k:]`). -/
theorem strsRO_subslice (sl : GoSlice) (xs : List Str) (lo hi : w64)
    (hb : 0 ≤ sint.Z lo ∧ sint.Z lo ≤ sint.Z hi ∧ sint.Z hi ≤ sint.Z sl.len) :
    strsRO (GF := GF) sl xs ⊢
      strsRO (slice.slice sl GoString lo hi) (subslice (sint.nat lo) (sint.nat hi) xs) := by
  unfold strsRO
  iintro #H
  icases (ownSlice_slice lo hi sl _ xs hb).1 $$ H with ⟨-, #H2, -⟩
  iexact H2

/-- A list of facts' sub-slice `sl[lo:hi]` (`Replied`'s `fs[1:]`). -/
theorem factsRO_subslice (sl : GoSlice) (fs : List Fact) (lo hi : w64)
    (hb : 0 ≤ sint.Z lo ∧ sint.Z lo ≤ sint.Z hi ∧ sint.Z hi ≤ sint.Z sl.len) :
    factsRO (GF := GF) sl fs ⊢
      factsRO (slice.slice sl G.Fact lo hi) (subslice (sint.nat lo) (sint.nat hi) fs) := by
  unfold factsRO
  iintro ⟨%gs, #Hgs, #Hb⟩
  ihave %Hl := BigSepL2.bigSepL2_length $$ Hb
  icases (ownSlice_slice lo hi sl _ gs hb).1 $$ Hgs with ⟨-, #H2, -⟩
  iexists (subslice (sint.nat lo) (sint.nat hi) gs)
  isplitr
  · iexact H2
  iapply bigSepL2_subslice (fun g f => factRO (GF := GF) g f) gs fs _ _ Hl
  iexact Hb

/-! ## A report's request: `ev.req()` -/

/-- `&ev.Req` (`ev.req()`'s result) holds the report's request, read-only. -/
theorem eventRO_req (p : Loc) (ev : Event) :
    eventRO (GF := GF) p ev ⊢ reqPtrRO (p.[github_com.hashicorp.raft.examples.antithesis.check.Event, go!"Req"]) ev.req := by
  iintro #H
  iunfold eventRO at H
  icases H with ⟨%g, #Hp, %Hr, #He, #Hq⟩
  iStructNamed Hp
  iunfold reqPtrRO
  iexists g.Req'
  iframe Hq
  iassumption

/-! ## Building a successor: `ns.F = x`, the Lean's `{ s with f := x }` -/

/-- `{ s with currentTerm := xs }`. -/
theorem stateFields_with_currentTerm (g : G.State) (s : State) (sl : GoSlice) (xs : List Int)
    (h : xs.length = s.cfg.server.length) :
    stateFields (GF := GF) g s ∗ intsRO sl xs ⊢ stateFields { g with CurrentTerm' := sl } { s with currentTerm := xs } := by
  iintro ⟨Hf, #Hn⟩
  iNamed Hf
  iunfold stateFields
  simp only
  have HWf' : ({ s with currentTerm := xs } : State).Wf := by
    obtain ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := HWf
    exact ⟨h, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  iframe
  iframe Hn
  ipureintro; exact ⟨HI, HWf'⟩

/-- `ns.CurrentTerm = sl` on an owned successor: `{ s with currentTerm := xs }`. -/
theorem wp_set_currentTerm (q : Loc) (s : State) (sl : GoSlice) (xs : List Int)
    (h : xs.length = s.cfg.server.length) :
    {{ stateOwn (GF := GF) q s ∗ intsRO sl xs }}
      (App (Val (GoInstruction (GoStore (go.GoType.SliceType go.int))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"CurrentTerm"]) #sl)))
    {{ RET #(); stateOwn q { s with currentTerm := xs } }} := by
  iintro %Φ ⟨Hq, #Hn⟩ HΦ
  iunfold stateOwn at Hq
  iNamed Hq
  icases (github_com.hashicorp.raft.examples.antithesis.check.State.State_access_store_CurrentTerm (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold stateOwn
  iexists _
  iframe Hp
  iapply stateFields_with_currentTerm g s sl xs h
  iframe Hf
  iexact Hn

/-- `{ s with voteTerm := xs }`. -/
theorem stateFields_with_voteTerm (g : G.State) (s : State) (sl : GoSlice) (xs : List Int)
    (h : xs.length = s.cfg.server.length) :
    stateFields (GF := GF) g s ∗ intsRO sl xs ⊢ stateFields { g with VoteTerm' := sl } { s with voteTerm := xs } := by
  iintro ⟨Hf, #Hn⟩
  iNamed Hf
  iunfold stateFields
  simp only
  have HWf' : ({ s with voteTerm := xs } : State).Wf := by
    obtain ⟨h0, _, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := HWf
    exact ⟨h0, h, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  iframe
  iframe Hn
  ipureintro; exact ⟨HI, HWf'⟩

/-- `ns.VoteTerm = sl` on an owned successor: `{ s with voteTerm := xs }`. -/
theorem wp_set_voteTerm (q : Loc) (s : State) (sl : GoSlice) (xs : List Int)
    (h : xs.length = s.cfg.server.length) :
    {{ stateOwn (GF := GF) q s ∗ intsRO sl xs }}
      (App (Val (GoInstruction (GoStore (go.GoType.SliceType go.int))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"VoteTerm"]) #sl)))
    {{ RET #(); stateOwn q { s with voteTerm := xs } }} := by
  iintro %Φ ⟨Hq, #Hn⟩ HΦ
  iunfold stateOwn at Hq
  iNamed Hq
  icases (github_com.hashicorp.raft.examples.antithesis.check.State.State_access_store_VoteTerm (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold stateOwn
  iexists _
  iframe Hp
  iapply stateFields_with_voteTerm g s sl xs h
  iframe Hf
  iexact Hn

/-- `{ s with voteFor := xs }`. -/
theorem stateFields_with_voteFor (g : G.State) (s : State) (sl : GoSlice) (xs : List Str)
    (h : xs.length = s.cfg.server.length) :
    stateFields (GF := GF) g s ∗ strsRO sl xs ⊢ stateFields { g with VoteFor' := sl } { s with voteFor := xs } := by
  iintro ⟨Hf, #Hn⟩
  iNamed Hf
  iunfold stateFields
  simp only
  have HWf' : ({ s with voteFor := xs } : State).Wf := by
    obtain ⟨h0, h1, _, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := HWf
    exact ⟨h0, h1, h, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  iframe
  iframe Hn
  ipureintro; exact ⟨HI, HWf'⟩

/-- `ns.VoteFor = sl` on an owned successor: `{ s with voteFor := xs }`. -/
theorem wp_set_voteFor (q : Loc) (s : State) (sl : GoSlice) (xs : List Str)
    (h : xs.length = s.cfg.server.length) :
    {{ stateOwn (GF := GF) q s ∗ strsRO sl xs }}
      (App (Val (GoInstruction (GoStore (go.GoType.SliceType go.string))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"VoteFor"]) #sl)))
    {{ RET #(); stateOwn q { s with voteFor := xs } }} := by
  iintro %Φ ⟨Hq, #Hn⟩ HΦ
  iunfold stateOwn at Hq
  iNamed Hq
  icases (github_com.hashicorp.raft.examples.antithesis.check.State.State_access_store_VoteFor (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold stateOwn
  iexists _
  iframe Hp
  iapply stateFields_with_voteFor g s sl xs h
  iframe Hf
  iexact Hn

/-- `{ s with log := xs }`. -/
theorem stateFields_with_log (g : G.State) (s : State) (sl : GoSlice) (xs : List (List Entry))
    (h : xs.length = s.cfg.server.length) :
    stateFields (GF := GF) g s ∗ logsRO sl xs ⊢ stateFields { g with Log' := sl } { s with log := xs } := by
  iintro ⟨Hf, #Hn⟩
  iNamed Hf
  iunfold stateFields
  simp only
  have HWf' : ({ s with log := xs } : State).Wf := by
    obtain ⟨h0, h1, h2, _, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := HWf
    exact ⟨h0, h1, h2, h, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  iframe
  iframe Hn
  ipureintro; exact ⟨HI, HWf'⟩

/-- `ns.Log = sl` on an owned successor: `{ s with log := xs }`. -/
theorem wp_set_log (q : Loc) (s : State) (sl : GoSlice) (xs : List (List Entry))
    (h : xs.length = s.cfg.server.length) :
    {{ stateOwn (GF := GF) q s ∗ logsRO sl xs }}
      (App (Val (GoInstruction (GoStore (go.GoType.SliceType (go.GoType.SliceType github_com.hashicorp.raft.examples.antithesis.check.Entry.ty)))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"Log"]) #sl)))
    {{ RET #(); stateOwn q { s with log := xs } }} := by
  iintro %Φ ⟨Hq, #Hn⟩ HΦ
  iunfold stateOwn at Hq
  iNamed Hq
  icases (github_com.hashicorp.raft.examples.antithesis.check.State.State_access_store_Log (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold stateOwn
  iexists _
  iframe Hp
  iapply stateFields_with_log g s sl xs h
  iframe Hf
  iexact Hn

/-- `{ s with snap := xs }`. -/
theorem stateFields_with_snap (g : G.State) (s : State) (sl : GoSlice) (xs : List (List Entry))
    (h : xs.length = s.cfg.server.length) :
    stateFields (GF := GF) g s ∗ logsRO sl xs ⊢ stateFields { g with Snap' := sl } { s with snap := xs } := by
  iintro ⟨Hf, #Hn⟩
  iNamed Hf
  iunfold stateFields
  simp only
  have HWf' : ({ s with snap := xs } : State).Wf := by
    obtain ⟨h0, h1, h2, h3, _, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := HWf
    exact ⟨h0, h1, h2, h3, h, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  iframe
  iframe Hn
  ipureintro; exact ⟨HI, HWf'⟩

/-- `ns.Snap = sl` on an owned successor: `{ s with snap := xs }`. -/
theorem wp_set_snap (q : Loc) (s : State) (sl : GoSlice) (xs : List (List Entry))
    (h : xs.length = s.cfg.server.length) :
    {{ stateOwn (GF := GF) q s ∗ logsRO sl xs }}
      (App (Val (GoInstruction (GoStore (go.GoType.SliceType (go.GoType.SliceType github_com.hashicorp.raft.examples.antithesis.check.Entry.ty)))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"Snap"]) #sl)))
    {{ RET #(); stateOwn q { s with snap := xs } }} := by
  iintro %Φ ⟨Hq, #Hn⟩ HΦ
  iunfold stateOwn at Hq
  iNamed Hq
  icases (github_com.hashicorp.raft.examples.antithesis.check.State.State_access_store_Snap (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold stateOwn
  iexists _
  iframe Hp
  iapply stateFields_with_snap g s sl xs h
  iframe Hf
  iexact Hn

/-- `{ s with base := xs }`. -/
theorem stateFields_with_base (g : G.State) (s : State) (sl : GoSlice) (xs : List Int)
    (h : xs.length = s.cfg.server.length) :
    stateFields (GF := GF) g s ∗ intsRO sl xs ⊢ stateFields { g with Base' := sl } { s with base := xs } := by
  iintro ⟨Hf, #Hn⟩
  iNamed Hf
  iunfold stateFields
  simp only
  have HWf' : ({ s with base := xs } : State).Wf := by
    obtain ⟨h0, h1, h2, h3, h4, _, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := HWf
    exact ⟨h0, h1, h2, h3, h4, h, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  iframe
  iframe Hn
  ipureintro; exact ⟨HI, HWf'⟩

/-- `ns.Base = sl` on an owned successor: `{ s with base := xs }`. -/
theorem wp_set_base (q : Loc) (s : State) (sl : GoSlice) (xs : List Int)
    (h : xs.length = s.cfg.server.length) :
    {{ stateOwn (GF := GF) q s ∗ intsRO sl xs }}
      (App (Val (GoInstruction (GoStore (go.GoType.SliceType go.int))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"Base"]) #sl)))
    {{ RET #(); stateOwn q { s with base := xs } }} := by
  iintro %Φ ⟨Hq, #Hn⟩ HΦ
  iunfold stateOwn at Hq
  iNamed Hq
  icases (github_com.hashicorp.raft.examples.antithesis.check.State.State_access_store_Base (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold stateOwn
  iexists _
  iframe Hp
  iapply stateFields_with_base g s sl xs h
  iframe Hf
  iexact Hn

/-- `{ s with role := xs }`. -/
theorem stateFields_with_role (g : G.State) (s : State) (sl : GoSlice) (xs : List Str)
    (h : xs.length = s.cfg.server.length) :
    stateFields (GF := GF) g s ∗ strsRO sl xs ⊢ stateFields { g with Role' := sl } { s with role := xs } := by
  iintro ⟨Hf, #Hn⟩
  iNamed Hf
  iunfold stateFields
  simp only
  have HWf' : ({ s with role := xs } : State).Wf := by
    obtain ⟨h0, h1, h2, h3, h4, h5, _, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := HWf
    exact ⟨h0, h1, h2, h3, h4, h5, h, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  iframe
  iframe Hn
  ipureintro; exact ⟨HI, HWf'⟩

/-- `ns.Role = sl` on an owned successor: `{ s with role := xs }`. -/
theorem wp_set_role (q : Loc) (s : State) (sl : GoSlice) (xs : List Str)
    (h : xs.length = s.cfg.server.length) :
    {{ stateOwn (GF := GF) q s ∗ strsRO sl xs }}
      (App (Val (GoInstruction (GoStore (go.GoType.SliceType go.string))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"Role"]) #sl)))
    {{ RET #(); stateOwn q { s with role := xs } }} := by
  iintro %Φ ⟨Hq, #Hn⟩ HΦ
  iunfold stateOwn at Hq
  iNamed Hq
  icases (github_com.hashicorp.raft.examples.antithesis.check.State.State_access_store_Role (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold stateOwn
  iexists _
  iframe Hp
  iapply stateFields_with_role g s sl xs h
  iframe Hf
  iexact Hn

/-- `{ s with commitIndex := xs }`. -/
theorem stateFields_with_commitIndex (g : G.State) (s : State) (sl : GoSlice) (xs : List Int)
    (h : xs.length = s.cfg.server.length) :
    stateFields (GF := GF) g s ∗ intsRO sl xs ⊢ stateFields { g with CommitIndex' := sl } { s with commitIndex := xs } := by
  iintro ⟨Hf, #Hn⟩
  iNamed Hf
  iunfold stateFields
  simp only
  have HWf' : ({ s with commitIndex := xs } : State).Wf := by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, _, h8, h9, h10, h11, h12, h13, h14, h15⟩ := HWf
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h, h8, h9, h10, h11, h12, h13, h14, h15⟩
  iframe
  iframe Hn
  ipureintro; exact ⟨HI, HWf'⟩

/-- `ns.CommitIndex = sl` on an owned successor: `{ s with commitIndex := xs }`. -/
theorem wp_set_commitIndex (q : Loc) (s : State) (sl : GoSlice) (xs : List Int)
    (h : xs.length = s.cfg.server.length) :
    {{ stateOwn (GF := GF) q s ∗ intsRO sl xs }}
      (App (Val (GoInstruction (GoStore (go.GoType.SliceType go.int))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"CommitIndex"]) #sl)))
    {{ RET #(); stateOwn q { s with commitIndex := xs } }} := by
  iintro %Φ ⟨Hq, #Hn⟩ HΦ
  iunfold stateOwn at Hq
  iNamed Hq
  icases (github_com.hashicorp.raft.examples.antithesis.check.State.State_access_store_CommitIndex (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold stateOwn
  iexists _
  iframe Hp
  iapply stateFields_with_commitIndex g s sl xs h
  iframe Hf
  iexact Hn

/-- `{ s with lastApplied := xs }`. -/
theorem stateFields_with_lastApplied (g : G.State) (s : State) (sl : GoSlice) (xs : List Int)
    (h : xs.length = s.cfg.server.length) :
    stateFields (GF := GF) g s ∗ intsRO sl xs ⊢ stateFields { g with LastApplied' := sl } { s with lastApplied := xs } := by
  iintro ⟨Hf, #Hn⟩
  iNamed Hf
  iunfold stateFields
  simp only
  have HWf' : ({ s with lastApplied := xs } : State).Wf := by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, _, h9, h10, h11, h12, h13, h14, h15⟩ := HWf
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h, h9, h10, h11, h12, h13, h14, h15⟩
  iframe
  iframe Hn
  ipureintro; exact ⟨HI, HWf'⟩

/-- `ns.LastApplied = sl` on an owned successor: `{ s with lastApplied := xs }`. -/
theorem wp_set_lastApplied (q : Loc) (s : State) (sl : GoSlice) (xs : List Int)
    (h : xs.length = s.cfg.server.length) :
    {{ stateOwn (GF := GF) q s ∗ intsRO sl xs }}
      (App (Val (GoInstruction (GoStore (go.GoType.SliceType go.int))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"LastApplied"]) #sl)))
    {{ RET #(); stateOwn q { s with lastApplied := xs } }} := by
  iintro %Φ ⟨Hq, #Hn⟩ HΦ
  iunfold stateOwn at Hq
  iNamed Hq
  icases (github_com.hashicorp.raft.examples.antithesis.check.State.State_access_store_LastApplied (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold stateOwn
  iexists _
  iframe Hp
  iapply stateFields_with_lastApplied g s sl xs h
  iframe Hf
  iexact Hn

/-- `{ s with transfer := xs }`. -/
theorem stateFields_with_transfer (g : G.State) (s : State) (sl : GoSlice) (xs : List Bool)
    (h : xs.length = s.cfg.server.length) :
    stateFields (GF := GF) g s ∗ boolsRO sl xs ⊢ stateFields { g with Transfer' := sl } { s with transfer := xs } := by
  iintro ⟨Hf, #Hn⟩
  iNamed Hf
  iunfold stateFields
  simp only
  have HWf' : ({ s with transfer := xs } : State).Wf := by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, h10, h11, h12, h13, h14, h15⟩ := HWf
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h, h10, h11, h12, h13, h14, h15⟩
  iframe
  iframe Hn
  ipureintro; exact ⟨HI, HWf'⟩

/-- `ns.Transfer = sl` on an owned successor: `{ s with transfer := xs }`. -/
theorem wp_set_transfer (q : Loc) (s : State) (sl : GoSlice) (xs : List Bool)
    (h : xs.length = s.cfg.server.length) :
    {{ stateOwn (GF := GF) q s ∗ boolsRO sl xs }}
      (App (Val (GoInstruction (GoStore (go.GoType.SliceType go.bool))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"Transfer"]) #sl)))
    {{ RET #(); stateOwn q { s with transfer := xs } }} := by
  iintro %Φ ⟨Hq, #Hn⟩ HΦ
  iunfold stateOwn at Hq
  iNamed Hq
  icases (github_com.hashicorp.raft.examples.antithesis.check.State.State_access_store_Transfer (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold stateOwn
  iexists _
  iframe Hp
  iapply stateFields_with_transfer g s sl xs h
  iframe Hf
  iexact Hn

/-- `{ s with confirmed := xs }`. -/
theorem stateFields_with_confirmed (g : G.State) (s : State) (sl : GoSlice) (xs : List Confirmed)
    (h : xs.length = s.cfg.server.length) :
    stateFields (GF := GF) g s ∗ confirmedsRO sl xs ⊢ stateFields { g with Confirmed' := sl } { s with confirmed := xs } := by
  iintro ⟨Hf, #Hn⟩
  iNamed Hf
  iunfold stateFields
  simp only
  have HWf' : ({ s with confirmed := xs } : State).Wf := by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h11, h12, h13, h14, h15⟩ := HWf
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h, h11, h12, h13, h14, h15⟩
  iframe
  iframe Hn
  ipureintro; exact ⟨HI, HWf'⟩

/-- `ns.Confirmed = sl` on an owned successor: `{ s with confirmed := xs }`. -/
theorem wp_set_confirmed (q : Loc) (s : State) (sl : GoSlice) (xs : List Confirmed)
    (h : xs.length = s.cfg.server.length) :
    {{ stateOwn (GF := GF) q s ∗ confirmedsRO sl xs }}
      (App (Val (GoInstruction (GoStore (go.GoType.SliceType github_com.hashicorp.raft.examples.antithesis.check.Confirmed.ty))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"Confirmed"]) #sl)))
    {{ RET #(); stateOwn q { s with confirmed := xs } }} := by
  iintro %Φ ⟨Hq, #Hn⟩ HΦ
  iunfold stateOwn at Hq
  iNamed Hq
  icases (github_com.hashicorp.raft.examples.antithesis.check.State.State_access_store_Confirmed (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold stateOwn
  iexists _
  iframe Hp
  iapply stateFields_with_confirmed g s sl xs h
  iframe Hf
  iexact Hn

/-- `{ s with msgs := xs }`. -/
theorem stateFields_with_msgs (g : G.State) (s : State) (sl : GoSlice) (xs : List Fact) :
    stateFields (GF := GF) g s ∗ factsRO sl xs ⊢ stateFields { g with Msgs' := sl } { s with msgs := xs } := by
  iintro ⟨Hf, #Hn⟩
  iNamed Hf
  iunfold stateFields
  simp only
  have HWf' : ({ s with msgs := xs } : State).Wf := by
    exact HWf
  iframe
  iframe Hn
  ipureintro; exact ⟨HI, HWf'⟩

/-- `ns.Msgs = sl` on an owned successor: `{ s with msgs := xs }`. -/
theorem wp_set_msgs (q : Loc) (s : State) (sl : GoSlice) (xs : List Fact) :
    {{ stateOwn (GF := GF) q s ∗ factsRO sl xs }}
      (App (Val (GoInstruction (GoStore (go.GoType.SliceType github_com.hashicorp.raft.examples.antithesis.check.Fact.ty))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"Msgs"]) #sl)))
    {{ RET #(); stateOwn q { s with msgs := xs } }} := by
  iintro %Φ ⟨Hq, #Hn⟩ HΦ
  iunfold stateOwn at Hq
  iNamed Hq
  icases (github_com.hashicorp.raft.examples.antithesis.check.State.State_access_store_Msgs (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold stateOwn
  iexists _
  iframe Hp
  iapply stateFields_with_msgs g s sl xs
  iframe Hf
  iexact Hn

/-- `{ s with votes := xs }`. -/
theorem stateFields_with_votes (g : G.State) (s : State) (sl : GoSlice) (xs : List VoteRec) :
    stateFields (GF := GF) g s ∗ votesRO sl xs ⊢ stateFields { g with Votes' := sl } { s with votes := xs } := by
  iintro ⟨Hf, #Hn⟩
  iNamed Hf
  iunfold stateFields
  simp only
  have HWf' : ({ s with votes := xs } : State).Wf := by
    exact HWf
  iframe
  iframe Hn
  ipureintro; exact ⟨HI, HWf'⟩

/-- `ns.Votes = sl` on an owned successor: `{ s with votes := xs }`. -/
theorem wp_set_votes (q : Loc) (s : State) (sl : GoSlice) (xs : List VoteRec) :
    {{ stateOwn (GF := GF) q s ∗ votesRO sl xs }}
      (App (Val (GoInstruction (GoStore (go.GoType.SliceType github_com.hashicorp.raft.examples.antithesis.check.VoteRec.ty))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"Votes"]) #sl)))
    {{ RET #(); stateOwn q { s with votes := xs } }} := by
  iintro %Φ ⟨Hq, #Hn⟩ HΦ
  iunfold stateOwn at Hq
  iNamed Hq
  icases (github_com.hashicorp.raft.examples.antithesis.check.State.State_access_store_Votes (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold stateOwn
  iexists _
  iframe Hp
  iapply stateFields_with_votes g s sl xs
  iframe Hf
  iexact Hn

/-- `{ s with leaders := xs }`. -/
theorem stateFields_with_leaders (g : G.State) (s : State) (sl : GoSlice) (xs : List LeaderRec) :
    stateFields (GF := GF) g s ∗ leadersRO sl xs ⊢ stateFields { g with Leaders' := sl } { s with leaders := xs } := by
  iintro ⟨Hf, #Hn⟩
  iNamed Hf
  iunfold stateFields
  simp only
  have HWf' : ({ s with leaders := xs } : State).Wf := by
    exact HWf
  iframe
  iframe Hn
  ipureintro; exact ⟨HI, HWf'⟩

/-- `ns.Leaders = sl` on an owned successor: `{ s with leaders := xs }`. -/
theorem wp_set_leaders (q : Loc) (s : State) (sl : GoSlice) (xs : List LeaderRec) :
    {{ stateOwn (GF := GF) q s ∗ leadersRO sl xs }}
      (App (Val (GoInstruction (GoStore (go.GoType.SliceType github_com.hashicorp.raft.examples.antithesis.check.LeaderRec.ty))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"Leaders"]) #sl)))
    {{ RET #(); stateOwn q { s with leaders := xs } }} := by
  iintro %Φ ⟨Hq, #Hn⟩ HΦ
  iunfold stateOwn at Hq
  iNamed Hq
  icases (github_com.hashicorp.raft.examples.antithesis.check.State.State_access_store_Leaders (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold stateOwn
  iexists _
  iframe Hp
  iapply stateFields_with_leaders g s sl xs
  iframe Hf
  iexact Hn

/-- `{ s with ledLog := xs }`. -/
theorem stateFields_with_ledLog (g : G.State) (s : State) (sl : GoSlice) (xs : TermFn (List Entry)) :
    stateFields (GF := GF) g s ∗ termLogsRO sl xs ⊢ stateFields { g with LedLog' := sl } { s with ledLog := xs } := by
  iintro ⟨Hf, #Hn⟩
  iNamed Hf
  iunfold stateFields
  simp only
  have HWf' : ({ s with ledLog := xs } : State).Wf := by
    exact HWf
  iframe
  iframe Hn
  ipureintro; exact ⟨HI, HWf'⟩

/-- `ns.LedLog = sl` on an owned successor: `{ s with ledLog := xs }`. -/
theorem wp_set_ledLog (q : Loc) (s : State) (sl : GoSlice) (xs : TermFn (List Entry)) :
    {{ stateOwn (GF := GF) q s ∗ termLogsRO sl xs }}
      (App (Val (GoInstruction (GoStore (github_com.hashicorp.raft.examples.antithesis.check.TermLogs.ty))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"LedLog"]) #sl)))
    {{ RET #(); stateOwn q { s with ledLog := xs } }} := by
  iintro %Φ ⟨Hq, #Hn⟩ HΦ
  iunfold stateOwn at Hq
  iNamed Hq
  icases (github_com.hashicorp.raft.examples.antithesis.check.State.State_access_store_LedLog (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold stateOwn
  iexists _
  iframe Hp
  iapply stateFields_with_ledLog g s sl xs
  iframe Hf
  iexact Hn

/-- `{ s with ready := xs }`. -/
theorem stateFields_with_ready (g : G.State) (s : State) (sl : GoSlice) (xs : SSet) :
    stateFields (GF := GF) g s ∗ strsRO sl xs ⊢ stateFields { g with Ready' := sl } { s with ready := xs } := by
  iintro ⟨Hf, #Hn⟩
  iNamed Hf
  iunfold stateFields
  simp only
  have HWf' : ({ s with ready := xs } : State).Wf := by
    exact HWf
  iframe
  iframe Hn
  ipureintro; exact ⟨HI, HWf'⟩

/-- `ns.Ready = sl` on an owned successor: `{ s with ready := xs }`. -/
theorem wp_set_ready (q : Loc) (s : State) (sl : GoSlice) (xs : SSet) :
    {{ stateOwn (GF := GF) q s ∗ strsRO sl xs }}
      (App (Val (GoInstruction (GoStore (github_com.hashicorp.raft.examples.antithesis.check.Set'.ty))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"Ready"]) #sl)))
    {{ RET #(); stateOwn q { s with ready := xs } }} := by
  iintro %Φ ⟨Hq, #Hn⟩ HΦ
  iunfold stateOwn at Hq
  iNamed Hq
  icases (github_com.hashicorp.raft.examples.antithesis.check.State.State_access_store_Ready (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold stateOwn
  iexists _
  iframe Hp
  iapply stateFields_with_ready g s sl xs
  iframe Hf
  iexact Hn

/-- `{ s with undo := xs }`. -/
theorem stateFields_with_undo (g : G.State) (s : State) (sl : GoSlice) (xs : List (Option Undo))
    (h : xs.length = s.cfg.server.length) :
    stateFields (GF := GF) g s ∗ undosRO sl xs ⊢ stateFields { g with Undo' := sl } { s with undo := xs } := by
  iintro ⟨Hf, #Hn⟩
  iNamed Hf
  iunfold stateFields
  simp only
  have HWf' : ({ s with undo := xs } : State).Wf := by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, h12, h13, h14, h15⟩ := HWf
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h, h12, h13, h14, h15⟩
  iframe
  iframe Hn
  ipureintro; exact ⟨HI, HWf'⟩

/-- `ns.Undo = sl` on an owned successor: `{ s with undo := xs }`. -/
theorem wp_set_undo (q : Loc) (s : State) (sl : GoSlice) (xs : List (Option Undo))
    (h : xs.length = s.cfg.server.length) :
    {{ stateOwn (GF := GF) q s ∗ undosRO sl xs }}
      (App (Val (GoInstruction (GoStore (go.GoType.SliceType (go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.Undo.ty)))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"Undo"]) #sl)))
    {{ RET #(); stateOwn q { s with undo := xs } }} := by
  iintro %Φ ⟨Hq, #Hn⟩ HΦ
  iunfold stateOwn at Hq
  iNamed Hq
  icases (github_com.hashicorp.raft.examples.antithesis.check.State.State_access_store_Undo (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold stateOwn
  iexists _
  iframe Hp
  iapply stateFields_with_undo g s sl xs h
  iframe Hf
  iexact Hn

/-- `{ s with done := xs }`. -/
theorem stateFields_with_done (g : G.State) (s : State) (sl : GoSlice) (xs : List (List DoneItem))
    (h : xs.length = s.cfg.server.length) :
    stateFields (GF := GF) g s ∗ doneRO sl xs ⊢ stateFields { g with Done' := sl } { s with done := xs } := by
  iintro ⟨Hf, #Hn⟩
  iNamed Hf
  iunfold stateFields
  simp only
  have HWf' : ({ s with done := xs } : State).Wf := by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _, h13, h14, h15⟩ := HWf
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h, h13, h14, h15⟩
  iframe
  iframe Hn
  ipureintro; exact ⟨HI, HWf'⟩

/-- `ns.Done = sl` on an owned successor: `{ s with done := xs }`. -/
theorem wp_set_done (q : Loc) (s : State) (sl : GoSlice) (xs : List (List DoneItem))
    (h : xs.length = s.cfg.server.length) :
    {{ stateOwn (GF := GF) q s ∗ doneRO sl xs }}
      (App (Val (GoInstruction (GoStore (go.GoType.SliceType (go.GoType.SliceType github_com.hashicorp.raft.examples.antithesis.check.DoneItem.ty)))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"Done"]) #sl)))
    {{ RET #(); stateOwn q { s with done := xs } }} := by
  iintro %Φ ⟨Hq, #Hn⟩ HΦ
  iunfold stateOwn at Hq
  iNamed Hq
  icases (github_com.hashicorp.raft.examples.antithesis.check.State.State_access_store_Done (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold stateOwn
  iexists _
  iframe Hp
  iapply stateFields_with_done g s sl xs h
  iframe Hf
  iexact Hn

/-- `{ s with pending := xs }`. -/
theorem stateFields_with_pending (g : G.State) (s : State) (sl : GoSlice) (xs : List (Option Fact))
    (h : xs.length = s.cfg.server.length) :
    stateFields (GF := GF) g s ∗ pendingRO sl xs ⊢ stateFields { g with Pending' := sl } { s with pending := xs } := by
  iintro ⟨Hf, #Hn⟩
  iNamed Hf
  iunfold stateFields
  simp only
  have HWf' : ({ s with pending := xs } : State).Wf := by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, h14, h15⟩ := HWf
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h, h14, h15⟩
  iframe
  iframe Hn
  ipureintro; exact ⟨HI, HWf'⟩

/-- `ns.Pending = sl` on an owned successor: `{ s with pending := xs }`. -/
theorem wp_set_pending (q : Loc) (s : State) (sl : GoSlice) (xs : List (Option Fact))
    (h : xs.length = s.cfg.server.length) :
    {{ stateOwn (GF := GF) q s ∗ pendingRO sl xs }}
      (App (Val (GoInstruction (GoStore (go.GoType.SliceType (go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.Fact.ty)))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"Pending"]) #sl)))
    {{ RET #(); stateOwn q { s with pending := xs } }} := by
  iintro %Φ ⟨Hq, #Hn⟩ HΦ
  iunfold stateOwn at Hq
  iNamed Hq
  icases (github_com.hashicorp.raft.examples.antithesis.check.State.State_access_store_Pending (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold stateOwn
  iexists _
  iframe Hp
  iapply stateFields_with_pending g s sl xs h
  iframe Hf
  iexact Hn

/-- `{ s with chain := xs }`. -/
theorem stateFields_with_chain (g : G.State) (s : State) (sl : GoSlice) (xs : List Entry) :
    stateFields (GF := GF) g s ∗ logRO sl xs ⊢ stateFields { g with Chain' := sl } { s with chain := xs } := by
  iintro ⟨Hf, #Hn⟩
  iNamed Hf
  iunfold stateFields
  simp only
  have HWf' : ({ s with chain := xs } : State).Wf := by
    exact HWf
  iframe
  iframe Hn
  ipureintro; exact ⟨HI, HWf'⟩

/-- `ns.Chain = sl` on an owned successor: `{ s with chain := xs }`. -/
theorem wp_set_chain (q : Loc) (s : State) (sl : GoSlice) (xs : List Entry) :
    {{ stateOwn (GF := GF) q s ∗ logRO sl xs }}
      (App (Val (GoInstruction (GoStore (go.GoType.SliceType github_com.hashicorp.raft.examples.antithesis.check.Entry.ty))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"Chain"]) #sl)))
    {{ RET #(); stateOwn q { s with chain := xs } }} := by
  iintro %Φ ⟨Hq, #Hn⟩ HΦ
  iunfold stateOwn at Hq
  iNamed Hq
  icases (github_com.hashicorp.raft.examples.antithesis.check.State.State_access_store_Chain (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold stateOwn
  iexists _
  iframe Hp
  iapply stateFields_with_chain g s sl xs
  iframe Hf
  iexact Hn

/-- `{ s with termLen := xs }`. -/
theorem stateFields_with_termLen (g : G.State) (s : State) (sl : GoSlice) (xs : TermFn Int) :
    stateFields (GF := GF) g s ∗ termIntsRO sl xs ⊢ stateFields { g with TermLen' := sl } { s with termLen := xs } := by
  iintro ⟨Hf, #Hn⟩
  iNamed Hf
  iunfold stateFields
  simp only
  have HWf' : ({ s with termLen := xs } : State).Wf := by
    exact HWf
  iframe
  iframe Hn
  ipureintro; exact ⟨HI, HWf'⟩

/-- `ns.TermLen = sl` on an owned successor: `{ s with termLen := xs }`. -/
theorem wp_set_termLen (q : Loc) (s : State) (sl : GoSlice) (xs : TermFn Int) :
    {{ stateOwn (GF := GF) q s ∗ termIntsRO sl xs }}
      (App (Val (GoInstruction (GoStore (github_com.hashicorp.raft.examples.antithesis.check.TermInts.ty))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"TermLen"]) #sl)))
    {{ RET #(); stateOwn q { s with termLen := xs } }} := by
  iintro %Φ ⟨Hq, #Hn⟩ HΦ
  iunfold stateOwn at Hq
  iNamed Hq
  icases (github_com.hashicorp.raft.examples.antithesis.check.State.State_access_store_TermLen (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold stateOwn
  iexists _
  iframe Hp
  iapply stateFields_with_termLen g s sl xs
  iframe Hf
  iexact Hn

/-- `{ s with srvLen := xs }`. -/
theorem stateFields_with_srvLen (g : G.State) (s : State) (sl : GoSlice) (xs : List Int)
    (h : xs.length = s.cfg.server.length) :
    stateFields (GF := GF) g s ∗ intsRO sl xs ⊢ stateFields { g with SrvLen' := sl } { s with srvLen := xs } := by
  iintro ⟨Hf, #Hn⟩
  iNamed Hf
  iunfold stateFields
  simp only
  have HWf' : ({ s with srvLen := xs } : State).Wf := by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, h15⟩ := HWf
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h, h15⟩
  iframe
  iframe Hn
  ipureintro; exact ⟨HI, HWf'⟩

/-- `ns.SrvLen = sl` on an owned successor: `{ s with srvLen := xs }`. -/
theorem wp_set_srvLen (q : Loc) (s : State) (sl : GoSlice) (xs : List Int)
    (h : xs.length = s.cfg.server.length) :
    {{ stateOwn (GF := GF) q s ∗ intsRO sl xs }}
      (App (Val (GoInstruction (GoStore (go.GoType.SliceType go.int))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"SrvLen"]) #sl)))
    {{ RET #(); stateOwn q { s with srvLen := xs } }} := by
  iintro %Φ ⟨Hq, #Hn⟩ HΦ
  iunfold stateOwn at Hq
  iNamed Hq
  icases (github_com.hashicorp.raft.examples.antithesis.check.State.State_access_store_SrvLen (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold stateOwn
  iexists _
  iframe Hp
  iapply stateFields_with_srvLen g s sl xs h
  iframe Hf
  iexact Hn

/-- `{ s with viol := xs }`. -/
theorem stateFields_with_viol (g : G.State) (s : State) (sl : GoSlice) (xs : SSet) :
    stateFields (GF := GF) g s ∗ strsRO sl xs ⊢ stateFields { g with Viol' := sl } { s with viol := xs } := by
  iintro ⟨Hf, #Hn⟩
  iNamed Hf
  iunfold stateFields
  simp only
  have HWf' : ({ s with viol := xs } : State).Wf := by
    exact HWf
  iframe
  iframe Hn
  ipureintro; exact ⟨HI, HWf'⟩

/-- `ns.Viol = sl` on an owned successor: `{ s with viol := xs }`. -/
theorem wp_set_viol (q : Loc) (s : State) (sl : GoSlice) (xs : SSet) :
    {{ stateOwn (GF := GF) q s ∗ strsRO sl xs }}
      (App (Val (GoInstruction (GoStore (github_com.hashicorp.raft.examples.antithesis.check.Set'.ty))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"Viol"]) #sl)))
    {{ RET #(); stateOwn q { s with viol := xs } }} := by
  iintro %Φ ⟨Hq, #Hn⟩ HΦ
  iunfold stateOwn at Hq
  iNamed Hq
  icases (github_com.hashicorp.raft.examples.antithesis.check.State.State_access_store_Viol (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold stateOwn
  iexists _
  iframe Hp
  iapply stateFields_with_viol g s sl xs
  iframe Hf
  iexact Hn

/-- `{ s with tn := xs }`. -/
theorem stateFields_with_tn (g : G.State) (s : State) (sl : GoSlice) (xs : SSet) :
    stateFields (GF := GF) g s ∗ strsRO sl xs ⊢ stateFields { g with Tn' := sl } { s with tn := xs } := by
  iintro ⟨Hf, #Hn⟩
  iNamed Hf
  iunfold stateFields
  simp only
  have HWf' : ({ s with tn := xs } : State).Wf := by
    exact HWf
  iframe
  iframe Hn
  ipureintro; exact ⟨HI, HWf'⟩

/-- `ns.Tn = sl` on an owned successor: `{ s with tn := xs }`. -/
theorem wp_set_tn (q : Loc) (s : State) (sl : GoSlice) (xs : SSet) :
    {{ stateOwn (GF := GF) q s ∗ strsRO sl xs }}
      (App (Val (GoInstruction (GoStore (github_com.hashicorp.raft.examples.antithesis.check.Set'.ty))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"Tn"]) #sl)))
    {{ RET #(); stateOwn q { s with tn := xs } }} := by
  iintro %Φ ⟨Hq, #Hn⟩ HΦ
  iunfold stateOwn at Hq
  iNamed Hq
  icases (github_com.hashicorp.raft.examples.antithesis.check.State.State_access_store_Tn (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold stateOwn
  iexists _
  iframe Hp
  iapply stateFields_with_tn g s sl xs
  iframe Hf
  iexact Hn

/-- `{ s with junk := xs }`. -/
theorem stateFields_with_junk (g : G.State) (s : State) (sl : GoSlice) (xs : List Int)
    (h : xs.length = s.cfg.server.length) :
    stateFields (GF := GF) g s ∗ intsRO sl xs ⊢ stateFields { g with Junk' := sl } { s with junk := xs } := by
  iintro ⟨Hf, #Hn⟩
  iNamed Hf
  iunfold stateFields
  simp only
  have HWf' : ({ s with junk := xs } : State).Wf := by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _⟩ := HWf
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h⟩
  iframe
  iframe Hn
  ipureintro; exact ⟨HI, HWf'⟩

/-- `ns.Junk = sl` on an owned successor: `{ s with junk := xs }`. -/
theorem wp_set_junk (q : Loc) (s : State) (sl : GoSlice) (xs : List Int)
    (h : xs.length = s.cfg.server.length) :
    {{ stateOwn (GF := GF) q s ∗ intsRO sl xs }}
      (App (Val (GoInstruction (GoStore (go.GoType.SliceType go.int))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"Junk"]) #sl)))
    {{ RET #(); stateOwn q { s with junk := xs } }} := by
  iintro %Φ ⟨Hq, #Hn⟩ HΦ
  iunfold stateOwn at Hq
  iNamed Hq
  icases (github_com.hashicorp.raft.examples.antithesis.check.State.State_access_store_Junk (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold stateOwn
  iexists _
  iframe Hp
  iapply stateFields_with_junk g s sl xs h
  iframe Hf
  iexact Hn

/-- `{ s with i := sint.Z w }` (`Step`'s `ns.I = s.I + 1`). -/
theorem stateFields_with_i (g : G.State) (s : State) (w : w64) :
    stateFields (GF := GF) g s ⊢ stateFields { g with I' := w } { s with i := sint.Z w } := by
  iintro Hf
  iNamed Hf
  iunfold stateFields
  simp only
  have HWf' : ({ s with i := sint.Z w } : State).Wf := by
    exact HWf
  iframe
  try (ipureintro; exact ⟨rfl, HWf'⟩)
  try (ipureintro; exact HWf')

/-- `ns.I = w` on an owned successor: `{ s with i := sint.Z w }`. -/
theorem wp_set_i (q : Loc) (s : State) (w : w64) :
    {{ stateOwn (GF := GF) q s }}
      (App (Val (GoInstruction (GoStore go.int)))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"I"]) #w)))
    {{ RET #(); stateOwn q { s with i := sint.Z w } }} := by
  iintro %Φ Hq HΦ
  iunfold stateOwn at Hq
  iNamed Hq
  icases (github_com.hashicorp.raft.examples.antithesis.check.State.State_access_store_I (GF := GF) q g w).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold stateOwn
  iexists _
  iframe Hp
  iapply stateFields_with_i g s w
  iexact Hf

/-- A read-only state's step counter `s.I` (`Checker`'s `c.State.I - 1`), its field alone. -/
theorem stateRO_I (p : Loc) (s : State) :
    stateRO (GF := GF) p s ⊢ ∃ w : w64,
      p.[github_com.hashicorp.raft.examples.antithesis.check.State, go!"I"] ↦□ w ∗ ⌜sint.Z w = s.i⌝ := by
  iintro #H
  iunfold stateRO at H
  iNamed H
  iNamed Hf
  iStructNamed Hp
  iexists g.I'
  iframe I
  ipureintro; exact HI

/-- A successor built, frozen: read-only from now on. -/
theorem stateOwn_persist (q : Loc) (s : State) : stateOwn (GF := GF) q s ⊢ |==> stateRO q s := by
  iintro Hq
  iunfold stateOwn at Hq
  iNamed Hq
  ipersist Hp
  imodintro
  iunfold stateRO
  iexists g
  iframe Hp Hf

/-- An owned successor holds its state (a successor's fields read before it is frozen, as
`Boot`'s `out.Undo = undo` after `Restart`, `Track` reading `ns.Log[k]`): its fields, the struct
owned. -/
theorem stateOwn_fields (q : Loc) (s : State) :
    stateOwn (GF := GF) q s ⊢ ∃ g : G.State, q ↦ g ∗ stateFields g s := by
  iintro Hq
  iunfold stateOwn at Hq
  iNamed Hq
  iexists g
  iframe Hp Hf

end laws

end HraftCheck
end EtcdGrove
end Perennial
