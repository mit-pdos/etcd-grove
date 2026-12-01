/-
Lean-first (no Rocq counterpart).

# What each of a split `Ready`'s images holds (2026-11-29, #66), pure

`run` writes the images `saveReady` returns (`ReadyImgs`) one after another. Each write moves the
durable state of the `Ready`'s batch, from a write point (`KdWst.at`) or after its enter (`done`), by a
move (`KdStepOk`: none, the batch's enter, or a cut to a later write point), and the image holds the
state it moves to. `PlanFrom w Is`: the images `Is`, written from `w`, each a file `openStorage` accepts
holding the state its write moves to, ending at the enter.

The images' states, from the image `M` before the `Ready` holding the durable state `S`:

* `cutAt_none_next`, `cutAt_some_next`: a cut is `S.next` at `S`'s term and vote;
* `cut_none_ok`, `cut_snap_ok`: the chunks' and the snapshot's images hold their cuts (`img_next_ok`,
  `img_next_snap_ok`);
* `cutOk_ents`, `cutOk_snap`: `entsSplit`/`snapSplit` on `M` are raft's `CutOkLe` (and `CutOk` short of
  all the entries) on `S`;
* (2026-12-01, #66 T3a) `cut_holds`: a cut image holds the state at its write point, the cut (a `Ready`
  that keeps the term and the vote, `CutOkAt`) or the lag cut (one that changes either, `CutOkLag`:
  its writes 1 to 3 before the hard state, `holds_lagOf`, in `StorageHolds`' lag disjunct).
-/
module

public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.SplitDefs
public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kvraft

open go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- Where a `Ready`'s writes are: at a write point of its batch, or past its enter. -/
inductive KdWst where
  | at (wp : WritePt)
  | done

/-- The durable state there. -/
def KdWst.S (st st' : NodeDriverState) : KdWst → RaftState
  | .at wp => st.cutState st' wp
  | .done => st'.durable

/-- **One write's move** from `w` to `w'`: none, or from a write point the batch's enter (`live`) or a
cut (`kdMoveOk`; 2026-12-01, #66 T3a: or a lag cut, `CutOkLag`). -/
def KdStepOk (st st' : NodeDriverState) : KdWst → Option KdMove → KdWst → Prop
  | w, none, w' => w' = w
  | .at wp, some .live, w' => w' = .done
  | .at wp, some (.cut wp'), w' => (st.CutOkAt st' wp' ∨ st.CutOkLag st' wp') ∧ wp.le wp' ∧ w' = .at wp'
  | .done, some _, _ => False

/-- **The images written from `w`** (see the file header). (2026-12-01, #66 T3a: each holding its state in
`StorageHolds`, the lag disjunct allowed; until then `StorageHoldsTV`.) -/
def PlanFrom (st st' : NodeDriverState) : KdWst → List StorFile → Prop
  | w, [] => w = .done
  | w, I :: rest => KdFileOk I ∧ ∃ mv w', KdStepOk st st' w mv w' ∧
      StorageHolds (w'.S st st') (kdContents (some I)) ∧ PlanFrom st st' w' rest

/-- The cut's commit index without a snapshot (`RaftState.cutAt`). -/
def cutCommit (S : RaftState) (es : List EntryM) : w64 :=
  match es.head? with
  | some e0 => if uint.Z S.commit < uint.Z e0.Index' then S.commit else e0.Index' - W64 1
  | none => S.commit

theorem cutAt_none_next (S : RaftState) (es : List EntryM) (c : Nat) (hc : c ≠ 0) :
    S.cutAt none es c = S.next S.term S.vote (cutCommit S es) none (es.take c) := by
  simp only [RaftState.cutAt, if_neg hc, RaftState.next, cutCommit]
  cases es <;> rfl

theorem cutAt_some_next (S : RaftState) (sv : SnapshotM) (es : List EntryM) (c : Nat) :
    S.cutAt (some sv) es c = S.next S.term S.vote sv.Metadata'.Index' (some sv) (es.take c) := by
  simp [RaftState.cutAt, RaftState.next]

theorem imgSetHardState_imgAppend (I : StorFile) (k : Nat) (es : List EntryM) (hs : HardStateM) :
    imgSetHardState (imgAppend I k es) hs = imgAppend (imgSetHardState I hs) k es := by
  unfold imgAppend imgSetHardState; split <;> rfl

/-- `imgSetHardState` of the image's own hard state. -/
theorem imgSetHardState_self (I : StorFile) : imgSetHardState I I.hs = I := by
  cases I; rfl

/-- `imgHoldsAt` past the image's start is the durable log's term there. -/
theorem imgHoldsAt_iff (S : RaftState) (M : StorFile) (Hh : StorageHoldsTV S (kdContents (some M)))
    (i t : w64) (hi : uint.nat M.prev < uint.nat i) :
    imgHoldsAt M i t ↔ plogTermAt S.base S.ents i = some t := by
  obtain ⟨H1, -, H3, -⟩ := Hh
  simp only [kdContents] at H1 H3
  have HbZ : uint.Z S.base.index' ≤ uint.Z M.prev := H1
  unfold imgHoldsAt plogTermAt
  rw [if_neg (by word), if_neg (by word)]
  unfold RaftState.entsFrom at H3
  simp only at H3
  have Hj : (uint.Z i - uint.Z S.base.index' - 1).toNat =
      (uint.Z M.prev - uint.Z S.base.index').toNat + (uint.nat i - uint.nat M.prev - 1) := by word
  rw [Hj, ← List.getElem?_drop, ← H3]
  constructor
  · intro ⟨_, _, h⟩; simpa using h
  · intro h
    refine ⟨hi, ?_, by simpa using h⟩
    rcases Nat.lt_or_ge (uint.nat i - uint.nat M.prev - 1) M.ents.length with hl | hl
    · omega
    · rw [List.getElem?_eq_none hl] at h; cases h

/-- **`snapSplit` is raft's `CutOkLe` for the snapshot.** At #66 landing point A the driver splits only
`CutOk` Readys (this Go check; a whole write otherwise); T3b removes the check. -/
theorem cutOk_snap (S : RaftState) (M : StorFile) (Hh : StorageHoldsTV S (kdContents (some M)))
    (sv : SnapshotM) (es : List EntryM) (c : Nat) (hc : c ≤ es.length)
    (Hs : SnapSplitP M sv) : CutOkLe S (some sv) es c := by
  obtain ⟨Hp, Hn⟩ := Hs
  refine ⟨hc, ?_, ?_⟩
  · have := Hh.1; simp only [kdContents] at this; word
  · intro h; exact Hn ((imgHoldsAt_iff S M Hh _ _ Hp).2 h)

/-- **`entsSplit` is raft's `CutOkLe` for the entries.** At #66 landing point A the driver splits only
`CutOk` Readys (this Go check; a whole write otherwise); T3b removes the check (the divergence witness
from raft's append path). -/
theorem cutOk_ents (S : RaftState) (M : StorFile) (Hh : StorageHoldsTV S (kdContents (some M)))
    (es : List EntryM) (c : Nat) (hc : c ≤ es.length)
    (He : EntsSplitP M es) (G9 : ∀ e0, es.head? = some e0 → uint.nat e0.Index' ≤ S.last + 1) :
    CutOkLe S none es c := by
  refine ⟨hc, ?_⟩
  intro _ e0 h0
  cases es with
  | nil => cases h0
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at h0
    subst h0
    obtain ⟨Hp, Hn⟩ := He
    refine ⟨?_, G9 _ rfl, ?_⟩
    · have := Hh.1; simp only [kdContents] at this; word
    · intro h; exact Hn ((imgHoldsAt_iff S M Hh _ _ Hp).2 h)

/-- `CutOkLe` short of all the entries is `CutOk`. -/
theorem CutOkLe.cutOk {S : RaftState} {snap : Option SnapshotM} {es : List EntryM} {k : Nat}
    (h : CutOkLe S snap es k) (hk : k = 0 ∨ k < es.length) : CutOk S snap es k := by
  refine ⟨hk, ?_⟩
  have h2 := h.2
  cases snap <;> exact h2

/-! ### The lag cut's image -/

/-- A storage holding `C` has `C`'s last term. -/
theorem plogLast_term_of_holds {C : RaftState} {σ : StorContents} (H : StorageHolds C σ) :
    (plogLast σ.base σ.ents).term' = (plogLast C.base C.ents).term' := by
  obtain ⟨H1, H2, H3, -⟩ := H
  unfold RaftState.entsFrom at H3
  rw [H3]
  generalize hd : (uint.Z σ.base.index' - uint.Z C.base.index').toNat = d at H3 ⊢
  unfold plogLast
  by_cases hl : d < C.ents.length
  · have Hd : (C.ents.drop d).getLast? = C.ents.getLast? := by
      rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, List.getElem?_drop, List.length_drop]
      congr 1; omega
    rw [Hd]
    cases hx : C.ents.getLast? with
    | some e => rfl
    | none => rw [List.getLast?_eq_none_iff] at hx; rw [hx] at hl; cases hl
  · have hnil : C.ents.drop d = [] := List.drop_eq_nil_of_le (by omega)
    rw [hnil]
    simp only [List.getLast?_nil]
    unfold plogTermAt at H2
    by_cases h1 : uint.Z σ.base.index' < uint.Z C.base.index'
    · omega
    rw [if_neg h1] at H2
    by_cases h2 : uint.Z σ.base.index' = uint.Z C.base.index'
    · rw [if_pos h2] at H2
      have hd0 : d = 0 := by omega
      have hc : C.ents = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hc]
      exact (Option.some.inj H2).symm
    · rw [if_neg h2] at H2
      have hlt : (uint.Z σ.base.index' - uint.Z C.base.index' - 1).toNat < C.ents.length := by
        refine Classical.byContradiction fun hc => ?_
        rw [List.getElem?_eq_none (by omega)] at H2
        cases H2
      have hidx : (uint.Z σ.base.index' - uint.Z C.base.index' - 1).toNat = C.ents.length - 1 := by
        omega
      rw [hidx] at H2
      rw [List.getLast?_eq_getElem?]
      cases hx : C.ents[C.ents.length - 1]? with
      | none => rw [hx] at H2; cases H2
      | some e =>
        rw [hx] at H2
        simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at H2
        simp only [entId]
        exact H2.symm

/-- **A cut image holds the cut as raft restarts it** (`RaftState.lagOf`): a storage holding a cut `C`
of `S0` (its term `S0`'s) with the term and vote written (`StorageHoldsTV`) holds `C` raised to its last
term, no vote, in `StorageHolds`' lag disjunct, if that is above `S0`'s term. -/
theorem holds_lagOf (S0 C : RaftState) (σ : StorContents) (H : StorageHoldsTV C σ)
    (Ht : C.term = S0.term) : StorageHolds (S0.lagOf C) σ := by
  unfold RaftState.lagOf
  split
  · rename_i hlt
    have Hl := plogLast_term_of_holds H.holds
    obtain ⟨h1, h2, h3, h4, -, h6, h7, h8, h9⟩ := H
    refine ⟨h1, h2, h3, .inr ⟨?_, Hl, rfl⟩, h6, h7, h8, h9⟩
    rw [Hl, h4, Ht]; exact hlt
  · exact H.holds

/-- **A cut image's write point and state** (2026-12-01, #66 T3a): at a point that writes neither the
term nor the vote, the snapshot iff the `Ready` has one, something of the batch, within `CutOkLe` (and
short of all the entries if the `Ready` keeps the term and the vote), a storage holding the cut there
(`StorageHoldsTV`) is a cut point (`CutOkAt`) or a lag cut point (`CutOkLag`), and holds the state
there (`StorageHolds`). -/
theorem cut_holds (st st' : NodeDriverState) (wp : WritePt) (es : List EntryM) (L : Option SnapLoan)
    (Hhd : st'.handling = some (es, L)) (Htv : wp.tv = false) (Hsn : wp.snap = L.isSome)
    (Hk : L.isSome ∨ 0 < wp.k) (Hc : CutOkLe st.durable (L.map (·.snap)) es wp.k)
    (Hr : st'.hardState.Term' = st.durable.term ∧ st'.hardState.Vote' = st.durable.vote →
      wp.k = 0 ∨ wp.k < es.length)
    (σ : StorContents) (HI : StorageHoldsTV (st.durable.cutAt (L.map (·.snap)) es wp.k) σ) :
    (st.CutOkAt st' wp ∨ st.CutOkLag st' wp) ∧ StorageHolds (st.cutState st' wp) σ := by
  by_cases Hkept : st'.hardState.Term' = st.durable.term ∧ st'.hardState.Vote' = st.durable.vote
  · refine ⟨Or.inl ⟨Htv, Hkept.1, Hkept.2, es, L, Hhd, Hsn, CutOkLe.cutOk Hc (Hr Hkept)⟩, ?_⟩
    have Hcs : st.cutState st' wp = st.durable.cutAt (L.map (·.snap)) es wp.k := by
      unfold NodeDriverState.cutState
      rw [Hhd]
      simp only [Htv, Bool.false_eq_true, ↓reduceIte, Hkept, not_true_eq_false, false_and]
      cases L with
      | none => cases wp.snap <;> rfl
      | some _ => simp only [Option.isSome_some] at Hsn; simp [Hsn]
    rw [Hcs]; exact HI.holds
  · have Hlag : st.CutOkLag st' wp := ⟨Htv, Hkept, es, L, Hhd, Hsn, Hk, Hc⟩
    refine ⟨Or.inr Hlag, ?_⟩
    rw [NodeDriverState.cutState_lag st st' wp es L Hhd Hlag]
    exact holds_lagOf _ _ _ HI (RaftState.cutAt_term _ _ _ _)

/-! ### Plans, generically -/

theorem plan_done (st st' : NodeDriverState) (A : StorFile) (hA : KdFileOk A)
    (hS : StorageHoldsTV st'.durable (kdContents (some A))) : PlanFrom st st' .done [A] :=
  ⟨hA, none, .done, rfl, hS.holds, rfl⟩

theorem plan_live (st st' : NodeDriverState) (wp : WritePt) (A : StorFile) (hA : KdFileOk A)
    (hS : StorageHoldsTV st'.durable (kdContents (some A))) : PlanFrom st st' (.at wp) [A] :=
  ⟨hA, some .live, .done, rfl, hS.holds, rfl⟩

/-- Write 3 (if taken) enters the batch, the image after it then moves nothing; or the latter enters it
(a `Ready` that keeps the term and the vote). -/
theorem plan_tail (st st' : NodeDriverState) (wp : WritePt) (b3 : Bool) (A3 A : StorFile)
    (h3 : b3 = true → KdFileOk A3 ∧ StorageHoldsTV st'.durable (kdContents (some A3)))
    (hA : KdFileOk A) (hS : StorageHoldsTV st'.durable (kdContents (some A))) :
    PlanFrom st st' (.at wp) ((if b3 then [A3] else []) ++ [A]) := by
  cases b3
  · exact plan_live st st' wp A hA hS
  · obtain ⟨h1, h2⟩ := h3 rfl
    exact ⟨h1, some .live, .done, rfl, h2.holds, plan_done st st' A hA hS⟩

/-- (2026-12-01, #66 T3a) Write 3 (if taken) a cut at all the entries (`n`), then the image after it
enters the batch (a `Ready` that changes the term or the vote: its hard state written last). -/
theorem plan_tail_cut (st st' : NodeDriverState) (b : Bool) (n : Nat) (b3 : Bool) (A3 A : StorFile)
    (h3 : b3 = true → (st.CutOkAt st' ⟨b, n, false⟩ ∨ st.CutOkLag st' ⟨b, n, false⟩) ∧ KdFileOk A3 ∧
      StorageHolds (st.cutState st' ⟨b, n, false⟩) (kdContents (some A3)))
    (hA : KdFileOk A) (hS : StorageHoldsTV st'.durable (kdContents (some A))) :
    ∀ k1, k1 ≤ n → PlanFrom st st' (.at ⟨b, k1, false⟩) ((if b3 then [A3] else []) ++ [A]) := by
  intro k1 hk1
  cases b3
  · exact plan_live st st' _ A hA hS
  · obtain ⟨hc, h1, h2⟩ := h3 rfl
    exact ⟨h1, some (.cut ⟨b, n, false⟩), .at ⟨b, n, false⟩, ⟨hc, ⟨id, hk1, id⟩, rfl⟩, h2,
      plan_live st st' _ A hA hS⟩

/-- The chunks, each a cut further, up to `n`. -/
theorem plan_chunks (st st' : NodeDriverState) (b : Bool) (n : Nat) (img : Nat → StorFile)
    (rest : List StorFile) :
    ∀ (cs : List Nat) (k0 : Nat), cs.Pairwise (· < ·) → (∀ c ∈ cs, k0 < c ∧ c ≤ n) → k0 ≤ n →
    (∀ c ∈ cs, (st.CutOkAt st' ⟨b, c, false⟩ ∨ st.CutOkLag st' ⟨b, c, false⟩) ∧ KdFileOk (img c) ∧
      StorageHolds (st.cutState st' ⟨b, c, false⟩) (kdContents (some (img c)))) →
    (∀ k1, k0 ≤ k1 → k1 ≤ n → PlanFrom st st' (.at ⟨b, k1, false⟩) rest) →
    PlanFrom st st' (.at ⟨b, k0, false⟩) (cs.map img ++ rest) := by
  intro cs
  induction cs with
  | nil => intro k0 _ _ hk0 _ hr; simpa using hr k0 (Nat.le_refl _) hk0
  | cons c cs ih =>
    intro k0 hp hgt hk0 hc hr
    obtain ⟨hcut, hok, hS⟩ := hc c (List.mem_cons_self ..)
    rw [List.pairwise_cons] at hp
    have hgc := hgt c (List.mem_cons_self ..)
    refine ⟨hok, some (.cut ⟨b, c, false⟩), .at ⟨b, c, false⟩,
      ⟨hcut, ⟨id, Nat.le_of_lt hgc.1, id⟩, rfl⟩, hS, ?_⟩
    exact ih c hp.2 (fun c' h => ⟨hp.1 c' h, (hgt c' (List.mem_cons_of_mem _ h)).2⟩) hgc.2
      (fun c' h => hc c' (List.mem_cons_of_mem _ h))
      (fun k1 h h' => hr k1 (Nat.le_trans (Nat.le_of_lt hgc.1) h) h')

/-! ### A split `Ready`'s images -/

theorem cutState_none (st st' : NodeDriverState) (es : List EntryM) (Hhd : st'.handling = some (es, none))
    (Hkept : st'.hardState.Term' = st.durable.term ∧ st'.hardState.Vote' = st.durable.vote)
    (c : Nat) : st.cutState st' ⟨false, c, false⟩ = st.durable.cutAt none es c := by
  unfold NodeDriverState.cutState; rw [Hhd]
  simp only [Bool.false_eq_true, ↓reduceIte, Hkept, and_self, not_true_eq_false, false_and]

theorem cutState_some (st st' : NodeDriverState) (es : List EntryM) (l : SnapLoan)
    (Hhd : st'.handling = some (es, some l))
    (Hkept : st'.hardState.Term' = st.durable.term ∧ st'.hardState.Vote' = st.durable.vote)
    (c : Nat) : st.cutState st' ⟨true, c, false⟩ = st.durable.cutAt (some l.snap) es c := by
  unfold NodeDriverState.cutState; rw [Hhd]
  simp only [Bool.false_eq_true, ↓reduceIte, Hkept, and_self, not_true_eq_false, false_and,
    Option.map_some]

/-- (2026-12-01, #66 T3a) The image of write 3 (the image after the `Ready` with the hard state before
it): the `Ready`'s snapshot (if any) and all its entries on the image before it. -/
theorem saveAfter_hs_old (M : StorFile) (so : Option SnapshotM) (ch : Bool) (h : HardStateM) (k : Nat)
    (es : List EntryM) : imgSetHardState (saveAfter M so ch h k es) M.hs = imgAppend (snapImg M so) k es := by
  unfold saveAfter
  rw [imgSetHardState_imgAppend]
  cases ch <;> cases so <;> rfl

/-- **A chunk's image, without a snapshot, holds its cut** (`entsSplit` held: the entries start past
the log's start; the image's commit index below them). -/
theorem cut_none_ok (S : RaftState) (M : StorFile) (es : List EntryM) (k c : Nat)
    (HSM : StorageHoldsTV S (kdContents (some M))) (HMok : KdFileOk M)
    (Hidx : ∀ (j : Nat) (e : EntryM), es[j]? = some e → uint.nat e.Index' = k + j)
    (Hwf : ∀ e ∈ es, EntWf e) (Hfit : k + es.length ≤ 2 ^ 61)
    (G9 : k ≤ S.last + 1) (Gc : uint.nat M.hs.Commit' < k) (He : EntsSplitP M es)
    (hc1 : 1 ≤ c) :
    KdFileOk (imgAppend M k (es.take c)) ∧
      StorageHoldsTV (S.cutAt none es c) (kdContents (some (imgAppend M k (es.take c)))) := by
  obtain ⟨e0, rest, rfl⟩ : ∃ e0 rest, es = e0 :: rest := by
    cases es with
    | nil => exact absurd He id
    | cons a b => exact ⟨a, b, rfl⟩
  have Hk0 : uint.nat e0.Index' = k := by have := Hidx 0 e0 rfl; omega
  obtain ⟨Hp, -⟩ := He
  have H6 := HSM.2.2.2.2.2.1
  have H7 := HSM.2.2.2.2.2.2.1
  simp only [kdContents, StorContents.b, StorContents.commit] at H6 H7
  have Hsm := HMok.2.2.2.2.2.2.1
  have Hk61 : k < 2 ^ 61 := by have := Hfit; simp only [List.length_cons] at this; omega
  have Hcc : uint.nat (cutCommit S (e0 :: rest)) =
      if uint.nat S.commit < k then uint.nat S.commit else k - 1 := by
    unfold cutCommit
    simp only [List.head?_cons]
    by_cases h : uint.nat S.commit < k
    · rw [if_pos (by word), if_pos h]
    · rw [if_neg (by word), if_neg h]; word
  have Hne : (e0 :: rest).take c ≠ [] := by cases c <;> simp_all
  rw [cutAt_none_next S _ c (by omega)]
  have H := img_next_ok M S M.hs S.term S.vote (cutCommit S (e0 :: rest)) ((e0 :: rest).take c) k
    HSM HMok ⟨HSM.2.2.2.1, HSM.2.2.2.2.1⟩
    (by rw [Hcc]; split <;> omega) (by rw [Hcc]; split <;> omega)
    Hsm
    (fun j e he => Hidx j e (by rw [List.getElem?_take] at he; split at he; exact he; cases he))
    (fun e he => Hwf e (List.mem_of_mem_take he))
    (fun _ => by rw [List.length_take]; omega)
    (by
      have Hb := HSM.1
      simp only [kdContents] at Hb
      have Hbk : uint.nat S.base.index' < k := by
        have : uint.nat M.prev ≤ uint.nat e0.Index' := by omega
        word
      unfold RaftState.last
      rw [next_ents_past S _ _ _ _ k Hne
        (fun j e he => Hidx j e (by rw [List.getElem?_take] at he; split at he; exact he; cases he)) Hbk]
      simp only [RaftState.next, List.length_append, List.length_take]
      unfold RaftState.last at G9
      rw [Hcc]; split <;> omega)
    (fun _ => G9) (fun _ => by omega) (fun _ => by omega)
  rw [imgSetHardState_self] at H
  exact H

/-- **The snapshot's image, alone or with a chunk, holds its cut** (the image's commit index below the
snapshot). -/
theorem cut_snap_ok (S : RaftState) (M : StorFile) (sv : SnapshotM) (es : List EntryM) (c : Nat)
    (HSM : StorageHoldsTV S (kdContents (some M)))
    (Hsw : SnapWf sv) (Hpos : 0 < uint.Z sv.Metadata'.Index') (H61 : uint.Z sv.Metadata'.Index' < 2 ^ 61)
    (Hidx : ∀ (j : Nat) (e : EntryM), es[j]? = some e →
      uint.nat e.Index' = uint.nat sv.Metadata'.Index' + 1 + j)
    (Hwf : ∀ e ∈ es, EntWf e)
    (Hfit : uint.nat sv.Metadata'.Index' + 1 + es.length ≤ 2 ^ 61)
    (Gc : uint.nat M.hs.Commit' < uint.nat sv.Metadata'.Index') :
    KdFileOk (imgAppend (imgApplySnapshot M sv) (uint.nat sv.Metadata'.Index' + 1) (es.take c)) ∧
      StorageHoldsTV (S.cutAt (some sv) es c)
        (kdContents (some (imgAppend (imgApplySnapshot M sv) (uint.nat sv.Metadata'.Index' + 1)
          (es.take c)))) := by
  rw [cutAt_some_next]
  have Hidx' : ∀ (j : Nat) (e : EntryM), (es.take c)[j]? = some e →
      uint.nat e.Index' = uint.nat sv.Metadata'.Index' + 1 + j :=
    fun j e he => Hidx j e (by rw [List.getElem?_take] at he; split at he; exact he; cases he)
  have H := img_next_snap_ok M S M.hs S.term S.vote sv.Metadata'.Index' sv (es.take c) Hsw Hpos H61
    Hidx' (fun e he => Hwf e (List.mem_of_mem_take he))
    (by rw [List.length_take]; omega) ⟨HSM.2.2.2.1, HSM.2.2.2.2.1⟩ (by omega) (Nat.le_refl _)
    (by
      unfold RaftState.last
      simp only [RaftState.next]
      omega)
  rw [show imgSetHardState (imgApplySnapshot M sv) M.hs = imgApplySnapshot M sv from rfl] at H
  exact H

/-- **A split `Ready` without a snapshot**: its chunks are cuts; write 3 (if taken) enters the batch
(a `Ready` that keeps the term and the vote) or is a lag cut at all the entries (one that changes
either: 2026-12-01, #66 T3a), and the image after it enters the batch. -/
theorem split_plan_none (st st' : NodeDriverState) (M A : StorFile) (ch : Bool) (k : Nat)
    (es : List EntryM) (cs : List Nat)
    (Hhd : st'.handling = some (es, none))
    (HSM : StorageHoldsTV st.durable (kdContents (some M))) (HMok : KdFileOk M)
    (Hidx : ∀ (j : Nat) (e : EntryM), es[j]? = some e → uint.nat e.Index' = k + j)
    (Hwf : ∀ e ∈ es, EntWf e) (Hfit : es ≠ [] → k + es.length ≤ 2 ^ 61)
    (G9 : es ≠ [] → k ≤ st.durable.last + 1) (Gc : es ≠ [] → uint.nat M.hs.Commit' < k)
    (Hcs : ChunkCuts es.length cs)
    (hA : KdFileOk A ∧ StorageHoldsTV st'.durable (kdContents (some A)))
    (HA3 : imgSetHardState A M.hs = imgAppend M k es)
    (h3 : write3B M none ch es = true →
      st'.hardState.Term' = st.durable.term ∧ st'.hardState.Vote' = st.durable.vote →
      KdFileOk (imgSetHardState A M.hs) ∧ StorageHoldsTV st'.durable (kdContents (some (imgSetHardState A M.hs)))) :
    PlanFrom st st' (.at WritePt.init) (splitPre M none ch A k es cs ++ [A]) := by
  have Hss : snapSplitB M none = false := rfl
  unfold splitPre
  rw [Hss]
  simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_assoc]
  have G9' : es ≠ [] → ∀ e0, es.head? = some e0 → uint.nat e0.Index' ≤ st.durable.last + 1 := by
    intro Hne e0 h0
    cases es with
    | nil => cases h0
    | cons a r =>
      simp only [List.head?_cons, Option.some.injEq] at h0; subst h0
      have := Hidx 0 a rfl; have := G9 Hne; omega
  have Hcut : ∀ c, 1 ≤ c → c ≤ es.length → EntsSplitP M es →
      (st'.hardState.Term' = st.durable.term ∧ st'.hardState.Vote' = st.durable.vote → c < es.length) →
      (st.CutOkAt st' ⟨false, c, false⟩ ∨ st.CutOkLag st' ⟨false, c, false⟩) ∧
      KdFileOk (imgAppend M k (es.take c)) ∧
      StorageHolds (st.cutState st' ⟨false, c, false⟩) (kdContents (some (imgAppend M k (es.take c)))) := by
    intro c hc1 hcl He hr
    have Hne : es ≠ [] := by intro h; subst h; exact He
    obtain ⟨hok, hS⟩ := cut_none_ok _ M es k c HSM HMok Hidx Hwf (Hfit Hne) (G9 Hne) (Gc Hne) He hc1
    obtain ⟨h1, h2⟩ := cut_holds st st' ⟨false, c, false⟩ es none Hhd rfl rfl
      (Or.inr (show 0 < c by omega)) (cutOk_ents _ M HSM es c hcl He (G9' Hne))
      (fun hk => Or.inr (hr hk)) _ hS
    exact ⟨h1, hok, h2⟩
  have Htail : ∀ k1, k1 ≤ es.length → PlanFrom st st' (.at ⟨false, k1, false⟩)
      ((if write3B M none ch es then [imgSetHardState A M.hs] else []) ++ [A]) := by
    by_cases Hkept : st'.hardState.Term' = st.durable.term ∧ st'.hardState.Vote' = st.durable.vote
    · intro k1 _
      exact plan_tail st st' _ _ _ _ (fun h => h3 h Hkept) hA.1 hA.2
    · refine plan_tail_cut st st' false es.length _ _ _ ?_ hA.1 hA.2
      intro hw
      have He : EntsSplitP M es := (by simpa [write3B, snapSplitB] using hw : ch = true ∧ _).2
      have Hne : es ≠ [] := by intro h; subst h; exact He
      have H1 : 1 ≤ es.length := by cases es with | nil => exact absurd rfl Hne | cons _ _ => simp
      obtain ⟨c1, c2, c3⟩ := Hcut es.length H1 (Nat.le_refl _) He (fun h => absurd h Hkept)
      rw [List.take_length] at c2 c3
      rw [HA3]
      exact ⟨c1, c2, c3⟩
  by_cases hcb : chunksB M none es = true
  · rw [if_pos hcb]
    have He : EntsSplitP M es := by simpa [chunksB] using hcb
    have Hcb0 : chunkBase M none = M := rfl
    rw [Hcb0]
    refine plan_chunks st st' false es.length (fun c => imgAppend M k (es.take c)) _ cs 0 Hcs.1
      (fun c h => ⟨(Hcs.2 c h).1, Nat.le_of_lt (Hcs.2 c h).2⟩) (Nat.zero_le _) ?_
      (fun k1 _ hk1 => Htail k1 hk1)
    intro c hc
    have Hc := Hcs.2 c hc
    exact Hcut c Hc.1 (Nat.le_of_lt Hc.2) He (fun _ => Hc.2)
  · rw [if_neg hcb]
    exact Htail 0 (Nat.zero_le _)

/-- **A split `Ready` with a snapshot**: the snapshot alone (if taken) and its chunks are cuts; write 3
(if taken) enters the batch (a `Ready` that keeps the term and the vote) or is a lag cut at all the
entries (one that changes either: 2026-12-01, #66 T3a), and the image after it enters the batch. -/
theorem split_plan_snap (st st' : NodeDriverState) (M A : StorFile) (ch : Bool) (l : SnapLoan)
    (es : List EntryM) (cs : List Nat)
    (Hhd : st'.handling = some (es, some l))
    (HSM : StorageHoldsTV st.durable (kdContents (some M)))
    (Hsw : SnapWf l.snap) (Hpos : 0 < uint.Z l.snap.Metadata'.Index')
    (H61 : uint.Z l.snap.Metadata'.Index' < 2 ^ 61)
    (Hidx : ∀ (j : Nat) (e : EntryM), es[j]? = some e →
      uint.nat e.Index' = uint.nat l.snap.Metadata'.Index' + 1 + j)
    (Hwf : ∀ e ∈ es, EntWf e)
    (Hfit : uint.nat l.snap.Metadata'.Index' + 1 + es.length ≤ 2 ^ 61)
    (Gc : uint.nat M.hs.Commit' < uint.nat l.snap.Metadata'.Index')
    (Hcs : ChunkCuts es.length cs)
    (hA : KdFileOk A ∧ StorageHoldsTV st'.durable (kdContents (some A)))
    (HA3 : imgSetHardState A M.hs =
      imgAppend (imgApplySnapshot M l.snap) (uint.nat l.snap.Metadata'.Index' + 1) es)
    (h3 : write3B M (some l.snap) ch es = true →
      st'.hardState.Term' = st.durable.term ∧ st'.hardState.Vote' = st.durable.vote →
      KdFileOk (imgSetHardState A M.hs) ∧ StorageHoldsTV st'.durable (kdContents (some (imgSetHardState A M.hs)))) :
    PlanFrom st st' (.at WritePt.init)
      (splitPre M (some l.snap) ch A (uint.nat l.snap.Metadata'.Index' + 1) es cs ++ [A]) := by
  have Hcut : ∀ c, c ≤ es.length → SnapSplitP M l.snap →
      (st'.hardState.Term' = st.durable.term ∧ st'.hardState.Vote' = st.durable.vote →
        c = 0 ∨ c < es.length) →
      (st.CutOkAt st' ⟨true, c, false⟩ ∨ st.CutOkLag st' ⟨true, c, false⟩) ∧
      KdFileOk (imgAppend (imgApplySnapshot M l.snap) (uint.nat l.snap.Metadata'.Index' + 1) (es.take c)) ∧
      StorageHolds (st.cutState st' ⟨true, c, false⟩)
        (kdContents (some (imgAppend (imgApplySnapshot M l.snap) (uint.nat l.snap.Metadata'.Index' + 1)
          (es.take c)))) := by
    intro c hcl Hs hr
    obtain ⟨hok, hS⟩ := cut_snap_ok _ M l.snap es c HSM Hsw Hpos H61 Hidx Hwf Hfit Gc
    obtain ⟨h1, h2⟩ := cut_holds st st' ⟨true, c, false⟩ es (some l) Hhd rfl rfl (Or.inl rfl)
      (cutOk_snap _ M HSM l.snap es c hcl Hs) hr _ hS
    exact ⟨h1, hok, h2⟩
  unfold splitPre
  simp only [List.append_assoc]
  by_cases hss : snapSplitB M (some l.snap) = true
  · have Hs : SnapSplitP M l.snap := by simpa [snapSplitB] using hss
    have Htail : ∀ k1, k1 ≤ es.length → PlanFrom st st' (.at ⟨true, k1, false⟩)
        ((if write3B M (some l.snap) ch es then [imgSetHardState A M.hs] else []) ++ [A]) := by
      by_cases Hkept : st'.hardState.Term' = st.durable.term ∧ st'.hardState.Vote' = st.durable.vote
      · intro k1 _
        exact plan_tail st st' _ _ _ _ (fun h => h3 h Hkept) hA.1 hA.2
      · refine plan_tail_cut st st' true es.length _ _ _ ?_ hA.1 hA.2
        intro _
        obtain ⟨c1, c2, c3⟩ := Hcut es.length (Nat.le_refl _) Hs (fun h => absurd h Hkept)
        rw [List.take_length] at c2 c3
        rw [HA3]
        exact ⟨c1, c2, c3⟩
    rw [if_pos hss]
    have Hb0 : chunkBase M (some l.snap) = imgApplySnapshot M l.snap := by
      unfold chunkBase; rw [if_pos hss]; rfl
    rw [Hb0]
    obtain ⟨hcut0, hok0, hS0⟩ := Hcut 0 (Nat.zero_le _) Hs (fun _ => Or.inl rfl)
    have Hi0 : imgAppend (imgApplySnapshot M l.snap) (uint.nat l.snap.Metadata'.Index' + 1) (es.take 0) =
        snapImg M (some l.snap) := by simp [imgAppend, snapImg]
    rw [Hi0] at hok0 hS0
    simp only [List.cons_append, List.nil_append]
    refine ⟨hok0, some (.cut ⟨true, 0, false⟩), .at ⟨true, 0, false⟩,
      ⟨hcut0, ⟨fun _ => rfl, Nat.le_refl _, id⟩, rfl⟩, hS0, ?_⟩
    by_cases hcb : chunksB M (some l.snap) es = true
    · rw [if_pos hcb]
      refine plan_chunks st st' true es.length _ _ cs 0 Hcs.1
        (fun c h => ⟨(Hcs.2 c h).1, Nat.le_of_lt (Hcs.2 c h).2⟩) (Nat.zero_le _) ?_
        (fun k1 _ hk1 => Htail k1 hk1)
      intro c hc
      exact Hcut c (Nat.le_of_lt (Hcs.2 c hc).2) Hs (fun _ => Or.inr (Hcs.2 c hc).2)
    · rw [if_neg hcb]
      exact Htail 0 (Nat.zero_le _)
  · rw [if_neg hss]
    have hss' : snapSplitB M (some l.snap) = false := by simpa using hss
    have hcb : chunksB M (some l.snap) es = false := by simp [chunksB, hss']
    have hw3 : write3B M (some l.snap) ch es = false := by simp [write3B, hss']
    rw [hcb, hw3]
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
    exact plan_live st st' _ _ hA.1 hA.2

/-- **The images of a `Ready` without a snapshot, planned** from `w0`: the batch's write point (a cut
batch, written), or past its enter (a commit-only batch, entered at once; no entries). -/
theorem plan_none (st st' : NodeDriverState) (M : StorFile) (ch : Bool) (h : HardStateM) (k : Nat)
    (es : List EntryM) (write : Bool) (Is : List StorFile) (w0 : KdWst)
    (HR : ReadyImgs M none ch h k es write Is)
    (Hw0 : w0 = .done ∧ es = [] ∨ w0 = .at WritePt.init ∧ write = true)
    (hA : KdFileOk (saveAfter M none ch h k es) ∧
      StorageHoldsTV st'.durable (kdContents (some (saveAfter M none ch h k es))))
    (Hsp : w0 = .at WritePt.init → ∀ cs, ChunkCuts es.length cs →
      PlanFrom st st' (.at WritePt.init)
        (splitPre M none ch (saveAfter M none ch h k es) k es cs ++ [saveAfter M none ch h k es])) :
    PlanFrom st st' w0 Is := by
  unfold ReadyImgs at HR
  cases write
  · simp only [Bool.false_eq_true, ↓reduceIte] at HR
    subst HR
    rcases Hw0 with ⟨rfl, -⟩ | ⟨-, h⟩
    · rfl
    · cases h
  · simp only [↓reduceIte] at HR
    obtain ⟨cs, Hcs, rfl⟩ := HR
    rcases Hw0 with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
    · -- no entries: no split image
      have hp : splitPre M none ch (saveAfter M none ch h k []) k [] cs = [] := by
        have h0 : decide (EntsSplitP M ([] : List EntryM)) = false := rfl
        simp [splitPre, snapSplitB, chunksB, write3B, h0]
      rw [hp, List.nil_append]; exact plan_done st st' _ hA.1 hA.2
    · exact Hsp rfl cs Hcs

/-- The images' snapshots: the image's before the `Ready`, or the `Ready`'s. -/
theorem readyImgs_snap (M : StorFile) (so : Option SnapshotM) (ch : Bool) (h : HardStateM) (k : Nat)
    (es : List EntryM) (write : Bool) (Is : List StorFile)
    (HR : ReadyImgs M so ch h k es write Is) :
    ∀ I ∈ Is, I.snap = (snapImg M so).snap := by
  have Hsa : (saveAfter M so ch h k es).snap = (snapImg M so).snap := by
    unfold saveAfter; rw [imgAppend_snap]; cases ch <;> rfl
  unfold ReadyImgs at HR
  cases write
  · simp only [Bool.false_eq_true, ↓reduceIte] at HR; subst HR; intro I h; cases h
  · simp only [↓reduceIte] at HR
    obtain ⟨cs, -, rfl⟩ := HR
    intro I hI
    rcases List.mem_append.1 hI with h1 | h1
    · simp only [splitPre, List.mem_append] at h1
      rcases h1 with (h1 | h1) | h1
      · split at h1
        · simp at h1; subst h1; rfl
        · cases h1
      · split at h1
        · simp only [List.mem_map] at h1
          obtain ⟨c, -, rfl⟩ := h1
          rw [imgAppend_snap]
          unfold chunkBase; split
          · rfl
          · cases so with
            | none => rfl
            | some sv => simp_all [chunksB]
        · cases h1
      · split at h1
        · simp at h1; subst h1; exact Hsa
        · cases h1
    · simp at h1; subst h1; exact Hsa

/-- The images' log start and hard state: the image's after the snapshot, and its own hard state or
the image's after the `Ready`. -/
theorem readyImgs_shape (M : StorFile) (so : Option SnapshotM) (ch : Bool) (h : HardStateM) (k : Nat)
    (es : List EntryM) (write : Bool) (Is : List StorFile)
    (HR : ReadyImgs M so ch h k es write Is) :
    ∀ I ∈ Is, I.prev = (snapImg M so).prev ∧
      (I.hs = M.hs ∨ I.hs = (saveAfter M so ch h k es).hs) := by
  have Hsa : (saveAfter M so ch h k es).prev = (snapImg M so).prev := by
    unfold saveAfter; rw [imgAppend_prev]; cases ch <;> rfl
  have Hsh : (snapImg M so).hs = M.hs := by cases so <;> rfl
  unfold ReadyImgs at HR
  cases write
  · simp only [Bool.false_eq_true, ↓reduceIte] at HR; subst HR; intro I h; cases h
  · simp only [↓reduceIte] at HR
    obtain ⟨cs, -, rfl⟩ := HR
    intro I hI
    rcases List.mem_append.1 hI with h1 | h1
    · simp only [splitPre, List.mem_append] at h1
      rcases h1 with (h1 | h1) | h1
      · split at h1
        · simp at h1; subst h1; exact ⟨rfl, Or.inl Hsh⟩
        · cases h1
      · split at h1
        · simp only [List.mem_map] at h1
          obtain ⟨c, -, rfl⟩ := h1
          rw [imgAppend_prev, imgAppend_hs]
          unfold chunkBase; split
          · exact ⟨rfl, Or.inl Hsh⟩
          · cases so with
            | none => exact ⟨rfl, Or.inl rfl⟩
            | some sv => simp_all [chunksB]
        · cases h1
      · split at h1
        · simp at h1; subst h1; exact ⟨Hsa, Or.inl rfl⟩
        · cases h1
    · simp at h1; subst h1; exact ⟨Hsa, Or.inr rfl⟩

/-- **The images of a `Ready` with a snapshot, planned** from the batch's first write point (always
written). -/
theorem plan_snap (st st' : NodeDriverState) (M : StorFile) (sv : SnapshotM) (ch : Bool) (h : HardStateM)
    (k : Nat) (es : List EntryM) (Is : List StorFile)
    (HR : ReadyImgs M (some sv) ch h k es true Is)
    (Hsp : ∀ cs, ChunkCuts es.length cs →
      PlanFrom st st' (.at WritePt.init)
        (splitPre M (some sv) ch (saveAfter M (some sv) ch h k es) k es cs ++
          [saveAfter M (some sv) ch h k es])) :
    PlanFrom st st' (.at WritePt.init) Is := by
  unfold ReadyImgs at HR
  simp only [↓reduceIte] at HR
  obtain ⟨cs, Hcs, rfl⟩ := HR
  exact Hsp cs Hcs

/-- (2026-12-01, #66 T3a) The stored log's last term, `imgLastTerm`. -/
theorem plogLast_kdContents (f : StorFile) :
    (plogLast (kdContents (some f)).base (kdContents (some f)).ents).term' = imgLastTerm f := by
  simp only [kdContents, plogLast, imgLastTerm]
  cases f.ents.getLast? <;> rfl

/-- (2026-12-01, #66 T3a) **`openStorage`'s raise of a file that holds `S`** (in `StorageHolds`, the
lag disjunct allowed) holds `S` with its term and vote, given that `S`'s log's last term is at most its
term (raft's `raftState_lastTerm`): under the lag disjunct the raise fires, to `S`'s term with no vote,
`S`'s; otherwise it does not fire. -/
theorem holds_raise (S : RaftState) (f : StorFile) (H : StorageHolds S (kdContents (some f)))
    (Hlt : uint.Z (plogLast S.base S.ents).term' ≤ uint.Z S.term) :
    StorageHoldsTV S (kdContents (some (imgRaise f))) := by
  have Hl := plogLast_term_of_holds H
  rw [plogLast_kdContents] at Hl
  obtain ⟨h1, h2, h3, h4, h6, h7, h8, h9⟩ := H
  rcases h4 with ⟨ht, hv⟩ | ⟨hlt, heq, hv0⟩
  · have Hr : imgRaise f = f := by
      unfold imgRaise
      rw [if_neg]
      intro hc
      simp only [kdContents] at ht
      rw [Hl, ht] at hc
      omega
    rw [Hr]
    exact ⟨h1, h2, h3, ht, hv, h6, h7, h8, h9⟩
  · rw [plogLast_kdContents] at hlt heq
    have Hr : imgRaise f = imgSetHardState f { f.hs with Term' := imgLastTerm f, Vote' := W64 0 } := by
      unfold imgRaise
      rw [if_pos (by simpa [kdContents] using hlt)]
    rw [Hr]
    exact ⟨h1, h2, h3, heq, hv0.symm, h6, h7, h8, h9⟩

end pure

end kvraft
end EtcdGrove
end Perennial
