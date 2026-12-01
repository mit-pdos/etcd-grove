/-
Lean-first (no Rocq counterpart).

# What each of a `Ready`'s images holds (2026-11-29, #66), pure

`run` writes the images `saveReady` returns (`ReadyImgs`) one after another. Each write moves the
durable state of the `Ready`'s batch, from a write point (`KdWst.at`) or after its enter (`done`), by a
move (`KdStepOk`: none, the batch's enter, or a cut to a later write point), and the image holds the
state it moves to. `PlanFrom w Is`: the images `Is`, written from `w`, each a file `openStorage` accepts
holding the state its write moves to, ending at the enter.

The images' states, from the image `M` before the `Ready` holding the durable state `S`
(2026-12-01, #66 T3: the sequential driver):

* `cutAt_none_next`, `cutAt_some_next`: a cut is `S.next` at `S`'s term and vote;
* `cut_none_ok`, `cut_snap_ok`: the entries' and the snapshot's images hold their cuts (`img_next_ok`,
  `img_next_snap_ok`);
* `cut_holds`: a cut image holds the state at its write point, the cut (a `Ready` that keeps the term
  and the vote, `CutOkAt`) or the lag cut (one that changes either, `CutOkLag`: its images before the
  hard state, `holds_lagOf`, in `StorageHolds`' lag disjunct); raft's cut laws check nothing of the log;
* `plan_ents`, `split_plan_none`, `split_plan_snap`: the snapshot's image and every entry's image a
  cut, but, for a `Ready` that keeps the term and the vote, the last entry's image, which enters the
  batch (the commit lags); the image after the `Ready` then moves nothing, or enters it.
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

/-- **A cut image's write point and state** (2026-12-01, #66 T3): at a point that writes neither the
term nor the vote, the snapshot iff the `Ready` has one, something of the batch, within its entries
(and short of all of them if the `Ready` keeps the term and the vote), a storage holding the cut there
(`StorageHoldsTV`) is a cut point (`CutOkAt`) or a lag cut point (`CutOkLag`), and holds the state
there (`StorageHolds`). No condition on the log: raft's cut laws take none. -/
theorem cut_holds (st st' : NodeDriverState) (wp : WritePt) (es : List EntryM) (L : Option SnapLoan)
    (Hhd : st'.handling = some (es, L)) (Htv : wp.tv = false) (Hsn : wp.snap = L.isSome)
    (Hk : L.isSome ∨ 0 < wp.k) (Hle : wp.k ≤ es.length)
    (Hr : st'.hardState.Term' = st.durable.term ∧ st'.hardState.Vote' = st.durable.vote →
      wp.k = 0 ∨ wp.k < es.length)
    (σ : StorContents) (HI : StorageHoldsTV (st.durable.cutAt (L.map (·.snap)) es wp.k) σ) :
    (st.CutOkAt st' wp ∨ st.CutOkLag st' wp) ∧ StorageHolds (st.cutState st' wp) σ := by
  by_cases Hkept : st'.hardState.Term' = st.durable.term ∧ st'.hardState.Vote' = st.durable.vote
  · refine ⟨Or.inl ⟨Htv, Hkept.1, Hkept.2, es, L, Hhd, Hsn, Hr Hkept⟩, ?_⟩
    have Hcs : st.cutState st' wp = st.durable.cutAt (L.map (·.snap)) es wp.k := by
      unfold NodeDriverState.cutState
      rw [Hhd]
      simp only [Htv, Bool.false_eq_true, ↓reduceIte, Hkept, not_true_eq_false, false_and]
      cases L with
      | none => cases wp.snap <;> rfl
      | some _ => simp only [Option.isSome_some] at Hsn; simp [Hsn]
    rw [Hcs]; exact HI.holds
  · have Hlag : st.CutOkLag st' wp := ⟨Htv, Hkept, es, L, Hhd, Hsn, Hk, Hle⟩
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

/-- **Cuts, one image each** (2026-12-01, #66 T3): from the write point `⟨b, j, false⟩`, the images
`img (j + 1)`, ..., `img (j + m)`, each a cut one entry further, then `rest`. -/
theorem plan_cuts (st st' : NodeDriverState) (b : Bool) (img : Nat → StorFile) (rest : List StorFile) :
    ∀ (m j : Nat),
    (∀ c, j < c → c ≤ j + m → (st.CutOkAt st' ⟨b, c, false⟩ ∨ st.CutOkLag st' ⟨b, c, false⟩) ∧
      KdFileOk (img c) ∧ StorageHolds (st.cutState st' ⟨b, c, false⟩) (kdContents (some (img c)))) →
    PlanFrom st st' (.at ⟨b, j + m, false⟩) rest →
    PlanFrom st st' (.at ⟨b, j, false⟩) ((List.range m).map (fun i => img (j + i + 1)) ++ rest) := by
  intro m
  induction m with
  | zero => intro j _ hr; simpa using hr
  | succ m ih =>
    intro j hc hr
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
    have hf : ((fun i => img (j + i + 1)) ∘ Nat.succ) = (fun i => img (j + 1 + i + 1)) := by
      funext i; simp only [Function.comp_apply, Nat.succ_eq_add_one]; congr 1; omega
    rw [hf]
    obtain ⟨hcut, hok, hS⟩ := hc (j + 1) (by omega) (by omega)
    refine ⟨hok, some (.cut ⟨b, j + 1, false⟩), .at ⟨b, j + 1, false⟩,
      ⟨hcut, ⟨id, Nat.le_succ j, id⟩, rfl⟩, hS, ?_⟩
    exact ih (j + 1) (fun c h1 h2 => hc c (by omega) (by omega))
      (by rw [show j + 1 + m = j + (m + 1) by omega]; exact hr)

/-- **The entries' images, planned** (2026-12-01, #66 T3) from `⟨b, 0, false⟩` (after the snapshot's
image if `b`), then the image after the `Ready`: each entry's image a cut, but, for a `Ready` that keeps
the term and the vote, the last one, which enters the batch (the image after it then moves nothing). -/
theorem plan_ents (st st' : NodeDriverState) (b : Bool) (n : Nat) (img : Nat → StorFile) (A : StorFile)
    (Hcut : ∀ c, 1 ≤ c → c ≤ n →
      (st'.hardState.Term' = st.durable.term ∧ st'.hardState.Vote' = st.durable.vote → c < n) →
      (st.CutOkAt st' ⟨b, c, false⟩ ∨ st.CutOkLag st' ⟨b, c, false⟩) ∧ KdFileOk (img c) ∧
      StorageHolds (st.cutState st' ⟨b, c, false⟩) (kdContents (some (img c))))
    (hA : KdFileOk A ∧ StorageHoldsTV st'.durable (kdContents (some A)))
    (h3 : st'.hardState.Term' = st.durable.term ∧ st'.hardState.Vote' = st.durable.vote → 0 < n →
      KdFileOk (img n) ∧ StorageHoldsTV st'.durable (kdContents (some (img n)))) :
    PlanFrom st st' (.at ⟨b, 0, false⟩) ((List.range n).map (fun i => img (0 + i + 1)) ++ [A]) := by
  by_cases Hkept : st'.hardState.Term' = st.durable.term ∧ st'.hardState.Vote' = st.durable.vote
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; exact plan_live st st' _ A hA.1 hA.2
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [List.range_succ, List.map_append, List.append_assoc]
      refine plan_cuts st st' b img _ m 0
        (fun c h1 h2 => Hcut c (by omega) (by omega) (fun _ => by omega)) ?_
      obtain ⟨h31, h32⟩ := h3 Hkept hn
      simp only [List.map_cons, List.map_nil, List.singleton_append]
      rw [show 0 + m + 1 = m + 1 by omega]
      exact ⟨h31, some .live, .done, rfl, h32.holds, plan_done st st' A hA.1 hA.2⟩
  · exact plan_cuts st st' b img [A] n 0
      (fun c h1 h2 => Hcut c (by omega) (by omega) (fun h => absurd h Hkept))
      (plan_live st st' _ A hA.1 hA.2)

/-- `entImgs` as `plan_ents` lists it. -/
theorem entImgs_eq (B : StorFile) (k : Nat) (es : List EntryM) :
    entImgs B k es = (List.range es.length).map (fun i => imgAppend B k (es.take (0 + i + 1))) := by
  simp [entImgs]

/-! ### A `Ready`'s images -/

/-- **An entry's image, without a snapshot, holds its cut** (the entries start past the image's log
start and its commit index). -/
theorem cut_none_ok (S : RaftState) (M : StorFile) (es : List EntryM) (k c : Nat)
    (HSM : StorageHoldsTV S (kdContents (some M))) (HMok : KdFileOk M)
    (Hidx : ∀ (j : Nat) (e : EntryM), es[j]? = some e → uint.nat e.Index' = k + j)
    (Hwf : ∀ e ∈ es, EntWf e) (Hfit : k + es.length ≤ 2 ^ 61)
    (G9 : k ≤ S.last + 1) (Gc : uint.nat M.hs.Commit' < k) (Gk : uint.nat M.prev < k)
    (Hne0 : es ≠ []) (hc1 : 1 ≤ c) :
    KdFileOk (imgAppend M k (es.take c)) ∧
      StorageHoldsTV (S.cutAt none es c) (kdContents (some (imgAppend M k (es.take c)))) := by
  obtain ⟨e0, rest, rfl⟩ : ∃ e0 rest, es = e0 :: rest := by
    cases es with
    | nil => exact absurd rfl Hne0
    | cons a b => exact ⟨a, b, rfl⟩
  have Hk0 : uint.nat e0.Index' = k := by have := Hidx 0 e0 rfl; omega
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

/-- **The snapshot's image, alone or with entries, holds its cut** (the image's commit index below the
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

/-- **A `Ready` without a snapshot** (2026-12-01, #66 T3): each entry's image a cut (but the last for a
`Ready` that keeps the term and the vote, which enters the batch), then the image after it. -/
theorem split_plan_none (st st' : NodeDriverState) (M A : StorFile) (k : Nat) (es : List EntryM)
    (Hhd : st'.handling = some (es, none))
    (HSM : StorageHoldsTV st.durable (kdContents (some M))) (HMok : KdFileOk M)
    (Hidx : ∀ (j : Nat) (e : EntryM), es[j]? = some e → uint.nat e.Index' = k + j)
    (Hwf : ∀ e ∈ es, EntWf e) (Hfit : es ≠ [] → k + es.length ≤ 2 ^ 61)
    (G9 : es ≠ [] → k ≤ st.durable.last + 1) (Gc : es ≠ [] → uint.nat M.hs.Commit' < k)
    (Gk : es ≠ [] → uint.nat M.prev < k)
    (hA : KdFileOk A ∧ StorageHoldsTV st'.durable (kdContents (some A)))
    (HA3 : imgSetHardState A M.hs = imgAppend M k es)
    (h3 : st'.hardState.Term' = st.durable.term ∧ st'.hardState.Vote' = st.durable.vote →
      KdFileOk (imgSetHardState A M.hs) ∧
        StorageHoldsTV st'.durable (kdContents (some (imgSetHardState A M.hs)))) :
    PlanFrom st st' (.at WritePt.init) (splitPre M none k es ++ [A]) := by
  have Hsp : splitPre M none k es = entImgs M k es := by simp [splitPre, snapImg]
  rw [Hsp, entImgs_eq]
  refine plan_ents st st' false es.length (fun c => imgAppend M k (es.take c)) A ?_ hA ?_
  · intro c hc1 hcl hr
    have Hne : es ≠ [] := by intro h; subst h; simp at hcl; omega
    obtain ⟨hok, hS⟩ := cut_none_ok _ M es k c HSM HMok Hidx Hwf (Hfit Hne) (G9 Hne) (Gc Hne) (Gk Hne)
      Hne hc1
    obtain ⟨h1, h2⟩ := cut_holds st st' ⟨false, c, false⟩ es none Hhd rfl rfl
      (Or.inr (show 0 < c by omega)) hcl (fun hk => Or.inr (hr hk)) _ hS
    exact ⟨h1, hok, h2⟩
  · intro Hkept _
    simp only [List.take_length]
    rw [← HA3]
    exact h3 Hkept

/-- **A `Ready` with a snapshot** (2026-12-01, #66 T3): the snapshot's image a cut, then each entry's
image a cut (but the last for a `Ready` that keeps the term and the vote, which enters the batch), then
the image after it. -/
theorem split_plan_snap (st st' : NodeDriverState) (M A : StorFile) (l : SnapLoan) (es : List EntryM)
    (Hhd : st'.handling = some (es, some l))
    (HSM : StorageHoldsTV st.durable (kdContents (some M)))
    (Hsw : SnapWf l.snap) (Hpos : 0 < uint.Z l.snap.Metadata'.Index')
    (H61 : uint.Z l.snap.Metadata'.Index' < 2 ^ 61)
    (Hidx : ∀ (j : Nat) (e : EntryM), es[j]? = some e →
      uint.nat e.Index' = uint.nat l.snap.Metadata'.Index' + 1 + j)
    (Hwf : ∀ e ∈ es, EntWf e)
    (Hfit : uint.nat l.snap.Metadata'.Index' + 1 + es.length ≤ 2 ^ 61)
    (Gc : uint.nat M.hs.Commit' < uint.nat l.snap.Metadata'.Index')
    (hA : KdFileOk A ∧ StorageHoldsTV st'.durable (kdContents (some A)))
    (HA3 : imgSetHardState A M.hs =
      imgAppend (imgApplySnapshot M l.snap) (uint.nat l.snap.Metadata'.Index' + 1) es)
    (h3 : st'.hardState.Term' = st.durable.term ∧ st'.hardState.Vote' = st.durable.vote →
      KdFileOk (imgSetHardState A M.hs) ∧
        StorageHoldsTV st'.durable (kdContents (some (imgSetHardState A M.hs)))) :
    PlanFrom st st' (.at WritePt.init)
      (splitPre M (some l.snap) (uint.nat l.snap.Metadata'.Index' + 1) es ++ [A]) := by
  have Hcut : ∀ c, c ≤ es.length →
      (st'.hardState.Term' = st.durable.term ∧ st'.hardState.Vote' = st.durable.vote →
        c = 0 ∨ c < es.length) →
      (st.CutOkAt st' ⟨true, c, false⟩ ∨ st.CutOkLag st' ⟨true, c, false⟩) ∧
      KdFileOk (imgAppend (imgApplySnapshot M l.snap) (uint.nat l.snap.Metadata'.Index' + 1) (es.take c)) ∧
      StorageHolds (st.cutState st' ⟨true, c, false⟩)
        (kdContents (some (imgAppend (imgApplySnapshot M l.snap) (uint.nat l.snap.Metadata'.Index' + 1)
          (es.take c)))) := by
    intro c hcl hr
    obtain ⟨hok, hS⟩ := cut_snap_ok _ M l.snap es c HSM Hsw Hpos H61 Hidx Hwf Hfit Gc
    obtain ⟨h1, h2⟩ := cut_holds st st' ⟨true, c, false⟩ es (some l) Hhd rfl rfl (Or.inl rfl) hcl hr _ hS
    exact ⟨h1, hok, h2⟩
  have Hsp : splitPre M (some l.snap) (uint.nat l.snap.Metadata'.Index' + 1) es =
      imgApplySnapshot M l.snap ::
        entImgs (imgApplySnapshot M l.snap) (uint.nat l.snap.Metadata'.Index' + 1) es := by
    simp [splitPre, snapImg]
  rw [Hsp, entImgs_eq, List.cons_append]
  obtain ⟨hcut0, hok0, hS0⟩ := Hcut 0 (Nat.zero_le _) (fun _ => Or.inl rfl)
  have Hi0 : imgAppend (imgApplySnapshot M l.snap) (uint.nat l.snap.Metadata'.Index' + 1) (es.take 0) =
      imgApplySnapshot M l.snap := by simp [imgAppend]
  rw [Hi0] at hok0 hS0
  refine ⟨hok0, some (.cut ⟨true, 0, false⟩), .at ⟨true, 0, false⟩,
    ⟨hcut0, ⟨fun _ => rfl, Nat.le_refl _, id⟩, rfl⟩, hS0, ?_⟩
  refine plan_ents st st' true es.length
    (fun c => imgAppend (imgApplySnapshot M l.snap) (uint.nat l.snap.Metadata'.Index' + 1) (es.take c))
    A ?_ hA ?_
  · intro c _ hcl hr
    exact Hcut c hcl (fun hk => Or.inr (hr hk))
  · intro Hkept _
    simp only [List.take_length]
    rw [← HA3]
    exact h3 Hkept

/-- **The images of a `Ready` without a snapshot, planned** from `w0`: the batch's write point (a cut
batch, written), or past its enter (a commit-only batch, entered at once; no entries). -/
theorem plan_none (st st' : NodeDriverState) (M : StorFile) (ch : Bool) (h : HardStateM) (k : Nat)
    (es : List EntryM) (write : Bool) (Is : List StorFile) (w0 : KdWst)
    (HR : ReadyImgs M none ch h k es write Is)
    (Hw0 : w0 = .done ∧ es = [] ∨ w0 = .at WritePt.init ∧ write = true)
    (hA : KdFileOk (saveAfter M none ch h k es) ∧
      StorageHoldsTV st'.durable (kdContents (some (saveAfter M none ch h k es))))
    (Hsp : w0 = .at WritePt.init →
      PlanFrom st st' (.at WritePt.init) (splitPre M none k es ++ [saveAfter M none ch h k es])) :
    PlanFrom st st' w0 Is := by
  unfold ReadyImgs at HR
  cases write
  · simp only [Bool.false_eq_true, ↓reduceIte] at HR
    subst HR
    rcases Hw0 with ⟨rfl, -⟩ | ⟨-, h⟩
    · rfl
    · cases h
  · simp only [↓reduceIte] at HR
    subst HR
    rcases Hw0 with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
    · -- no entries: no other image
      have hp : splitPre M none k ([] : List EntryM) = [] := by simp [splitPre, entImgs]
      rw [hp, List.nil_append]; exact plan_done st st' _ hA.1 hA.2
    · exact Hsp rfl

/-- The members of `splitPre`: the snapshot's image (if any), or an image on it with some entries. -/
theorem mem_splitPre {M : StorFile} {so : Option SnapshotM} {k : Nat} {es : List EntryM} {I : StorFile}
    (h : I ∈ splitPre M so k es) : I = snapImg M so ∨ ∃ l, I = imgAppend (snapImg M so) k l := by
  simp only [splitPre, entImgs, List.mem_append, List.mem_map] at h
  rcases h with h | ⟨i, -, rfl⟩
  · left; split at h
    · simpa using h
    · cases h
  · right; exact ⟨_, rfl⟩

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
    subst HR
    intro I hI
    rcases List.mem_append.1 hI with h1 | h1
    · rcases mem_splitPre h1 with rfl | ⟨l, rfl⟩
      · rfl
      · rw [imgAppend_snap]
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
    subst HR
    intro I hI
    rcases List.mem_append.1 hI with h1 | h1
    · rcases mem_splitPre h1 with rfl | ⟨l, rfl⟩
      · exact ⟨rfl, Or.inl Hsh⟩
      · rw [imgAppend_prev, imgAppend_hs]; exact ⟨rfl, Or.inl Hsh⟩
    · simp at h1; subst h1; exact ⟨Hsa, Or.inr rfl⟩

/-- **The images of a `Ready` with a snapshot, planned** from the batch's first write point (always
written). -/
theorem plan_snap (st st' : NodeDriverState) (M : StorFile) (sv : SnapshotM) (ch : Bool) (h : HardStateM)
    (k : Nat) (es : List EntryM) (Is : List StorFile)
    (HR : ReadyImgs M (some sv) ch h k es true Is)
    (Hsp : PlanFrom st st' (.at WritePt.init)
        (splitPre M (some sv) k es ++ [saveAfter M (some sv) ch h k es])) :
    PlanFrom st st' (.at WritePt.init) Is := by
  unfold ReadyImgs at HR
  simp only [↓reduceIte] at HR
  subst HR
  exact Hsp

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
