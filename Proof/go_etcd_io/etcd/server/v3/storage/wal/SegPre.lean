/- Lean-first (no Rocq counterpart).

# The segments of a prefix of a history (pure; `walCrash_pure`'s encoding facts)

A history `P` that agrees with `Q` up to the last cut `c` and whose operations from `c` on have
records that are a prefix of `Q`'s (a prefix `Q.take m`, `c ≤ m`; a crash image of `Q` at or past
`c`: `walImg_segPre`): the segments' records agree but for the last, whose records are a prefix of
`Q`'s (`segs_pre`); a cut position of `Q` below `c` is one of `P`'s, and the entry index before it
the same.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Abs
public import Proof.go_etcd_io.etcd.server.v3.storage.WalHistLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Fs WalEnc go_etcd_io.raft.v3

section segpre
variable [GooseExts]

/-! ## Cut positions -/

theorem segStart_length (cuts : List Nat) :
    segStart cuts cuts.length = (cuts.getLast?).getD 0 := by
  unfold segStart
  cases cuts with
  | nil => rfl
  | cons a t => simp [List.getLast?_eq_getElem?]

theorem le_getLast?_getD {cuts : List Nat} (h : cuts.Pairwise (· < ·)) :
    ∀ b ∈ cuts, b ≤ (cuts.getLast?).getD 0 := by
  induction cuts with
  | nil => intro b hb; cases hb
  | cons a t ih =>
    intro b hb
    rw [List.pairwise_cons] at h
    cases t with
    | nil =>
      simp only [List.mem_singleton] at hb; subst hb; simp
    | cons x t' =>
      have hl : (a :: x :: t').getLast? = (x :: t').getLast? := by simp [List.getLast?_cons_cons]
      rw [hl]
      rcases List.mem_cons.1 hb with rfl | hb
      · have hx := ih h.2 _ (List.mem_cons_self ..)
        have := h.1 x (List.mem_cons_self ..)
        omega
      · exact ih h.2 b hb

/-- Every cut is at most the last segment's start. -/
theorem le_segStart_length {cuts : List Nat} (h : cuts.Pairwise (· < ·)) :
    ∀ b ∈ cuts, b ≤ segStart cuts cuts.length := by
  rw [segStart_length]; exact le_getLast?_getD h

/-- Every segment starts at most where the last does. -/
theorem segStart_le_length {cuts : List Nat} (h : cuts.Pairwise (· < ·)) (i : Nat) :
    segStart cuts i ≤ segStart cuts cuts.length := by
  have e : segStart cuts i = ((0 :: cuts)[i]?).getD 0 := by
    unfold segStart; rw [List.getD_eq_getElem?_getD]
  rw [e]
  cases hi : (0 :: cuts)[i]? with
  | none => simp
  | some x =>
    simp only [Option.getD_some]
    rcases List.mem_cons.1 (List.mem_of_getElem? hi) with rfl | hx
    · exact Nat.zero_le _
    · exact le_segStart_length h x hx

/-! ## The segments, split at the last cut -/

/-- The segments before the last. -/
def segsInit (H : WalHist) (cuts : List Nat) : List WalHist :=
  (List.zip (0 :: cuts).dropLast cuts).map (fun be => (H.drop be.1).take (be.2 - be.1))

theorem zip_snoc_shift (L : Nat) : ∀ (a : Nat) (cuts : List Nat),
    List.zip (a :: cuts) (cuts ++ [L]) =
      List.zip (a :: cuts).dropLast cuts ++ [((a :: cuts).getLast (by simp), L)]
  | a, [] => rfl
  | a, b :: t => by
    have ih := zip_snoc_shift L b t
    simp only [List.cons_append, List.zip_cons_cons, List.dropLast_cons_cons, List.getLast_cons_cons]
    rw [ih]

theorem getLast_zero_cons (cuts : List Nat) :
    (0 :: cuts).getLast (by simp) = segStart cuts cuts.length := by
  rw [segStart_length, List.getLast_eq_getElem]
  cases cuts with
  | nil => rfl
  | cons a t => simp [List.getLast?_eq_getElem?]

theorem segsOf_split (H : WalHist) (cuts : List Nat) :
    segsOf H cuts = segsInit H cuts ++ [H.drop (segStart cuts cuts.length)] := by
  unfold segsOf segsInit
  rw [zip_snoc_shift, List.map_append, getLast_zero_cons]
  simp only [List.map_cons, List.map_nil]
  rw [List.take_of_length_le (by simp)]

theorem length_segsInit (H : WalHist) (cuts : List Nat) : (segsInit H cuts).length = cuts.length := by
  unfold segsInit; simp

theorem segsInit_congr {P Q : WalHist} {cuts : List Nat} {c : Nat} (hc : ∀ b ∈ cuts, b ≤ c)
    (h : P.take c = Q.take c) : segsInit P cuts = segsInit Q cuts := by
  unfold segsInit
  apply List.map_congr_left
  intro be hbe
  have hb : be.2 ∈ cuts := (List.of_mem_zip hbe).2
  have e : ∀ L : WalHist, (L.drop be.1).take (be.2 - be.1) = ((L.take c).take be.2).drop be.1 := by
    intro L
    rw [List.take_take, Nat.min_eq_left (hc _ hb), List.drop_take]
  rw [e P, e Q, h]

/-! ## The records of the segments -/

theorem length_segsDs (M : WalMarshal) (md : List w8) :
    ∀ (first : Bool) (P : WalHist) (Ss : List WalHist), (segsDs M md first P Ss).length = Ss.length
  | _, _, [] => rfl
  | _, _, _ :: Ss => by simp [segsDs, length_segsDs M md false _ Ss]

theorem length_chainSegs (C : WalCodec) :
    ∀ (c : w32) (Ds : List (List (w64 × List w8))), (chainSegs C c Ds).length = Ds.length
  | _, [] => rfl
  | _, _ :: Ds => by simp [chainSegs, length_chainSegs C _ Ds]

theorem chainSegs_snoc (C : WalCodec) :
    ∀ (c : w32) (Ds : List (List (w64 × List w8))) (D : List (w64 × List w8)),
    chainSegs C c (Ds ++ [D]) = chainSegs C c Ds ++ [chainRecs C (crcAfter C c Ds.flatten) D]
  | c, [], D => by simp [chainSegs, crcAfter]
  | c, D' :: Ds, D => by
    simp only [List.cons_append, chainSegs, List.flatten_cons, crcAfter_append]
    rw [chainSegs_snoc C _ Ds D]

theorem segsDs_snoc (M : WalMarshal) (md : List w8) (A : List WalHist) (S : WalHist) :
    segsDs M md true [] (A ++ [S]) = segsDs M md true [] A ++
      [segHdrDs M md (if A = [] then true else false) A.flatten ++ S.flatMap (opDs M)] := by
  rw [segsDs_append]
  simp [segsDs]

/-- **The segments' records of a history agreeing with `Q` up to the last cut, its records after
it a prefix of `Q`'s**: all of them a prefix of `Q`'s; each segment's but the last the same; the
last's a prefix. -/
theorem segs_pre (C : WalCodec) (M : WalMarshal) (md : List w8) {P Q : WalHist}
    {cuts : List Nat} (hc : ∀ b ∈ cuts, b ≤ segStart cuts cuts.length)
    (ht : P.take (segStart cuts cuts.length) = Q.take (segStart cuts cuts.length))
    (hp : (P.drop (segStart cuts cuts.length)).flatMap (opDs M) <+:
      (Q.drop (segStart cuts cuts.length)).flatMap (opDs M)) :
    recsOfSegs C M md (segsOf P cuts) <+: recsOfSegs C M md (segsOf Q cuts) ∧
    (∀ k, k < cuts.length →
      (chainSegs C 0#32 (segsDs M md true [] (segsOf P cuts))).getD k [] =
        (chainSegs C 0#32 (segsDs M md true [] (segsOf Q cuts))).getD k []) ∧
    (chainSegs C 0#32 (segsDs M md true [] (segsOf P cuts))).getD cuts.length [] <+:
      (chainSegs C 0#32 (segsDs M md true [] (segsOf Q cuts))).getD cuts.length [] := by
  rw [segsOf_split P, segsOf_split Q, segsInit_congr hc ht]
  have hA := length_segsInit Q cuts
  generalize segsInit Q cuts = A at hA ⊢
  rw [segsDs_snoc, segsDs_snoc]
  generalize hh : segHdrDs M md (if A = [] then true else false) A.flatten = hdr
  have hl : (chainSegs C 0#32 (segsDs M md true [] A)).length = cuts.length := by
    rw [length_chainSegs, length_segsDs, hA]
  refine ⟨?_, ?_, ?_⟩
  · unfold recsOfSegs
    rw [segsDs_snoc, segsDs_snoc, hh, List.flatten_append, List.flatten_append]
    apply chainRecs_prefix
    rw [List.prefix_append_right_inj]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [List.prefix_append_right_inj]
    exact hp
  · intro k hk
    rw [chainSegs_snoc, chainSegs_snoc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  · rw [chainSegs_snoc, chainSegs_snoc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hl, Nat.sub_self]
    simp only [List.getElem?_cons_zero, Option.getD_some]
    apply chainRecs_prefix
    rw [List.prefix_append_right_inj]
    exact hp

/-! ## Histories agreeing up to the last cut -/

theorem flatMap_take_prefix {α β : Type} (f : α → List β) (L : List α) (n : Nat) :
    (L.take n).flatMap f <+: L.flatMap f := by
  conv => rhs; rw [← List.take_append_drop n L]
  rw [List.flatMap_append]
  exact List.prefix_append _ _

/-- A prefix `Q.take m` of `Q`, the last cut at most `m`. -/
theorem take_segPre {Q : WalHist} {c m : Nat} (M : WalMarshal) (hcm : c ≤ m) :
    (Q.take m).take c = Q.take c ∧
      ((Q.take m).drop c).flatMap (opDs M) <+: (Q.drop c).flatMap (opDs M) := by
  refine ⟨by rw [List.take_take, Nat.min_eq_left hcm], ?_⟩
  rw [List.drop_take]
  exact flatMap_take_prefix _ _ _

/-- A crash image of `Q` at or past the last cut (`walImgS`: whole operations; P6). -/
theorem walImg_segPre {Q I : WalHist} {c m : Nat} (M : WalMarshal) (hI : walImgS Q m I)
    (hcm : c ≤ m) :
    I.take c = Q.take c ∧ (I.drop c).flatMap (opDs M) <+: (Q.drop c).flatMap (opDs M) := by
  obtain ⟨j, h1, -, rfl⟩ := hI
  exact take_segPre M (by omega)

/-- A cut position below where two histories agree is a cut position of both. -/
theorem walCutPos_of_take {P Q : WalHist} {b c : Nat} (hbc : b ≤ c) (ht : P.take c = Q.take c)
    (h : walCutPos Q b) : walCutPos P b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · exact Or.inl rfl
  have e : ∀ L : WalHist, L[b - 1]? = (L.take c)[b - 1]? := fun L => by
    rw [List.getElem?_take_of_lt (by omega)]
  rcases h with h | ⟨hs, es, hq, hne⟩ | ⟨m, al, hq⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨hs, es, by rw [e P, ht, ← e Q]; exact hq, hne⟩)
  · exact Or.inr (Or.inr ⟨m, al, by rw [e P, ht, ← e Q]; exact hq⟩)

theorem take_of_take {P Q : WalHist} {b c : Nat} (hbc : b ≤ c) (ht : P.take c = Q.take c) :
    P.take b = Q.take b := by
  have e : ∀ L : WalHist, L.take b = (L.take c).take b := fun L => by
    rw [List.take_take, Nat.min_eq_left hbc]
  rw [e P, ht, ← e Q]

/-- The frames of a prefix of records are a prefix of the frames. -/
theorem recFrames_prefix (C : WalCodec) {xs ys : List WalRec} (h : xs <+: ys) :
    recFrames C xs <+: recFrames C ys := by
  obtain ⟨zs, rfl⟩ := h
  rw [recFrames_append]; exact List.prefix_append _ _

/-! ## An appended operation's records (moved from `SaveRecs`/`SaveAbs` for `TgtPre`) -/

theorem segStart_le {cuts : List Nat} {N : Nat} (hc : ∀ b ∈ cuts, b ≤ N) (k : Nat) :
    segStart cuts k ≤ N := by
  unfold segStart
  rw [List.getD_eq_getElem?_getD]
  cases hk : (0 :: cuts)[k]? with
  | none => simp
  | some x =>
    simp only [Option.getD_some]
    rcases List.mem_cons.1 (List.mem_of_getElem? hk) with rfl | hx
    · exact Nat.zero_le _
    · exact hc x hx

/-- **The segments after an appended operation**: the last one gains it. -/
theorem segsOf_snoc_op (HM : WalHist) (x : WalOp) (cuts : List Nat)
    (hc : ∀ b ∈ cuts, b ≤ HM.length) :
    segsOf (HM ++ [x]) cuts = segsInit HM cuts ++ [HM.drop (segStart cuts cuts.length) ++ [x]] := by
  rw [segsOf_split, segsInit_congr (P := HM ++ [x]) (Q := HM) (c := HM.length) hc (by simp),
    List.drop_append_of_le_length (segStart_le hc _)]

theorem histM_snoc (d : WalDur) (o : WalOpG WalEnt) :
    histM { d with H := d.H ++ [o] } = histM d ++ [wop d.H o] := by simp [histM, histN_snoc']

/-- **The segments' records after an appended operation**: the same but the last, which gains the
operation's records `X` (as many as its (type, data) pairs), which the WAL's records gain too. -/
theorem segRecs_snoc_op (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (cuts : List Nat)
    (o : WalOpG WalEnt) (hc : ∀ b ∈ cuts, b ≤ d.H.length) :
    ∃ (A : List (List WalRec)) (L X : List WalRec), A.length = cuts.length ∧
      segRecs C Mr d cuts = A ++ [L] ∧ segRecs C Mr { d with H := d.H ++ [o] } cuts = A ++ [L ++ X] ∧
      recsOfSegs C Mr d.metadata (segsOf (histM { d with H := d.H ++ [o] }) cuts) =
        recsOfSegs C Mr d.metadata (segsOf (histM d) cuts) ++ X ∧
      X.length = (opDs Mr (wop d.H o)).length ∧ ∃ c, X = chainRecs C c (opDs Mr (wop d.H o)) := by
  have hc' : ∀ b ∈ cuts, b ≤ (histM d).length := by simpa [histM, histN_length] using hc
  let S0 := segsInit (histM d) cuts
  let Ds := segsDs Mr d.metadata true [] S0
  let hd := segHdrDs Mr d.metadata (if S0 = [] then true else false) S0.flatten
  let B := List.flatMap (opDs Mr) ((histM d).drop (segStart cuts cuts.length))
  let c0 := crcAfter C 0#32 Ds.flatten
  refine ⟨chainSegs C 0#32 Ds, chainRecs C c0 (hd ++ B),
    chainRecs C (crcAfter C c0 (hd ++ B)) (opDs Mr (wop d.H o)), ?_, ?_, ?_, ?_, ?_, _, rfl⟩
  · simp only [Ds, length_chainSegs, length_segsDs, S0, length_segsInit]
  · unfold segRecs
    rw [segsOf_split, segsDs_snoc, chainSegs_snoc]
  · unfold segRecs
    rw [histM_snoc, segsOf_snoc_op _ _ _ hc', segsDs_snoc, chainSegs_snoc]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ← List.append_assoc]
    rw [chainRecs_append]
  · unfold recsOfSegs
    rw [histM_snoc, segsOf_snoc_op _ _ _ hc', segsOf_split, segsDs_snoc, segsDs_snoc,
      List.flatten_append, List.flatten_append]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.flatten_cons, List.flatten_nil, ← List.append_assoc]
    rw [chainRecs_append]
    simp only [c0, hd, B, Ds, S0, crcAfter_append]
  · exact length_chainRecs _ _ _

/-! ## (TORN) The operations that write nothing -/

theorem walZeroB_of_opDs_nil (Mr : WalMarshal) (H : List (WalOpG WalEnt)) (o : WalOpG WalEnt)
    (h : opDs Mr (wop H o) = []) : walZeroB o = true := by
  cases o with
  | save hs es =>
    unfold wop at h
    simp only [WalOpG.toM, normOp] at h
    by_cases he : es = []
    · subst he
      simp only [List.map_nil, ne_eq, not_true_eq_false, false_and, ite_false, opDs, List.nil_append] at h
      by_cases hz : hsEmptyP hs
      · simp [walZeroB, hz]
      · simp [hz] at h
    · exfalso
      split at h <;> simp [opDs, he] at h
  | snap m al => simp [wop, WalOpG.toM, normOp, opDs] at h
  | drop hs => simp [wop, WalOpG.toM, normOp, opDs] at h

theorem chainRecs_mem_td {C : WalCodec} {r : WalRec} :
    ∀ {c : w32} {ds : List (w64 × List w8)}, r ∈ chainRecs C c ds → (r.typ, r.data) ∈ ds
  | _, [] => by simp [chainRecs]
  | c, (t, d) :: ds => by
    intro h
    simp only [chainRecs, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (chainRecs_mem_td h)

theorem walNzH_append (A B : List (WalOpG WalEnt)) : walNzH (A ++ B) = walNzH A ++ walNzH B := by
  simp [walNzH, List.filter_append]

theorem walNzH_prefix {A B : List (WalOpG WalEnt)} (h : A <+: B) : walNzH A <+: walNzH B :=
  h.filter _

theorem mem_drop_of_le {α : Type} {l : List α} {m n : Nat} (hmn : m ≤ n) {x : α} (h : x ∈ l.drop n) :
    x ∈ l.drop m := by
  have e : l.drop n = (l.drop m).drop (n - m) := by rw [List.drop_drop]; congr 1; omega
  rw [e] at h; exact List.mem_of_mem_drop h

/-- The last state of a history is not empty if its prefix's is not (`phsNext` keeps a state until a non-empty
one). -/
theorem walLastHS_ne_foldl : ∀ (B : WalHist) (q : HardStateM), ¬ hsEmptyP q →
    ¬ hsEmptyP (B.foldl (fun p o => match o with | .save h _ => phsNext p h | .snap _ _ => p | .drop _ => p) q)
  | [], _, h => h
  | o :: B, q, h => by
    rw [List.foldl_cons]
    apply walLastHS_ne_foldl B
    cases o with
    | save hs es =>
      show ¬ hsEmptyP (phsNext q hs)
      unfold phsNext
      split
      · exact h
      · rename_i hc; exact hc
    | snap m al => exact h
    | drop hs => exact h

theorem walLastHS_ne_append (A B : WalHist) (h : ¬ hsEmptyP (walLastHS A)) :
    ¬ hsEmptyP (walLastHS (A ++ B)) := by
  unfold walLastHS at h ⊢
  rw [List.foldl_append]
  exact walLastHS_ne_foldl B _ h

theorem walLastHS_ne_prefix {A B : List (WalOpG WalEnt)} (hp : A <+: B)
    (h : ¬ hsEmptyP (walLastHS (A.map WalOpG.toM))) : ¬ hsEmptyP (walLastHS (B.map WalOpG.toM)) := by
  obtain ⟨C, rfl⟩ := hp
  rw [List.map_append]
  exact walLastHS_ne_append _ _ h

/-- (TORN-6, I-W) `pinned` at a shorter covered prefix. -/
theorem pinned_prefix {Mr : WalMarshal} {I J H : List (WalOpG WalEnt)} (hp : I <+: J) {y : WalRec}
    (h : pinned Mr J H y) : pinned Mr I H y := by
  obtain ⟨A, B, o, e, hpA, hn, hm, hne⟩ := h
  exact ⟨A, B, o, e, (walNzH_prefix hp).trans hpA, hn, hm, fun hI => hne (walLastHS_ne_prefix hp hI)⟩

/-- **The last segment's records past a prefix's are pinned records of the operations past it** (TORN): with
the cuts in the prefix `I`, the last segment's records of `I` are a prefix of those of `I ++ Y`, and each
record past them is a record of one of `Y`'s operations that write something, written after its own prefix
of `I ++ Y` (`pinned`). -/
theorem lastSegRecs_pinned (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (cuts : List Nat)
    (I : List (WalOpG WalEnt)) (hc : ∀ b ∈ cuts, b ≤ I.length) :
    ∀ Y : List (WalOpG WalEnt),
      lastSegRecs C Mr { d with H := I } cuts <+: lastSegRecs C Mr { d with H := I ++ Y } cuts ∧
      ∀ z ∈ (lastSegRecs C Mr { d with H := I ++ Y } cuts).drop (lastSegRecs C Mr { d with H := I } cuts).length,
        pinned Mr I (I ++ Y) z := by
  intro Y
  obtain ⟨R, rfl⟩ : ∃ R, Y = R.reverse := ⟨Y.reverse, by simp⟩
  induction R with
  | nil =>
    simp only [List.reverse_nil, List.append_nil]
    exact ⟨List.prefix_refl _, fun z hz => by simp at hz⟩
  | cons o R ih =>
    rw [List.reverse_cons]
    generalize R.reverse = Y at ih ⊢
    obtain ⟨hp, hm⟩ := ih
    have hc' : ∀ b ∈ cuts, b ≤ ({ d with H := I ++ Y } : WalDur).H.length := fun b hb => by
      simp only [List.length_append]; have := hc b hb; omega
    obtain ⟨A, L, X, hA, hd, hd', -, -, c, hX⟩ := segRecs_snoc_op C Mr { d with H := I ++ Y } cuts o hc'
    have eL : lastSegRecs C Mr { d with H := I ++ Y } cuts = L := by
      unfold lastSegRecs; rw [hd, ← hA]; simp
    have e' : ({ d with H := I ++ (Y ++ [o]) } : WalDur) =
        { ({ d with H := I ++ Y } : WalDur) with H := ({ d with H := I ++ Y } : WalDur).H ++ [o] } := by
      simp
    have eL' : lastSegRecs C Mr { d with H := I ++ (Y ++ [o]) } cuts = L ++ X := by
      rw [e']; unfold lastSegRecs; rw [hd', ← hA]; simp
    rw [eL] at hp hm
    rw [eL']
    refine ⟨hp.trans (List.prefix_append _ _), fun z hz => ?_⟩
    rw [List.drop_append_of_le_length hp.length_le, List.mem_append] at hz
    rcases hz with hz | hz
    · obtain ⟨A, B, q, h, hpA, hn, hr, hne⟩ := hm z hz
      refine ⟨A, B ++ [o], q, ?_, hpA, hn, hr, hne⟩
      rw [← List.append_assoc, h, List.append_assoc, List.cons_append]
    · have hzX : z ∈ X := hz
      rw [hX] at hzX
      have hmem : (z.typ, z.data) ∈ opDs Mr (wop (I ++ Y) o) := by
        exact chainRecs_mem_td hzX
      have hnz : walZeroB o = false := by
        cases e : walZeroB o
        · rfl
        · exfalso
          have hnil : opDs Mr (wop (I ++ Y) o) = [] := by
            cases o with
            | save hs es =>
              simp only [walZeroB, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at e
              obtain ⟨rfl, hz⟩ := e
              simp [wop, WalOpG.toM, normOp, opDs, hz]
            | snap m al => simp [walZeroB] at e
            | drop hs => simp [walZeroB] at e
          rw [hnil] at hmem; cases hmem

      exact ⟨I ++ Y, [], o, by simp, walNzH_prefix (List.prefix_append I Y), hnz, hmem,
        fun hI => walLastHS_ne_prefix (List.prefix_append I Y) hI⟩


end segpre

end WalFs
end EtcdGrove
end Perennial

end
