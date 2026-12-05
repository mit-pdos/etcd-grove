/-
**A compact JSON array of objects has no `null` element in `membersNullElem`'s lexical sense** (pure;
#85, the peer members handler): `membersBodyOk (encoding.json.arrBytes bss ++ [10])` when every element
of `bss` starts with `{` and the scanner takes it whole (`membersBodyOk_arrObjs`): what
`json.NewEncoder(w).Encode` writes for a slice of `*Member` (`[`, the members' objects separated by `,`,
`]`, a newline).

- `jsonLex_strL_depth`, `jsonLex_scalarL_depth`, `jsonLex_goL_depth`: the prefix versions of
  `MembersNull.lean`'s lexer lemmas: along a Done run of the scanner with a container open, the lexer's
  depth stays above the run's base until the run's end;
- `jsonLex_obj_inner`: so inside an object the lexer never sits at the object's own depth just after a
  `[` or `,`;
- the index chase over `[e1,…,en]\n` (`noBad_*`): a depth-1 `[` or `,` is the top `[` or a separator, and
  each is followed by `{` or `]`, not `null`.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.MembersNull
public import Proof.encoding.json.MarshalElemsDefs

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Perennial
namespace EtcdGrove

open JsonScan

section membersNullArr

/-! ## The lexer's depth along a run -/

/-- **Inside a string the lexer's depth does not change**, up to the string's end as `strL` finds it. -/
theorem jsonLex_strL_depth : ∀ (L : Nat) (cs : List w8), cs.length ≤ L → ∀ (j n d : Nat),
    strL cs j = (0, n) → ∀ k, k ≤ n - j →
    ((cs.take k).foldl jsonLexStep (d, true, false)).1 = d := by
  intro L
  induction L with
  | zero =>
    intro cs hL j n d h
    rw [List.eq_nil_of_length_eq_zero (by omega : cs.length = 0)] at h
    simp [strL] at h
  | succ L ih =>
    intro cs hL j n d h k hk
    rcases k with _ | k
    · simp
    rcases cs with _ | ⟨c, r⟩
    · simp [strL] at h
    simp only [List.length_cons] at hL
    rw [List.take_succ_cons, List.foldl_cons]
    unfold strL at h
    by_cases hq : c = 34#8
    · rw [if_pos hq] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      subst hq
      rw [jsonLexStep_endq, show k = 0 by omega, List.take_zero, List.foldl_nil]
    rw [if_neg hq] at h
    by_cases hlt : c < 32#8
    · rw [if_pos hlt] at h; simp at h
    rw [if_neg hlt] at h
    by_cases h92 : c = 92#8
    · rw [if_pos h92] at h
      subst h92
      rw [jsonLexStep_bs]
      rcases r with _ | ⟨e, cs'⟩
      · simp at h
      simp only at h
      rcases k with _ | k
      · simp
      rw [List.take_succ_cons, List.foldl_cons, jsonLexStep_esc]
      by_cases hu : e = 117#8
      · rw [if_pos hu] at h
        subst hu
        rcases cs' with _ | ⟨h1, r1⟩
        · simp at h
        simp only at h
        by_cases x1 : isHexB h1 = true
        case neg => simp [x1] at h
        simp only [x1, Bool.not_true, Bool.false_eq_true, if_false, ite_false] at h
        rcases r1 with _ | ⟨h2, r2⟩
        · simp at h
        simp only at h
        by_cases x2 : isHexB h2 = true
        case neg => simp [x2] at h
        simp only [x2, Bool.not_true, Bool.false_eq_true, if_false, ite_false] at h
        rcases r2 with _ | ⟨h3, r3⟩
        · simp at h
        simp only at h
        by_cases x3 : isHexB h3 = true
        case neg => simp [x3] at h
        simp only [x3, Bool.not_true, Bool.false_eq_true, if_false, ite_false] at h
        rcases r3 with _ | ⟨h4, r4⟩
        · simp at h
        simp only at h
        by_cases x4 : isHexB h4 = true
        case neg => simp [x4] at h
        simp only [x4, Bool.not_true, Bool.false_eq_true, if_false, ite_false] at h
        have hb' := (strL_bd r4 (j + 6)).2.2
        rw [h] at hb'
        have hn' := hb' rfl
        simp only at hn'
        have s1 := jsonLexStep_str d h1 (isHexB_ne x1).1 (isHexB_ne x1).2
        have s2 := jsonLexStep_str d h2 (isHexB_ne x2).1 (isHexB_ne x2).2
        have s3 := jsonLexStep_str d h3 (isHexB_ne x3).1 (isHexB_ne x3).2
        have s4 := jsonLexStep_str d h4 (isHexB_ne x4).1 (isHexB_ne x4).2
        rcases k with _ | _ | _ | _ | k
        · simp
        · simp [s1]
        · simp [s1, s2]
        · simp [s1, s2, s3]
        · simp only [List.take_succ_cons, List.foldl_cons, s1, s2, s3, s4]
          exact ih r4 (by simp at hL; omega) (j + 6) n d h k (by omega)
      · rw [if_neg hu] at h
        by_cases hesc : escB e = true
        · rw [if_pos hesc] at h
          exact ih cs' (by simp at hL; omega) (j + 2) n d h k (by omega)
        · rw [if_neg hesc] at h; simp at h
    · rw [if_neg h92] at h
      rw [jsonLexStep_str _ _ h92 hq]
      exact ih r (by omega) (j + 1) n d h k (by omega)

/-- **A scalar's bytes leave the lexer's depth as it was**, at every prefix up to the scalar's end. -/
theorem jsonLex_scalarL_depth (cs : List w8) (i : Nat) (eof : Bool) (n d : Nat)
    (h : scalarL cs i eof = (0, n)) : ∀ k, k ≤ n - i →
    ((cs.take k).foldl jsonLexStep (d, false, false)).1 = d := by
  intro k hk
  rcases cs with _ | ⟨c, r⟩
  · simp
  unfold scalarL at h
  simp only at h
  have plain : ∀ m, k ≤ m → (∀ x ∈ (c :: r).take m, jsonLexPlain x = true) →
      ((c :: r).take k).foldl jsonLexStep (d, false, false) = (d, false, false) := by
    intro m hm hpl
    apply jsonLex_plain_fold
    intro x hx
    apply hpl
    have : (c :: r).take k = ((c :: r).take m).take k := by rw [List.take_take, Nat.min_eq_left hm]
    rw [this] at hx
    exact List.mem_of_mem_take hx
  by_cases hq : c = 34#8
  · rw [if_pos hq] at h
    subst hq
    rcases k with _ | k
    · simp
    rw [List.take_succ_cons, List.foldl_cons, jsonLexStep_q]
    exact jsonLex_strL_depth r.length r (Nat.le_refl _) (i + 1) n d h k (by omega)
  rw [if_neg hq] at h
  by_cases hnum : c = 45#8 ∨ isDig c = true
  · rw [if_pos hnum] at h
    have hb := numL_numLen (c :: r) i eof
    rw [h] at hb
    simp only at hb
    rw [plain (n - i) hk (fun x hx => jsonLexPlain_of_numB (jsonNum_take (c :: r) (n - i) (by omega) x hx))]
  rw [if_neg hnum] at h
  have lit : ∀ lit : List w8, (∀ x ∈ lit, jsonLexPlain x = true) → litL (c :: r) i lit = (0, n) →
      ((c :: r).take k).foldl jsonLexStep (d, false, false) = (d, false, false) := by
    intro lit hl hlit
    obtain ⟨h1, h2⟩ := litL_prefix lit (c :: r) i n hlit
    refine plain lit.length (by omega) ?_
    rw [h2]; exact hl
  by_cases h116 : c = 116#8
  · rw [if_pos h116] at h
    rw [lit _ (by decide) h]
  rw [if_neg h116] at h
  by_cases h102 : c = 102#8
  · rw [if_pos h102] at h
    rw [lit _ (by decide) h]
  rw [if_neg h102] at h
  by_cases h110 : c = 110#8
  · rw [if_pos h110] at h
    rw [lit _ (by decide) h]
  rw [if_neg h110] at h
  simp at h

/-- **Along a Done run with a container open, the lexer stays above the run's base depth `D`** until
the run's last byte (the close of its outermost container). -/
theorem jsonLex_goL_depth (eof : Bool) : ∀ (L : Nat) (cs : List w8), cs.length ≤ L →
    ∀ (i : Nat) (stk : List w8) (st : Nat) (eOK : Bool) (n D : Nat), stk ≠ [] →
    goL cs i stk st eOK eof = (0, n) → ∀ k, k < n - i →
    D + 1 ≤ ((cs.take k).foldl jsonLexStep (D + stk.length, false, false)).1 := by
  intro L
  induction L with
  | zero =>
    intro cs hL i stk st eOK n D _ h
    rw [List.eq_nil_of_length_eq_zero (by omega : cs.length = 0), goL_nil] at h
    simp at h
  | succ L ih =>
    intro cs hL i stk st eOK n D hne h k hk
    have hlen : 1 ≤ stk.length := by
      rcases stk with _ | ⟨_, _⟩
      · exact absurd rfl hne
      · simp
    by_cases hk0 : k = 0
    · subst hk0; simp; omega
    rcases cs with _ | ⟨c, r⟩
    · rw [goL_nil] at h; simp at h
    simp only [List.length_cons] at hL
    have step : ∀ (stk' : List w8) (st' : Nat) (eOK' : Bool), stk' ≠ [] →
        goL (c :: r) i stk st eOK eof = goL r (i + 1) stk' st' eOK' eof →
        jsonLexStep (D + stk.length, false, false) c = (D + stk'.length, false, false) →
        D + 1 ≤ (((c :: r).take k).foldl jsonLexStep (D + stk.length, false, false)).1 := by
      intro stk' st' eOK' hne' e hs
      rw [e] at h
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [List.take_succ_cons, List.foldl_cons, hs]
      exact ih r (by omega) (i + 1) stk' st' eOK' n D hne' h k' (by omega)
    have fin : goL (c :: r) i stk st eOK eof = (0, i + 1) →
        D + 1 ≤ (((c :: r).take k).foldl jsonLexStep (D + stk.length, false, false)).1 := by
      intro e
      rw [e] at h
      simp only [Prod.mk.injEq] at h
      omega
    have bad : ∀ k : Nat, goL (c :: r) i stk st eOK eof = (2, k) → False := by
      intro k e; rw [e] at h; simp at h
    by_cases hsp : spB c = true
    · exact step stk st eOK hne (goL_space i stk st eOK eof c r hsp)
        (jsonLexStep_plain _ c (jsonLexPlain_of_spB hsp))
    simp only [Bool.not_eq_true] at hsp
    by_cases hst0 : st = 0
    · subst hst0
      by_cases ho : c = 91#8 ∨ c = 123#8
      · by_cases hd : maxDepth ≤ stk.length
        · exact (bad i (by rw [goL.eq_def]; simp [hsp, ho, hd])).elim
        · exact step _ _ true (List.cons_ne_nil _ _)
            (goL_open i stk eOK eof c r ho (by omega)) (jsonLexStep_push D stk c ho)
      have hc1 : c ≠ 91#8 := fun h' => ho (Or.inl h')
      have hc2 : c ≠ 123#8 := fun h' => ho (Or.inr h')
      by_cases hc3 : c = 93#8
      · subst hc3
        by_cases h93 : eOK = true ∧ stk.head? = some 91#8
        · obtain ⟨rfl, htop⟩ := h93
          rcases stk with _ | ⟨top, s⟩
          · simp at htop
          simp only [List.head?_cons, Option.some.injEq] at htop
          subst htop
          have hl := jsonLexStep_pop (x := 91#8) D s 93#8 (Or.inl rfl)
          by_cases hs : s = []
          · subst hs
            exact fin (by rw [goL_close0]; simp)
          · exact step s 1 false hs (by rw [goL_close0, if_neg hs]) hl
        · exact (bad i (goL_close_bad r stk i eOK eof h93)).elim
      -- a scalar
      rw [goL_scalar i stk eOK eof c r hsp hc1 hc2 hc3] at h
      simp only at h
      have hbd := scalarL_bd (c :: r) i (eof && stk.isEmpty)
      generalize hP : scalarL (c :: r) i (eof && stk.isEmpty) = P at h hbd
      by_cases hP1 : P.1 = 0
      · rw [if_neg (fun h' => h' hP1)] at h
        have hp2 := hbd.2.2 hP1
        have hsc : scalarL (c :: r) i (eof && stk.isEmpty) = (0, P.2) := by
          rw [hP]; exact Prod.ext hP1 rfl
        rw [if_neg hne, Nat.sub_sub] at h
        have hlo := goL_lo eof _ _ rfl _ stk 1 false (by rw [h])
        rw [h] at hlo
        simp only at hlo
        by_cases hk2 : k ≤ P.2 - i
        · rw [jsonLex_scalarL_depth (c :: r) i _ P.2 (D + stk.length) hsc k hk2]; omega
        · have h1 := jsonLex_scalarL (c :: r) i _ P.2 (D + stk.length) hsc
          rw [show k = (P.2 - i) + (k - (P.2 - i)) by omega, List.take_add, List.foldl_append, h1,
            show P.2 - i = (P.2 - (i + 1)) + 1 by omega, List.drop_succ_cons]
          exact ih (r.drop (P.2 - (i + 1))) (by simp; omega) P.2 stk 1 false n D hne h _
            (by omega)
      · rw [if_pos hP1] at h
        exact absurd (congrArg Prod.fst h) hP1
    by_cases hst1 : st = 1
    · subst hst1
      rcases stk with _ | ⟨top, s⟩
      · exact absurd rfl hne
      by_cases h44 : c = 44#8
      · subst h44
        exact step (top :: s) _ eOK (List.cons_ne_nil _ _)
          (goL_comma i eOK eof r top s) (jsonLexStep_plain _ _ (by decide))
      by_cases hcl : (c = 93#8 ∧ top = 91#8) ∨ (c = 125#8 ∧ top = 123#8)
      · have hc : c = 93#8 ∨ c = 125#8 := hcl.imp (·.1) (·.1)
        have hl := jsonLexStep_pop (x := top) D s c hc
        by_cases hs : s = []
        · subst hs
          exact fin (by rw [goL_close1 i eOK eof c r top [] hcl]; simp)
        · exact step s 1 eOK hs
            (by rw [goL_close1 i eOK eof c r top s hcl, if_neg hs]) hl
      · exact (bad i (goL_bad1 c top r s i eOK eof hsp h44 hcl)).elim
    by_cases hst2 : st = 2
    · subst hst2
      by_cases hcl : c = 125#8 ∧ eOK = true
      · obtain ⟨rfl, rfl⟩ := hcl
        rcases stk with _ | ⟨top, s⟩
        · exact absurd rfl hne
        have hl := jsonLexStep_pop (x := top) D s 125#8 (Or.inr rfl)
        by_cases hs : s = []
        · subst hs
          exact fin (by rw [goL_close2]; simp)
        · exact step s 1 false hs (by rw [goL_close2, if_neg hs]) hl
      by_cases h34 : c = 34#8
      · subst h34
        rw [goL_key] at h
        simp only at h
        have hbd := strL_bd r (i + 1)
        generalize hQ : strL r (i + 1) = Q at h hbd
        by_cases hQ1 : Q.1 = 0
        · rw [if_neg (fun h' => h' hQ1), Nat.sub_sub] at h
          have hq3 := hbd.2.2 hQ1
          have hlo := goL_lo eof _ _ rfl _ stk 3 false (by rw [h])
          rw [h] at hlo
          simp only at hlo
          have hstr : strL r (i + 1) = (0, Q.2) := by rw [hQ]; exact Prod.ext hQ1 rfl
          by_cases hk2 : k ≤ Q.2 - i
          · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            rw [List.take_succ_cons, List.foldl_cons, jsonLexStep_q,
              jsonLex_strL_depth r.length r (Nat.le_refl _) (i + 1) Q.2 (D + stk.length) hstr k'
                (by omega)]
            omega
          · have h1 := jsonLex_strL r.length r (Nat.le_refl _) (i + 1) Q.2 (D + stk.length) hstr
            rw [show k = (Q.2 - i) + (k - (Q.2 - i)) by omega, List.take_add, List.foldl_append,
              show Q.2 - i = (Q.2 - (i + 1)) + 1 by omega, List.take_succ_cons, List.foldl_cons,
              jsonLexStep_q, h1, List.drop_succ_cons]
            exact ih (r.drop (Q.2 - (i + 1))) (by simp; omega) Q.2 stk 3 false n D hne h _
              (by omega)
        · rw [if_pos hQ1] at h
          exact absurd (congrArg Prod.fst h) hQ1
      · exact (bad i (goL_bad2 c r stk i eOK eof hsp hcl h34)).elim
    have e3 : goL (c :: r) i stk st eOK eof =
        if c ≠ 58#8 then (2, i) else goL r (i + 1) stk 0 eOK eof := by
      rw [goL.eq_def]; simp [hsp, hst0, hst1, hst2]
    by_cases h58 : c = 58#8
    · subst h58
      exact step stk 0 eOK hne (by rw [e3]; simp) (jsonLexStep_plain _ _ (by decide))
    · exact (bad i (by rw [e3, if_pos h58])).elim

/-- A `[` or `,` read at depth at least 2 does not leave the lexer outside strings at depth 1. -/
theorem jsonLexStep_ne_one (s : Nat × Bool × Bool) (c : w8) (hs : 2 ≤ s.1)
    (hc : c = 91#8 ∨ c = 44#8) : jsonLexStep s c ≠ (1, false, false) := by
  obtain ⟨d, b1, b2⟩ := s
  simp only at hs
  rcases hc with rfl | rfl <;> cases b1 <;> cases b2 <;> simp [jsonLexStep] <;> omega

/-- **Inside an object, no `[` or `,` leaves the lexer at the object's own depth** (here 1). -/
theorem jsonLex_obj_inner (e : List w8) (hh : e.head? = some 123#8)
    (hs : scanL e true = (0, e.length)) (j : Nat) (hj : e[j]? = some 91#8 ∨ e[j]? = some 44#8) :
    (e.take (j + 1)).foldl jsonLexStep (1, false, false) ≠ (1, false, false) := by
  rcases e with _ | ⟨c, r⟩
  · simp at hh
  simp only [List.head?_cons, Option.some.injEq] at hh
  subst hh
  unfold scanL at hs
  rw [goL_open 0 [] false true 123#8 r (Or.inr rfl) (by decide)] at hs
  simp only [ite_true, List.length_cons] at hs
  rcases j with _ | j
  · simp at hj
  simp only [List.getElem?_cons_succ] at hj
  have hjl : j < r.length := by
    rcases hj with hj | hj <;> exact (List.getElem?_eq_some_iff.mp hj).1
  have hd := jsonLex_goL_depth true r.length r (Nat.le_refl _) 1 [123#8] 2 true (r.length + 1) 1
    (List.cons_ne_nil _ _) hs j (by omega)
  rw [List.take_succ_cons, List.foldl_cons]
  have e2 : jsonLexStep (1, false, false) 123#8 = (1 + [123#8].length, false, false) := by
    simp [jsonLexStep]
  rw [e2, List.take_succ, List.foldl_append]
  obtain ⟨x, hx⟩ : ∃ x, r[j]? = some x := ⟨r[j], List.getElem?_eq_getElem hjl⟩
  rw [hx]
  simp only [Option.toList_some, List.foldl_cons, List.foldl_nil]
  rw [hx] at hj
  simp only [Option.some.injEq] at hj
  exact jsonLexStep_ne_one _ x (by simpa using hd) hj

/-! ## The index chase -/

/-- **A depth-1 `[` or `,` of `l` followed by `null`**, the lexer starting at `s`. -/
def jsonBadFrom (s : Nat × Bool × Bool) (l : List w8) : Prop :=
  ∃ i : Nat, (l[i]? = some 91#8 ∨ l[i]? = some 44#8) ∧
    (l.take (i + 1)).foldl jsonLexStep s = (1, false, false) ∧
    go!"null" <+: (l.drop (i + 1)).dropWhile JsonScan.spB

theorem jsonBadFrom_append (s : Nat × Bool × Bool) (a b : List w8) (h : jsonBadFrom s (a ++ b)) :
    (∃ i, i < a.length ∧ (a[i]? = some 91#8 ∨ a[i]? = some 44#8) ∧
      (a.take (i + 1)).foldl jsonLexStep s = (1, false, false)) ∨
    jsonBadFrom (a.foldl jsonLexStep s) b := by
  obtain ⟨i, hi, hl, hn⟩ := h
  by_cases hia : i < a.length
  · left
    refine ⟨i, hia, ?_, ?_⟩
    · rwa [List.getElem?_append_left hia] at hi
    · rwa [List.take_append_of_le_length (by omega)] at hl
  · right
    refine ⟨i - a.length, ?_, ?_, ?_⟩
    · rwa [List.getElem?_append_right (by omega)] at hi
    · rw [List.take_append, List.take_of_length_le (by omega), List.foldl_append,
        show i + 1 - a.length = i - a.length + 1 by omega] at hl
      exact hl
    · rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        show i + 1 - a.length = i - a.length + 1 by omega] at hn
      exact hn

theorem null_head (l : List w8) (h : go!"null" <+: l) : l.head? = some 110#8 := by
  obtain ⟨t, rfl⟩ := h
  rfl

/-- After whitespace, a list starting with a non-space `c ≠ n` is not `null`. -/
theorem not_null_of_head (c : w8) (t : List w8) (hs : JsonScan.spB c = false) (hc : c ≠ 110#8) :
    ¬ go!"null" <+: (c :: t).dropWhile JsonScan.spB := by
  intro h
  have := null_head _ h
  rw [List.dropWhile_cons_of_neg (by simp [hs])] at this
  simp only [List.head?_cons, Option.some.injEq] at this
  exact hc this

/-- The elements' property: they start with `{` and the scanner takes them whole. -/
def objElem (e : List w8) : Prop := e.head? = some 123#8 ∧ JsonScan.scanL e true = (0, e.length)

theorem objElem_cons {e : List w8} (h : objElem e) : ∃ t, e = 123#8 :: t := by
  rcases e with _ | ⟨c, t⟩
  · simp [objElem] at h
  · simp only [objElem, List.head?_cons, Option.some.injEq] at h
    exact ⟨t, by rw [h.1]⟩

/-- An element passes the lexer through, from depth 1, and holds no bad position. -/
theorem jsonBadFrom_elem (e b : List w8) (he : objElem e) (h : jsonBadFrom (1, false, false) (e ++ b)) :
    jsonBadFrom (1, false, false) b := by
  rcases jsonBadFrom_append _ e b h with ⟨i, -, hi, hl⟩ | h
  · exact (jsonLex_obj_inner e he.1 he.2 i hi hl).elim
  · have hn := jsonLex_scanL e e.length 1 he.2
    rw [List.take_length] at hn
    rwa [hn] at h

theorem jsonBadFrom_tail (rest : List (List w8)) (hr : ∀ e ∈ rest, objElem e) :
    ¬ jsonBadFrom (1, false, false) ((rest.map (44#8 :: ·)).flatten ++ [93#8, 10#8]) := by
  induction rest with
  | nil =>
    rintro ⟨i, hi, -, -⟩
    rcases i with _ | _ | i <;> simp at hi
  | cons x rest ih =>
    intro h
    obtain ⟨t, hx⟩ := objElem_cons (hr x (by simp))
    simp only [List.map_cons, List.flatten_cons, List.cons_append, List.append_assoc] at h
    obtain ⟨i, hi, hl, hn⟩ := h
    rcases i with _ | i
    · -- the separator, followed by the element's `{`
      simp only [List.drop_succ_cons, List.drop_zero] at hn
      rw [hx, List.cons_append] at hn
      exact not_null_of_head 123#8 _ (by decide) (by decide) hn
    · have h' : jsonBadFrom (1, false, false) (x ++ ((rest.map (44#8 :: ·)).flatten ++ [93#8, 10#8])) := by
        refine ⟨i, ?_, ?_, ?_⟩
        · simpa using hi
        · rw [List.take_succ_cons, List.foldl_cons] at hl
          have e1 : jsonLexStep (1, false, false) 44#8 = (1, false, false) := by simp [jsonLexStep]
          rwa [e1] at hl
        · simpa using hn
      exact ih (fun e he => hr e (by simp [he])) (jsonBadFrom_elem x _ (hr x (by simp)) h')

theorem intersperse_flatten_cons (e : List w8) (rest : List (List w8)) :
    (List.intersperse [44#8] (e :: rest)).flatten = e ++ (rest.map (44#8 :: ·)).flatten := by
  induction rest generalizing e with
  | nil => simp
  | cons y rest ih =>
    rw [List.intersperse_cons_cons, List.flatten_cons, List.flatten_cons, ih y]
    simp

/-- **`json.NewEncoder(w).Encode` of a slice of objects meets `membersBodyOk`**: in `[e1,…,en]\n`, with
every element an object the scanner takes whole, no depth-1 `[` or `,` is followed by `null`. -/
theorem membersBodyOk_arrObjs (bss : List (List w8))
    (h : ∀ e ∈ bss, e.head? = some 123#8 ∧ JsonScan.scanL e true = (0, e.length)) :
    membersBodyOk (encoding.json.arrBytes bss ++ [10#8]) := by
  rintro ⟨-, i, hi, hl, hn⟩
  have hw : encoding.json.arrBytes bss ++ [10#8] =
      91#8 :: ((List.intersperse [44#8] bss).flatten ++ [93#8, 10#8]) := by
    simp [encoding.json.arrBytes]
  rw [hw] at hi hl hn
  rcases i with _ | i
  · -- the top `[`, followed by the first element's `{` or by `]`
    simp only [List.drop_succ_cons, List.drop_zero] at hn
    rcases bss with _ | ⟨e, rest⟩
    · exact not_null_of_head 93#8 _ (by decide) (by decide) (by simpa using hn)
    · obtain ⟨t, he⟩ := objElem_cons (h e (by simp))
      rw [intersperse_flatten_cons, he] at hn
      exact not_null_of_head 123#8 _ (by decide) (by decide) (by simpa using hn)
  · have hb : jsonBadFrom (1, false, false) ((List.intersperse [44#8] bss).flatten ++ [93#8, 10#8]) := by
      refine ⟨i, by simpa using hi, ?_, by simpa using hn⟩
      unfold jsonLex at hl
      rw [List.take_succ_cons, List.foldl_cons] at hl
      have e1 : jsonLexStep (0, false, false) 91#8 = (1, false, false) := by simp [jsonLexStep]
      rwa [e1] at hl
    rcases bss with _ | ⟨e, rest⟩
    · obtain ⟨i, hi, -, -⟩ := hb
      rcases i with _ | _ | i <;> simp at hi
    · rw [intersperse_flatten_cons, List.append_assoc] at hb
      exact jsonBadFrom_tail rest (fun x hx => h x (by simp [hx]))
        (jsonBadFrom_elem e _ (h e (by simp)) hb)

end membersNullArr

end EtcdGrove
end Perennial
