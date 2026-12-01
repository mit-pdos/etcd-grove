/- Lean-first (no Rocq counterpart).

# go-vsr's `FromHostPort` on the net extension's valid addresses

On every address the net extension takes (`Net.addrOk`: `a.b.c.d:p`, each field a canonical decimal
numeral, the octets at most 255, the port at most 65535), go-vsr's `FromHostPort` succeeds and its
`String()` gives the address back (`parsesBack_of_addrOk`), so that the deployment's well-formedness
(`vsrnet.WellFormed`: every address `AddrOk`) is all go-vsr's parser needs of its addresses.

The parse (`fhp`) on `x1.x2.x3.x4:ps`: each octet's digit loop (`octInner`) runs over its numeral
(at most three digits: a canonical numeral of four is at least 1000) and stops at its separator, a
non-digit (`octInner_run`); the octet's step (`octStep_run`) then takes the separator; the port's
loop (`portLoop_run`) runs to the end (its bound, `214748364`, is above any value at most 65535).
`String()` (`render`) prints each field's value in decimal (`decStr`), which is its numeral again
(`decStr_of_decNat`: a canonical numeral is the decimal of its value).
-/
module

public import Vr.Proof.github_com.tangledbytes.go_vsr.Proof.ipv4port.Model
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Addrs

@[expose] public section

noncomputable section

namespace Perennial.github_com.tangledbytes.go_vsr.pkg

open Net EtcdGrove.etcd_dist

theorem ipv4port.isDig_eq (c : w8) : ipv4port.isDig c = isDigit c := by
  simp [ipv4port.isDig, isDigit]

theorem ipv4port.hget_mid (A B : List w8) (c : w8) : ipv4port.hget (A ++ c :: B) A.length = c := by
  simp [ipv4port.hget, List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem ipv4port.W8_toNat (n : Nat) (h : n < 256) : (W8 (n : Int)).toNat = n := by
  simp only [W8, BitVec.toNat_ofInt]
  omega

theorem ipv4port.W8_of_digit (c : w8) : W8 (48 + ((c.toNat - 48 : Nat) : Int)) = c ∨
    c.toNat < 48 := by
  by_cases h : 48 ≤ c.toNat
  · left
    apply BitVec.eq_of_toNat_eq
    rw [show (48 + ((c.toNat - 48 : Nat) : Int)) = ((48 + (c.toNat - 48) : Nat) : Int) by omega,
      ipv4port.W8_toNat _ (by have := c.isLt; omega)]
    omega
  · right; omega

/-- The digits of a numeral, its first not `0`, are the decimal digits of its value. -/
theorem ipv4port.digits_of_digitsVal_len : ∀ (k : Nat) (x : List w8) (n : Nat), x.length = k →
    digitsVal x 0 = some n → x ≠ [] →
    (∀ c, x.head? = some c → c.toNat ≠ 48) → ipv4port.digits n = x := by
  intro k
  induction k with
  | zero => intro x n hl _ h; exact absurd (List.length_eq_zero_iff.mp hl) h
  | succ k ih =>
    intro x n hl hv _ hhead
    obtain ⟨y, c, rfl⟩ : ∃ y c, x = y ++ [c] := by
      rcases List.eq_nil_or_concat x with h | ⟨y, c, h⟩
      · subst h; simp at hl
      · exact ⟨y, c, by rw [h, List.concat_eq_append]⟩
    have hyl : y.length = k := by simp at hl; omega
    rw [digitsVal_append] at hv
    cases hy : digitsVal y 0 with
    | none => rw [hy] at hv; cases hv
    | some m =>
      rw [hy] at hv
      simp only [Option.bind_some, digitsVal] at hv
      split at hv
      · rename_i hc
        simp only [Option.some.injEq] at hv
        subst hv
        simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hc
        have hcw : W8 (48 + ((c.toNat - 48 : Nat) : Int)) = c := by
          rcases ipv4port.W8_of_digit c with e | e
          · exact e
          · omega
        rcases List.eq_nil_or_concat y with rfl | ⟨y', c', hyc⟩
        · -- one digit, not `0`
          simp only [digitsVal, Option.some.injEq] at hy
          subst hy
          have hc0 : c.toNat ≠ 48 := hhead c (by simp)
          have hn : 0 * 10 + (c.toNat - 48) ≠ 0 := by omega
          rw [ipv4port.digits_step _ hn, show (0 * 10 + (c.toNat - 48)) / 10 = 0 by omega,
            ipv4port.digits_zero, show (0 * 10 + (c.toNat - 48)) % 10 = c.toNat - 48 by omega, hcw]
        · rw [List.concat_eq_append] at hyc
          subst hyc
          have hne : y' ++ [c'] ≠ [] := by simp
          have hhead' : ∀ d, (y' ++ [c']).head? = some d → d.toNat ≠ 48 := by
            intro d hd
            apply hhead d
            rw [List.head?_append]
            simp [hd]
          have hm := ih _ m hyl hy hne hhead'
          have hm0 : m ≠ 0 := by
            intro hm0
            subst hm0
            rw [ipv4port.digits_zero] at hm
            exact hne hm.symm
          have hn : m * 10 + (c.toNat - 48) ≠ 0 := by omega
          rw [ipv4port.digits_step _ hn, show (m * 10 + (c.toNat - 48)) / 10 = m by omega, hm,
            show (m * 10 + (c.toNat - 48)) % 10 = c.toNat - 48 by omega, hcw]
      · cases hv

theorem ipv4port.digits_of_digitsVal (x : List w8) (n : Nat) (hv : digitsVal x 0 = some n)
    (hne : x ≠ []) (hhead : ∀ c, x.head? = some c → c.toNat ≠ 48) : ipv4port.digits n = x :=
  ipv4port.digits_of_digitsVal_len _ x n rfl hv hne hhead

/-- **A canonical numeral is the decimal of its value.** -/
theorem ipv4port.decStr_of_decNat {x : List w8} {n : Nat} (h : decNat x = some n) :
    ipv4port.decStr n = x := by
  match x, h with
  | [], h => simp [decNat] at h
  | [c], h =>
    simp only [decNat, digitsVal] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hc
      unfold ipv4port.decStr
      split
      · rename_i h0
        have : c = W8 48 := by
          apply BitVec.eq_of_toNat_eq
          rw [show ((48 : Int)) = ((48 : Nat) : Int) from rfl, ipv4port.W8_toNat _ (by decide)]
          omega
        rw [this]
      · rename_i h0
        exact ipv4port.digits_of_digitsVal [c] _ (by simp [digitsVal, isDigit]; omega) (by simp)
          (by intro d hd; simp at hd; subst hd; omega)
    · cases h
  | c :: d :: s, h =>
    simp only [decNat] at h
    split at h
    · cases h
    · rename_i hc
      have hn : n ≠ 0 := by
        intro hn0
        subst hn0
        unfold digitsVal at h
        split at h
        · rename_i hd
          have := Net.digitsVal_ge (d :: s) _ 0 h
          simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
          have hp : 1 ≤ 10 ^ (d :: s).length := Nat.one_le_pow _ _ (by decide)
          have : 1 * 10 ^ (d :: s).length ≤ (0 * 10 + (c.toNat - 48)) * 10 ^ (d :: s).length :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        · cases h
      unfold ipv4port.decStr
      rw [if_neg hn]
      exact ipv4port.digits_of_digitsVal _ _ h (by simp) (by intro e he; simp at he; subst he; exact hc)

theorem ipv4port.digitsVal_of_decNat {x : List w8} {n : Nat} (h : decNat x = some n) :
    digitsVal x 0 = some n ∧ x ≠ [] := by
  match x, h with
  | [], h => simp [decNat] at h
  | [c], h => exact ⟨h, by simp⟩
  | c :: d :: s, h =>
    simp only [decNat] at h
    split at h
    · cases h
    · exact ⟨h, by simp⟩

section run
variable (h : List w8) (start : Nat) (post : List w8)

/-- An octet's digit loop over its numeral `x`, from `pre`'s end with value `v`, stops past it with
its value (at most three digits from `start`; what follows is not a digit). -/
theorem ipv4port.octInner_run (hpost : ∀ c, post.head? = some c → isDigit c = false) :
    ∀ (x pre : List w8) (v n f : Nat), h = pre ++ x ++ post → digitsVal x v = some n →
      start ≤ pre.length → pre.length - start + x.length ≤ 3 → x.length ≤ f →
      ipv4port.octInner h start f pre.length v = (pre.length + x.length, n) := by
  intro x
  induction x with
  | nil =>
    intro pre v n f hh hv _ _ _
    simp only [digitsVal, Option.some.injEq] at hv
    subst hv
    rw [ipv4port.octInner_stop]
    · simp
    · rintro ⟨hl, hd, -⟩
      rw [hh] at hl hd
      cases post with
      | nil => simp at hl
      | cons c post' =>
        simp only [List.append_nil] at hd
        rw [ipv4port.hget_mid, ipv4port.isDig_eq, hpost c rfl] at hd
        cases hd
  | cons c x ih =>
    intro pre v n f hh hv hs hlen hf
    simp only [digitsVal] at hv
    split at hv
    · rename_i hc
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
      have hhc : ipv4port.hget h pre.length = c := by
        rw [hh, List.append_assoc, List.cons_append, ipv4port.hget_mid]
      rw [ipv4port.octInner_step]
      · have := ih (pre ++ [c]) _ n f' (by rw [hh]; simp) hv (by simp; omega)
          (by simp at hlen ⊢; omega) (by simp at hf; omega)
        simp only [List.length_append, List.length_singleton] at this
        rw [hhc]
        simp only [ipv4port.dval]
        rw [this]
        simp; omega
      · refine ⟨?_, ?_, ?_⟩
        · rw [hh]; simp
        · rw [hhc, ipv4port.isDig_eq]; exact hc
        · simp at hlen; omega
    · cases hv

/-- The port's digit loop over its numeral `x`, the end of `h`, from `pre`'s end with value `p`,
under its bound. -/
theorem ipv4port.portLoop_run :
    ∀ (x pre : List w8) (p n f : Nat), h = pre ++ x → digitsVal x p = some n → n ≤ 214748364 →
      x.length ≤ f → ipv4port.portLoop h f pre.length p = some (pre.length + x.length, n) := by
  intro x
  induction x with
  | nil =>
    intro pre p n f hh hv _ _
    simp only [digitsVal, Option.some.injEq] at hv
    subst hv
    rw [ipv4port.portLoop_stop]
    · simp
    · rintro ⟨hl, -⟩
      rw [hh] at hl
      simp at hl
  | cons c x ih =>
    intro pre p n f hh hv hn hf
    have hpn := Net.digitsVal_ge (c :: x) p n hv
    have hp : p ≤ n := by
      have : 1 ≤ 10 ^ (c :: x).length := Nat.one_le_pow _ _ (by decide)
      calc p = p * 1 := (Nat.mul_one p).symm
        _ ≤ p * 10 ^ (c :: x).length := Nat.mul_le_mul_left _ this
        _ ≤ n := hpn
    simp only [digitsVal] at hv
    split at hv
    · rename_i hc
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
      have hhc : ipv4port.hget h pre.length = c := by
        rw [hh, ipv4port.hget_mid]
      rw [ipv4port.portLoop_step, if_neg (by omega)]
      · have := ih (pre ++ [c]) _ n f' (by rw [hh]; simp) hv hn (by simp at hf; omega)
        simp only [List.length_append, List.length_singleton] at this
        rw [hhc]
        simp only [ipv4port.dval]
        rw [this]
        simp; omega
      · refine ⟨?_, ?_⟩
        · rw [hh]; simp
        · rw [hhc, ipv4port.isDig_eq]; exact hc
    · cases hv

end run

/-- An octet's step over its numeral `x` (value at most 255) and its separator. -/
theorem ipv4port.octStep_run (h : List w8) (k i : Nat) (pre x rest : List w8) (sep : w8) (n : Nat)
    (hh : h = pre ++ x ++ sep :: rest) (hi : pre.length = i) (hx : decNat x = some n)
    (hn : n ≤ 255) (hsep : sep = (if k = 3 then W8 58 else W8 46)) :
    ipv4port.octStep h k i = some (i + x.length + 1, W8 (n : Int)) := by
  have hsd : isDigit sep = false := by
    rw [hsep]; split <;> decide
  obtain ⟨hv, hne⟩ := ipv4port.digitsVal_of_decNat hx
  have hl3 : x.length ≤ 3 := by
    rcases Net.decNat_len hx (show n < 10 ^ 3 by omega) with e | e <;> omega
  have hr := ipv4port.octInner_run h i (sep :: rest) (by intro c hc; simp at hc; subst hc; exact hsd)
    x pre 0 n 3 hh hv (by omega) (by omega) hl3
  rw [hi] at hr
  have hxl : x.length ≠ 0 := by simpa using hne
  have hhl : i + x.length < h.length := by rw [hh, ← hi]; simp
  have c1 : ¬(i + x.length - i = 0 ∨ 255 < n ∨ (1 < i + x.length - i ∧ ipv4port.hget h i = W8 48)) := by
    rintro (hc | hc | ⟨hc1, hc2⟩)
    · omega
    · omega
    · -- a numeral of two or three digits does not start with `0`
      match x, hx with
      | c :: d :: s, hx =>
        simp only [decNat] at hx
        split at hx
        · cases hx
        · rename_i hc0
          apply hc0
          rw [hh, ← hi, List.append_assoc, List.cons_append, ipv4port.hget_mid] at hc2
          rw [hc2]; rfl
      | [c], _ => simp at hc1
      | [], hx => simp [decNat] at hx
  have c2 : ¬(h.length ≤ i + x.length ∨
      ipv4port.hget h (i + x.length) ≠ (if k = 3 then W8 58 else W8 46)) := by
    rintro (hc | hc)
    · omega
    · apply hc
      rw [show i + x.length = (pre ++ x).length by simp; omega, hh, ipv4port.hget_mid]
      exact hsep
  unfold ipv4port.octStep
  simp only [hr]
  rw [if_neg c1, if_neg c2]

/-- **On an `AddrOk` address, `FromHostPort` succeeds and `String()` gives the address back.** -/
theorem ipv4port.fhp_of_addrOk {a : List w8} (h : addrOk a = true) :
    ∃ o p, ipv4port.fhp a = some (o, p) ∧ ipv4port.render o p = a := by
  unfold addrOk at h
  split at h
  · rename_i n1 n2 n3 n4 p hp
    obtain ⟨ip, ps, x1, x2, x3, x4, hs, hs', d1, d2, d3, d4, d5⟩ := parseAddr_some hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, portOk, Bool.or_eq_true] at h
    obtain ⟨ha, -⟩ := splitBy_shape0 58 a
    obtain ⟨hip, -⟩ := splitBy_shape0 46 ip
    rw [hs] at ha
    rw [hs'] at hip
    have ha' : a = x1 ++ 46 :: (x2 ++ 46 :: (x3 ++ 46 :: (x4 ++ 58 :: ps))) := by
      rw [ha, hip]
      simp [List.intercalate_cons_cons, List.append_assoc]
    have b1 : n1 ≤ 255 := by omega
    have b2 : n2 ≤ 255 := by omega
    have b3 : n3 ≤ 255 := by omega
    have b4 : n4 ≤ 255 := by omega
    have bp : p ≤ 65535 := by omega
    subst ha'
    refine ⟨[W8 (n1 : Int), W8 (n2 : Int), W8 (n3 : Int), W8 (n4 : Int)], p, ?_, ?_⟩
    · have hH : x1 ++ 46 :: (x2 ++ 46 :: (x3 ++ 46 :: (x4 ++ 58 :: ps))) =
          (x1 ++ [46] ++ x2 ++ [46] ++ x3 ++ [46] ++ x4 ++ [58]) ++ ps := by simp
      rw [hH]
      have e1 := ipv4port.octStep_run ((x1 ++ [46] ++ x2 ++ [46] ++ x3 ++ [46] ++ x4 ++ [58]) ++ ps) 0 0
        [] x1 (x2 ++ 46 :: (x3 ++ 46 :: (x4 ++ 58 :: ps))) 46 n1 (by simp) rfl d1 b1 rfl
      have e2 := ipv4port.octStep_run ((x1 ++ [46] ++ x2 ++ [46] ++ x3 ++ [46] ++ x4 ++ [58]) ++ ps) 1
        (0 + x1.length + 1) (x1 ++ [46]) x2 (x3 ++ 46 :: (x4 ++ 58 :: ps)) 46 n2 (by simp)
        (by simp) d2 b2 rfl
      have e3 := ipv4port.octStep_run ((x1 ++ [46] ++ x2 ++ [46] ++ x3 ++ [46] ++ x4 ++ [58]) ++ ps) 2
        (0 + x1.length + 1 + x2.length + 1) (x1 ++ [46] ++ x2 ++ [46]) x3 (x4 ++ 58 :: ps) 46 n3
        (by simp) (by simp; omega) d3 b3 rfl
      have e4 := ipv4port.octStep_run ((x1 ++ [46] ++ x2 ++ [46] ++ x3 ++ [46] ++ x4 ++ [58]) ++ ps) 3
        (0 + x1.length + 1 + x2.length + 1 + x3.length + 1) (x1 ++ [46] ++ x2 ++ [46] ++ x3 ++ [46])
        x4 ps 58 n4 (by simp) (by simp; omega) d4 b4 rfl
      have hoct : ipv4port.octLoop ((x1 ++ [46] ++ x2 ++ [46] ++ x3 ++ [46] ++ x4 ++ [58]) ++ ps) 4 0 [] =
          some ((x1 ++ [46] ++ x2 ++ [46] ++ x3 ++ [46] ++ x4 ++ [58]).length,
            [W8 (n1 : Int), W8 (n2 : Int), W8 (n3 : Int), W8 (n4 : Int)]) := by
        rw [ipv4port.octLoop_succ, show 3 - 3 = 0 from rfl, e1, Option.bind_some,
          ipv4port.octLoop_succ, show 3 - 2 = 1 from rfl, e2, Option.bind_some,
          ipv4port.octLoop_succ, show 3 - 1 = 2 from rfl, e3, Option.bind_some,
          ipv4port.octLoop_succ, show 3 - 0 = 3 from rfl, e4, Option.bind_some]
        simp only [ipv4port.octLoop, List.nil_append, List.cons_append, List.singleton_append,
          Option.some.injEq, Prod.mk.injEq, and_true]
        simp; omega
      obtain ⟨hv5, hne5⟩ := ipv4port.digitsVal_of_decNat d5
      have hport := ipv4port.portLoop_run ((x1 ++ [46] ++ x2 ++ [46] ++ x3 ++ [46] ++ x4 ++ [58]) ++ ps)
        ps (x1 ++ [46] ++ x2 ++ [46] ++ x3 ++ [46] ++ x4 ++ [58]) 0 p ps.length rfl hv5 (by omega)
        (Nat.le_refl _)
      have hps : ps.length ≠ 0 := by simpa using hne5
      apply ipv4port.fhp_port_some _ _ _ _ _ hoct
      · rw [List.length_append, Nat.add_sub_cancel_left]
        exact hport
      · simp only [List.length_append]; omega
    · simp only [ipv4port.render, List.getD_cons_zero, List.getD_cons_succ]
      rw [ipv4port.W8_toNat _ (by omega), ipv4port.W8_toNat _ (by omega),
        ipv4port.W8_toNat _ (by omega), ipv4port.W8_toNat _ (by omega),
        ipv4port.decStr_of_decNat d1, ipv4port.decStr_of_decNat d2, ipv4port.decStr_of_decNat d3,
        ipv4port.decStr_of_decNat d4, ipv4port.decStr_of_decNat d5]
      simp
  · cases h

/-- **Every `AddrOk` address parses back.** -/
theorem ipv4port.parsesBack_of_addrOk {a : List w8} (h : addrOk a = true) :
    ipv4port.parsesBack a = true := by
  obtain ⟨o, p, hf, hr⟩ := ipv4port.fhp_of_addrOk h
  simp [ipv4port.parsesBack, hf, hr]

end Perennial.github_com.tangledbytes.go_vsr.pkg
