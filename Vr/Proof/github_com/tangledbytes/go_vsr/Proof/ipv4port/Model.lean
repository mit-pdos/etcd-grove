/- Lean-first (no Rocq counterpart).

# go-vsr's `ipv4port`, as pure functions

`(*IPv4Port).FromHostPort`'s parse (`fhp`: the four octet runs, each at most three digits, separated
by dots and a colon, then the port's digits, its loops as recursions on fuel, step for step as the
Go), its `String()` (`render`, the fields in canonical decimal, `decimal`'s `decStr`), and `Less` on
two parses (`lessP`: the first of the IPs' four bytes that differ, else the ports: by `ipNum`, then
the port, `lessP_iff`). What
`vsrnet.WellFormed` checks of a go-vsr address (`parsesBack`: the parse succeeds and renders to
the address) and of two servers' (`lessAddr`).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

noncomputable section

namespace Perennial.github_com.tangledbytes.go_vsr.pkg

/-- The decimal digits of `n` with fuel `f` (none for `0`). -/
def ipv4port.digitsF : Nat → Nat → List w8
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else ipv4port.digitsF f (n / 10) ++ [W8 (48 + (n % 10 : Nat))]

/-- The decimal digits of `n` (none for `0`). -/
def ipv4port.digits (n : Nat) : List w8 := ipv4port.digitsF n n

/-- `n` in decimal, as `fmt`'s `%d`. -/
def ipv4port.decStr (n : Nat) : List w8 := if n = 0 then [W8 48] else ipv4port.digits n

/-- `c` is a decimal digit (`'0' <= c && c <= '9'`). -/
def ipv4port.isDig (c : w8) : Bool := decide (48 ≤ c.toNat ∧ c.toNat ≤ 57)

/-- A digit's value (`int(c - '0')`). -/
def ipv4port.dval (c : w8) : Nat := c.toNat - 48

/-- The byte at `i` (`0` past the end: never read there). -/
def ipv4port.hget (h : List w8) (i : Nat) : w8 := h.getD i 0

/-- An octet's digit loop from `i` with value `v`, the octet started at `start`, with fuel `f`
(at most three digits): the index and value it stops at. -/
def ipv4port.octInner (h : List w8) (start : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, i, v => (i, v)
  | f + 1, i, v =>
    if i < h.length ∧ ipv4port.isDig (ipv4port.hget h i) = true ∧ i - start < 3 then
      ipv4port.octInner h start f (i + 1) (v * 10 + ipv4port.dval (ipv4port.hget h i))
    else (i, v)

/-- Octet `k`'s parse from `i`: its digits (one to three, no leading zero, at most 255), then its
separator (`.`, `:` after the last), past which it stops; or the error. -/
def ipv4port.octStep (h : List w8) (k i : Nat) : Option (Nat × w8) :=
  let r := ipv4port.octInner h i 3 i 0
  let dg := r.1 - i
  if dg = 0 ∨ 255 < r.2 ∨ (1 < dg ∧ ipv4port.hget h i = W8 48) then none
  else if h.length ≤ r.1 ∨ ipv4port.hget h r.1 ≠ (if k = 3 then W8 58 else W8 46) then none
  else some (r.1 + 1, W8 (r.2 : Int))

/-- The octets' loop, `f` octets left (octet `4 - f` next), from `i`, with the octets `acc` so far. -/
def ipv4port.octLoop (h : List w8) : Nat → Nat → List w8 → Option (Nat × List w8)
  | 0, i, acc => some (i, acc)
  | f + 1, i, acc =>
    match ipv4port.octStep h (3 - f) i with
    | none => none
    | some (i', o) => ipv4port.octLoop h f i' (acc ++ [o])

/-- The port's digit loop from `i` with value `p`, fuel `f` (refused once `p > (1<<31)/10`
before a digit). -/
def ipv4port.portLoop (h : List w8) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, i, p => some (i, p)
  | f + 1, i, p =>
    if i < h.length ∧ ipv4port.isDig (ipv4port.hget h i) = true then
      if 214748364 < p then none
      else ipv4port.portLoop h f (i + 1) (p * 10 + ipv4port.dval (ipv4port.hget h i))
    else some (i, p)

/-- **`FromHostPort(h)`'s parse**: the four octets and the port, or `none` (an error). -/
def ipv4port.fhp (h : List w8) : Option (List w8 × Nat) :=
  match ipv4port.octLoop h 4 0 [] with
  | none => none
  | some (i, o) =>
    match ipv4port.portLoop h (h.length - i) i 0 with
    | none => none
    | some (j, p) => if j = i ∨ j ≠ h.length then none else some (o, p)

/-- A parse's `String()`: the octets and the port in decimal, `a.b.c.d:p`. -/
def ipv4port.render (o : List w8) (p : Nat) : List w8 :=
  ipv4port.decStr (o.getD 0 0).toNat ++ [W8 46] ++ ipv4port.decStr (o.getD 1 0).toNat ++ [W8 46] ++
    ipv4port.decStr (o.getD 2 0).toNat ++ [W8 46] ++ ipv4port.decStr (o.getD 3 0).toNat ++ [W8 58] ++
    ipv4port.decStr p

/-- A parse's IP field (`First`): the 16-byte form of the IPv4 address. -/
def ipv4port.ipBytes (o : List w8) : List w8 :=
  [W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 255, W8 255] ++ o

/-- **`a` parses back**: `FromHostPort(a)` succeeds and its `String()` is `a`. -/
def ipv4port.parsesBack (a : List w8) : Bool :=
  match ipv4port.fhp a with
  | some (o, p) => decide (ipv4port.render o p = a)
  | none => false

/-- `Less` on two parses: the first of the IPs' four bytes that differ decides, else the ports. -/
def ipv4port.lessP (o : List w8) (p : Nat) (o' : List w8) (p' : Nat) : Bool :=
  if o.getD 0 0 ≠ o'.getD 0 0 then decide ((o.getD 0 0).toNat < (o'.getD 0 0).toNat)
  else if o.getD 1 0 ≠ o'.getD 1 0 then decide ((o.getD 1 0).toNat < (o'.getD 1 0).toNat)
  else if o.getD 2 0 ≠ o'.getD 2 0 then decide ((o.getD 2 0).toNat < (o'.getD 2 0).toNat)
  else if o.getD 3 0 ≠ o'.getD 3 0 then decide ((o.getD 3 0).toNat < (o'.getD 3 0).toNat)
  else decide (p < p')

/-- `Less` on the parses of `a` and `b` (`false` if either does not parse). -/
def ipv4port.lessAddr (a b : List w8) : Bool :=
  match ipv4port.fhp a, ipv4port.fhp b with
  | some (o, p), some (o', p') => ipv4port.lessP o p o' p'
  | _, _ => false

/-- An IP's four bytes as a big-endian number (`binary.BigEndian.Uint32`). -/
def ipv4port.ipNum (o : List w8) : Nat :=
  (o.getD 0 0).toNat * 16777216 + (o.getD 1 0).toNat * 65536 + (o.getD 2 0).toNat * 256 +
    (o.getD 3 0).toNat

/-- `lessP` is the order by `ipNum`, then the port. -/
theorem ipv4port.lessP_iff (o : List w8) (p : Nat) (o' : List w8) (p' : Nat) :
    ipv4port.lessP o p o' p' = true ↔
      ipv4port.ipNum o < ipv4port.ipNum o' ∨ (ipv4port.ipNum o = ipv4port.ipNum o' ∧ p < p') := by
  have a0 : (o.getD 0 0).toNat < 256 := (o.getD 0 0).isLt
  have a1 : (o.getD 1 0).toNat < 256 := (o.getD 1 0).isLt
  have a2 : (o.getD 2 0).toNat < 256 := (o.getD 2 0).isLt
  have a3 : (o.getD 3 0).toNat < 256 := (o.getD 3 0).isLt
  have b0 : (o'.getD 0 0).toNat < 256 := (o'.getD 0 0).isLt
  have b1 : (o'.getD 1 0).toNat < 256 := (o'.getD 1 0).isLt
  have b2 : (o'.getD 2 0).toNat < 256 := (o'.getD 2 0).isLt
  have b3 : (o'.getD 3 0).toNat < 256 := (o'.getD 3 0).isLt
  unfold ipv4port.lessP ipv4port.ipNum
  simp only [ne_eq, ← BitVec.toNat_inj]
  repeat' split
  all_goals
    rename_i h
    simp only [Classical.not_not, decide_eq_true_eq] at *
    omega

/-- On four-byte IPs, `ipNum` tells them apart. -/
theorem ipv4port.ipNum_inj {o o' : List w8} (h : o.length = 4) (h' : o'.length = 4)
    (e : ipv4port.ipNum o = ipv4port.ipNum o') : o = o' := by
  rcases o with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at h <;> try omega
  rcases o' with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at h' <;> try omega
  have a0 : x0.toNat < 256 := x0.isLt
  have a1 : x1.toNat < 256 := x1.isLt
  have a2 : x2.toNat < 256 := x2.isLt
  have a3 : x3.toNat < 256 := x3.isLt
  have b0 : y0.toNat < 256 := y0.isLt
  have b1 : y1.toNat < 256 := y1.isLt
  have b2 : y2.toNat < 256 := y2.isLt
  have b3 : y3.toNat < 256 := y3.isLt
  unfold ipv4port.ipNum at e
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some] at e
  have e0 : x0 = y0 := BitVec.eq_of_toNat_eq (by omega)
  have e1 : x1 = y1 := BitVec.eq_of_toNat_eq (by omega)
  have e2 : x2 = y2 := BitVec.eq_of_toNat_eq (by omega)
  have e3 : x3 = y3 := BitVec.eq_of_toNat_eq (by omega)
  rw [e0, e1, e2, e3]

theorem ipv4port.lessP_irrefl (o : List w8) (p : Nat) : ipv4port.lessP o p o p = false := by
  cases h : ipv4port.lessP o p o p
  · rfl
  · have := (ipv4port.lessP_iff _ _ _ _).1 h; omega

theorem ipv4port.lessP_asymm (o : List w8) (p : Nat) (o' : List w8) (p' : Nat)
    (h : ipv4port.lessP o p o' p' = true) : ipv4port.lessP o' p' o p = false := by
  have h1 := (ipv4port.lessP_iff _ _ _ _).1 h
  cases h2 : ipv4port.lessP o' p' o p
  · rfl
  · have := (ipv4port.lessP_iff _ _ _ _).1 h2; omega

theorem ipv4port.lessP_trans (o : List w8) (p : Nat) (o' : List w8) (p' : Nat) (o'' : List w8)
    (p'' : Nat) (h1 : ipv4port.lessP o p o' p' = true) (h2 : ipv4port.lessP o' p' o'' p'' = true) :
    ipv4port.lessP o p o'' p'' = true := by
  have := (ipv4port.lessP_iff _ _ _ _).1 h1
  have := (ipv4port.lessP_iff _ _ _ _).1 h2
  exact (ipv4port.lessP_iff _ _ _ _).2 (by omega)

/-- On four-byte IPs, `lessP` orders any two different parses. -/
theorem ipv4port.lessP_total {o o' : List w8} (p p' : Nat) (h : o.length = 4)
    (h' : o'.length = 4) (hne : (o, p) ≠ (o', p')) :
    ipv4port.lessP o p o' p' = true ∨ ipv4port.lessP o' p' o p = true := by
  rw [ipv4port.lessP_iff, ipv4port.lessP_iff]
  by_cases e : ipv4port.ipNum o = ipv4port.ipNum o'
  · have ho := ipv4port.ipNum_inj h h' e
    subst ho
    have : p ≠ p' := fun hp => hne (by rw [hp])
    omega
  · omega

theorem ipv4port.lessAddr_irrefl (a : List w8) : ipv4port.lessAddr a a = false := by
  unfold ipv4port.lessAddr
  cases ipv4port.fhp a with
  | none => rfl
  | some x => exact ipv4port.lessP_irrefl _ _

theorem ipv4port.lessAddr_asymm (a b : List w8) (h : ipv4port.lessAddr a b = true) :
    ipv4port.lessAddr b a = false := by
  unfold ipv4port.lessAddr at *
  rcases ha : ipv4port.fhp a with _ | ⟨o, p⟩ <;> rcases hb : ipv4port.fhp b with _ | ⟨o', p'⟩ <;>
    simp only [ha, hb] at h ⊢
  all_goals first | exact ipv4port.lessP_asymm _ _ _ _ h | cases h

theorem ipv4port.lessAddr_trans (a b c : List w8) (h1 : ipv4port.lessAddr a b = true)
    (h2 : ipv4port.lessAddr b c = true) : ipv4port.lessAddr a c = true := by
  unfold ipv4port.lessAddr at *
  rcases ha : ipv4port.fhp a with _ | ⟨o, p⟩ <;> rcases hb : ipv4port.fhp b with _ | ⟨o', p'⟩ <;>
    rcases hc : ipv4port.fhp c with _ | ⟨o'', p''⟩ <;> simp only [ha, hb, hc] at h1 h2 ⊢
  all_goals first | exact ipv4port.lessP_trans _ _ _ _ _ _ h1 h2 | cases h1 | cases h2

/-- The octets' loop adds one octet per round. -/
theorem ipv4port.octLoop_length (h : List w8) :
    ∀ (f i : Nat) (acc : List w8) (j : Nat) (o : List w8),
      ipv4port.octLoop h f i acc = some (j, o) → o.length = acc.length + f := by
  intro f
  induction f with
  | zero => intro i acc j o H; simp [ipv4port.octLoop] at H; rw [← H.2]; rfl
  | succ f ih =>
    intro i acc j o H
    simp only [ipv4port.octLoop] at H
    split at H
    · cases H
    · rw [ih _ _ _ _ H]; simp; omega

/-- A parse has four octets. -/
theorem ipv4port.fhp_length {h o : List w8} {p : Nat} (H : ipv4port.fhp h = some (o, p)) :
    o.length = 4 := by
  unfold ipv4port.fhp at H
  split at H
  · cases H
  · rename_i i o' ho
    split at H
    · cases H
    · split at H
      · cases H
      · cases H; simpa using ipv4port.octLoop_length h 4 0 [] _ _ ho

theorem ipv4port.octInner_stop (h : List w8) (start f i v : Nat)
    (hc : ¬(i < h.length ∧ ipv4port.isDig (ipv4port.hget h i) = true ∧ i - start < 3)) :
    ipv4port.octInner h start f i v = (i, v) := by
  cases f <;> simp only [ipv4port.octInner, if_neg hc]

theorem ipv4port.octInner_step (h : List w8) (start f i v : Nat)
    (hc : i < h.length ∧ ipv4port.isDig (ipv4port.hget h i) = true ∧ i - start < 3) :
    ipv4port.octInner h start (f + 1) i v =
      ipv4port.octInner h start f (i + 1) (v * 10 + ipv4port.dval (ipv4port.hget h i)) := by
  simp only [ipv4port.octInner, if_pos hc]

theorem ipv4port.octLoop_succ (h : List w8) (f i : Nat) (acc : List w8) :
    ipv4port.octLoop h (f + 1) i acc =
      (ipv4port.octStep h (3 - f) i).bind (fun r => ipv4port.octLoop h f r.1 (acc ++ [r.2])) := by
  simp only [ipv4port.octLoop]
  cases ipv4port.octStep h (3 - f) i <;> rfl

theorem ipv4port.portLoop_stop (h : List w8) (f i p : Nat)
    (hc : ¬(i < h.length ∧ ipv4port.isDig (ipv4port.hget h i) = true)) :
    ipv4port.portLoop h f i p = some (i, p) := by
  cases f <;> simp only [ipv4port.portLoop, if_neg hc]

theorem ipv4port.portLoop_step (h : List w8) (f i p : Nat)
    (hc : i < h.length ∧ ipv4port.isDig (ipv4port.hget h i) = true) :
    ipv4port.portLoop h (f + 1) i p =
      if 214748364 < p then none
      else ipv4port.portLoop h f (i + 1) (p * 10 + ipv4port.dval (ipv4port.hget h i)) := by
  simp only [ipv4port.portLoop, if_pos hc]

theorem ipv4port.fhp_of_octLoop (h : List w8) (i : Nat) (o : List w8)
    (H : ipv4port.octLoop h 4 0 [] = some (i, o)) :
    ipv4port.fhp h = match ipv4port.portLoop h (h.length - i) i 0 with
      | none => none
      | some (j, p) => if j = i ∨ j ≠ h.length then none else some (o, p) := by
  simp only [ipv4port.fhp, H]

theorem ipv4port.fhp_none_of_octLoop (h : List w8) (H : ipv4port.octLoop h 4 0 [] = none) :
    ipv4port.fhp h = none := by
  simp only [ipv4port.fhp, H]

/-- The octets' loop at octet `k` (from `i`, `acc` so far) fails when octet `k`'s step does
(`octInner` stopping at `j` with value `w`). -/
theorem ipv4port.octLoop_fail (h : List w8) (k i : Nat) (acc : List w8) (j w : Nat) (hk : k ≤ 3)
    (Hloop : ipv4port.octLoop h (4 - k) i acc = ipv4port.octLoop h 4 0 [])
    (Hstop : ipv4port.octInner h i 3 i 0 = (j, w))
    (hfail : (j - i = 0 ∨ 255 < w ∨ (1 < j - i ∧ ipv4port.hget h i = W8 48)) ∨
      (h.length ≤ j ∨ ipv4port.hget h j ≠ (if k = 3 then W8 58 else W8 46))) :
    ipv4port.fhp h = none := by
  apply ipv4port.fhp_none_of_octLoop
  rw [← Hloop, show 4 - k = (3 - k) + 1 by omega, ipv4port.octLoop_succ,
    show 3 - (3 - k) = k by omega]
  have : ipv4port.octStep h k i = none := by
    unfold ipv4port.octStep
    simp only [Hstop]
    rcases hfail with hf | hf
    · rw [if_pos hf]
    · split <;> simp_all
  rw [this]
  rfl

/-- The octets' loop past octet `k` when its step succeeds. -/
theorem ipv4port.octLoop_ok (h : List w8) (k i : Nat) (acc : List w8) (j w : Nat) (hk : k ≤ 3)
    (Hloop : ipv4port.octLoop h (4 - k) i acc = ipv4port.octLoop h 4 0 [])
    (Hstop : ipv4port.octInner h i 3 i 0 = (j, w))
    (hok : ¬(j - i = 0 ∨ 255 < w ∨ (1 < j - i ∧ ipv4port.hget h i = W8 48)))
    (hsep : ¬(h.length ≤ j ∨ ipv4port.hget h j ≠ (if k = 3 then W8 58 else W8 46))) :
    ipv4port.octLoop h (4 - (k + 1)) (j + 1) (acc ++ [W8 (w : Int)]) = ipv4port.octLoop h 4 0 [] := by
  rw [← Hloop, show 4 - k = (3 - k) + 1 by omega, ipv4port.octLoop_succ,
    show 3 - (3 - k) = k by omega, show 4 - (k + 1) = 3 - k by omega]
  have : ipv4port.octStep h k i = some (j + 1, W8 (w : Int)) := by
    unfold ipv4port.octStep
    simp only [Hstop]
    rw [if_neg hok, if_neg hsep]
  rw [this]
  rfl

theorem ipv4port.hget_some (a : List w8) (n : Nat) (h : n < a.length) :
    a[n]? = some (ipv4port.hget a n) := by
  rw [List.getElem?_eq_getElem h]
  simp [ipv4port.hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem ipv4port.hget_of (a : List w8) (n : Nat) (c : w8) (h : a[n]? = some c) :
    ipv4port.hget a n = c := by
  simp [ipv4port.hget, List.getD_eq_getElem?_getD, h]

/-- The octets' loop done (`f = 0` left): its result. -/
theorem ipv4port.octLoop_done (h : List w8) (i : Nat) (acc : List w8)
    (Hloop : ipv4port.octLoop h 0 i acc = ipv4port.octLoop h 4 0 []) :
    ipv4port.octLoop h 4 0 [] = some (i, acc) := by
  rw [← Hloop]; rfl

/-- The port's loop past a digit, under the bound. -/
theorem ipv4port.portLoop_next (h : List w8) (j p : Nat) (c : w8) (hj : j < h.length)
    (hc : h[j]? = some c) (hdig : ipv4port.isDig c = true) (hp : ¬ 214748364 < p) :
    ipv4port.portLoop h (h.length - (j + 1)) (j + 1) (p * 10 + ipv4port.dval c) =
      ipv4port.portLoop h (h.length - j) j p := by
  rw [show h.length - j = (h.length - (j + 1)) + 1 by omega, ipv4port.portLoop_step,
    if_neg hp, ipv4port.hget_of h j c hc]
  exact ⟨hj, by rw [ipv4port.hget_of h j c hc]; exact hdig⟩

/-- The port's loop refuses a digit past the bound. -/
theorem ipv4port.portLoop_over (h : List w8) (j p : Nat) (c : w8) (hj : j < h.length)
    (hc : h[j]? = some c) (hdig : ipv4port.isDig c = true) (hp : 214748364 < p) :
    ipv4port.portLoop h (h.length - j) j p = none := by
  rw [show h.length - j = (h.length - (j + 1)) + 1 by omega, ipv4port.portLoop_step, if_pos hp]
  exact ⟨hj, by rw [ipv4port.hget_of h j c hc]; exact hdig⟩

/-- `fhp` from the octets' loop and the port's loop. -/
theorem ipv4port.fhp_port (h : List w8) (i : Nat) (o : List w8) (j p : Nat)
    (Hoct : ipv4port.octLoop h 4 0 [] = some (i, o))
    (Hp : ipv4port.portLoop h (h.length - i) i 0 = some (j, p)) :
    ipv4port.fhp h = if j = i ∨ j ≠ h.length then none else some (o, p) := by
  rw [ipv4port.fhp_of_octLoop h i o Hoct, Hp]

theorem ipv4port.fhp_port_none (h : List w8) (i : Nat) (o : List w8) (j p : Nat)
    (Hoct : ipv4port.octLoop h 4 0 [] = some (i, o))
    (Hp : ipv4port.portLoop h (h.length - i) i 0 = some (j, p)) (hb : j = i ∨ j ≠ h.length) :
    ipv4port.fhp h = none := by
  rw [ipv4port.fhp_port h i o j p Hoct Hp, if_pos hb]

theorem ipv4port.fhp_port_some (h : List w8) (i : Nat) (o : List w8) (j p : Nat)
    (Hoct : ipv4port.octLoop h 4 0 [] = some (i, o))
    (Hp : ipv4port.portLoop h (h.length - i) i 0 = some (j, p)) (hb : ¬(j = i ∨ j ≠ h.length)) :
    ipv4port.fhp h = some (o, p) := by
  rw [ipv4port.fhp_port h i o j p Hoct Hp, if_neg hb]

theorem ipv4port.digitsF_fuel (f : Nat) : ∀ (g n : Nat), n ≤ f → n ≤ g →
    ipv4port.digitsF f n = ipv4port.digitsF g n := by
  induction f with
  | zero =>
    intro g n hf hg
    have : n = 0 := by omega
    subst this
    cases g <;> simp [ipv4port.digitsF]
  | succ f ih =>
    intro g n hf hg
    cases g with
    | zero =>
      have : n = 0 := by omega
      subst this; simp [ipv4port.digitsF]
    | succ g =>
      simp only [ipv4port.digitsF]
      split
      · rfl
      · rw [ih g (n / 10) (by omega) (by omega)]

theorem ipv4port.digits_step (n : Nat) (h : n ≠ 0) :
    ipv4port.digits n = ipv4port.digits (n / 10) ++ [W8 (48 + (n % 10 : Nat))] := by
  unfold ipv4port.digits
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [ipv4port.digitsF, Nat.add_one_ne_zero, ↓reduceIte]
  rw [ipv4port.digitsF_fuel m ((m + 1) / 10) ((m + 1) / 10) (by omega) (Nat.le_refl _)]

theorem ipv4port.digits_zero : ipv4port.digits 0 = [] := by
  simp [ipv4port.digits, ipv4port.digitsF]

end Perennial.github_com.tangledbytes.go_vsr.pkg
