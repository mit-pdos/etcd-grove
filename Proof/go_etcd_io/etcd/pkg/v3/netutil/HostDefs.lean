/-
**A canonical dotted-IPv4 `host:port`** (m1-adv, 2026-12-12; pure, decidable; ledger 2026-12-12 "adv:
`netutil.normalizeHost`'s axiom narrowed to canonical dotted-IPv4 hosts"): the hosts on which `normalizeHost`'s
trust-boundary axiom claims `normalizeHost(h) = h` (`netutil.ipv4HostPort`), and that they are hosts of `http.urlHostOk`'s
grammar (`netutil.ipv4HostPort_urlHostOk`). The parse is the net extension's (`Net.splitBy`, `Net.decNat`: the pieces of
`Net.parseAddr`, D20), without its address ranges. With the facts about `Net.splitBy` and `Net.decNat` it needs (until
2026-12-12 in `examples/etcd/dist/AddrPlain.lean`, as `etcd_dist.*`). Lean-first.
-/
module

public import GooseLang.Ext.Net.Impl
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.URLs

@[expose] public section

namespace Perennial
namespace EtcdGrove
namespace netutil

/-! ## `Net.splitBy` and `Net.decNat` -/

/-- `splitBy` returns at least one piece. -/
theorem splitBy_ne_nil (sep : w8) : ∀ (s cur : GoString), Net.splitBy sep s cur ≠ []
  | [], cur => by simp [Net.splitBy]
  | d :: s, cur => by
    simp only [Net.splitBy]
    by_cases hd : d.toNat = sep.toNat
    · rw [if_pos hd]; simp
    · rw [if_neg hd]; exact splitBy_ne_nil sep s (d :: cur)

/-- Every byte of the current piece and of the rest is a separator or in a piece. -/
theorem splitBy_cover (sep : w8) : ∀ (s cur : GoString) (c : w8), (c ∈ cur ∨ c ∈ s) →
    c.toNat = sep.toNat ∨ ∃ p ∈ Net.splitBy sep s cur, c ∈ p
  | [], cur, c, h => by
    right
    refine ⟨cur.reverse, by simp [Net.splitBy], ?_⟩
    rcases h with h | h
    · exact List.mem_reverse.2 h
    · simp at h
  | d :: s, cur, c, h => by
    simp only [Net.splitBy]
    by_cases hd : d.toNat = sep.toNat
    · rw [if_pos hd]
      rcases h with h | h
      · exact Or.inr ⟨cur.reverse, by simp, List.mem_reverse.2 h⟩
      · rcases List.mem_cons.1 h with rfl | h
        · exact Or.inl hd
        · rcases splitBy_cover sep s [] c (Or.inr h) with h' | ⟨p, hp, hc⟩
          · exact Or.inl h'
          · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hc⟩
    · rw [if_neg hd]
      apply splitBy_cover sep s (d :: cur) c
      rcases h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.1 h with rfl | h
        · exact Or.inl (by simp)
        · exact Or.inr h

/-- One piece: no separator in the rest. -/
theorem splitBy_one (sep : w8) : ∀ (s cur y : GoString), Net.splitBy sep s cur = [y] →
    y = cur.reverse ++ s ∧ ∀ c ∈ s, c.toNat ≠ sep.toNat
  | [], cur, y, h => by
    simp only [Net.splitBy, List.cons.injEq, and_true] at h
    subst h; simp
  | d :: s, cur, y, h => by
    simp only [Net.splitBy] at h
    by_cases hd : d.toNat = sep.toNat
    · rw [if_pos hd] at h
      simp only [List.cons.injEq] at h
      exact absurd h.2 (splitBy_ne_nil sep s [])
    · rw [if_neg hd] at h
      obtain ⟨h1, h2⟩ := splitBy_one sep s (d :: cur) y h
      refine ⟨by simp [h1], ?_⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hd
      · exact h2 c hc

/-- Two pieces: the rest is the first piece's remainder, one separator, then the second piece. -/
theorem splitBy_two (sep : w8) : ∀ (s cur x y : GoString), Net.splitBy sep s cur = [x, y] →
    ∃ u d, s = u ++ d :: y ∧ d.toNat = sep.toNat ∧ x = cur.reverse ++ u ∧
      ∀ c ∈ u, c.toNat ≠ sep.toNat
  | [], cur, x, y, h => by simp [Net.splitBy] at h
  | d :: s, cur, x, y, h => by
    simp only [Net.splitBy] at h
    by_cases hd : d.toNat = sep.toNat
    · rw [if_pos hd] at h
      simp only [List.cons.injEq] at h
      obtain ⟨hx, hy⟩ := h
      obtain ⟨hy1, -⟩ := splitBy_one sep s [] y hy
      simp only [List.reverse_nil, List.nil_append] at hy1
      exact ⟨[], d, by simp [hy1], hd, by simp [hx], by simp⟩
    · rw [if_neg hd] at h
      obtain ⟨u, e, hs, he, hx, hu⟩ := splitBy_two sep s (d :: cur) x y h
      refine ⟨d :: u, e, by simp [hs], he, by simp [hx], ?_⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hd
      · exact hu c hc

/-- Splitting a piece free of the separator moves it into the current piece. -/
theorem splitBy_append_free (sep : w8) : ∀ (x y cur : GoString), (∀ c ∈ x, c.toNat ≠ sep.toNat) →
    Net.splitBy sep (x ++ y) cur = Net.splitBy sep y (x.reverse ++ cur)
  | [], y, cur, _ => by simp
  | c :: x, y, cur, h => by
    rw [List.cons_append, Net.splitBy.eq_2, if_neg (h c List.mem_cons_self),
      splitBy_append_free sep x y (c :: cur) (fun d hd => h d (List.mem_cons_of_mem _ hd))]
    simp

/-- A string free of the separator is one piece. -/
theorem splitBy_free (sep : w8) (x : GoString) (h : ∀ c ∈ x, c.toNat ≠ sep.toNat) :
    Net.splitBy sep x [] = [x] := by
  have := splitBy_append_free sep x [] [] h
  simp only [List.append_nil] at this
  rw [this]; simp [Net.splitBy]

/-- A value of digits has only digits. -/
theorem digitsVal_digits : ∀ (s : GoString) (acc n : Nat), Net.digitsVal s acc = some n →
    ∀ c ∈ s, Net.isDigit c = true
  | [], _, _, _ => by simp
  | c :: s, acc, n, h => by
    simp only [Net.digitsVal] at h
    by_cases hc : Net.isDigit c = true
    · rw [if_pos hc] at h
      intro c' hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact hc
      · exact digitsVal_digits s _ n h c' hc'
    · rw [if_neg hc] at h; simp at h

/-- A canonical numeral is non-empty and all digits. -/
theorem decNat_digits : ∀ (s : GoString) (n : Nat), Net.decNat s = some n →
    s ≠ [] ∧ ∀ c ∈ s, Net.isDigit c = true
  | [], n, h => by simp [Net.decNat] at h
  | [c], n, h => ⟨by simp, digitsVal_digits [c] 0 n (by simpa only [Net.decNat] using h)⟩
  | c :: d :: s, n, h => by
    refine ⟨by simp, ?_⟩
    simp only [Net.decNat] at h
    by_cases h0 : c.toNat = 48
    · rw [if_pos h0] at h; simp at h
    · rw [if_neg h0] at h; exact digitsVal_digits _ 0 n h

/-- The index of the first separator is the length of a separator-free prefix. -/
theorem idxOf_sep (u p : GoString) (x : w8) (h : ∀ c ∈ u, c ≠ x) : (u ++ x :: p).idxOf x = u.length := by
  induction u with
  | nil => simp
  | cons c u ih =>
    have hc : c ≠ x := h c (by simp)
    have := ih (fun c' hc' => h c' (by simp [hc']))
    simp [List.idxOf_cons, hc, this]

/-! ## Canonical dotted-IPv4 `host:port` -/

/-- **A canonical decimal octet**: digits, at least one, no leading `0` unless the octet is `0` (`Net.decNat`), of a
value at most `255` (so at most three digits). -/
def ipv4Octet (x : GoString) : Prop :=
  match Net.decNat x with
  | some n => n ≤ 255
  | none => False

-- (the instances are term matches, not `split`: `split` builds private splitters, which `decide` in an importing
-- module cannot unfold)
instance (x : GoString) : Decidable (ipv4Octet x) := by
  unfold ipv4Octet
  exact match Net.decNat x with
  | some n => (inferInstance : Decidable (n ≤ 255))
  | none => isFalse id

/-- **A canonical dotted IPv4 address** `a.b.c.d`: four canonical decimal octets (`ipv4Octet`) joined by `.` (46). -/
def ipv4Host (host : GoString) : Prop :=
  match Net.splitBy 46 host [] with
  | [x1, x2, x3, x4] => ipv4Octet x1 ∧ ipv4Octet x2 ∧ ipv4Octet x3 ∧ ipv4Octet x4
  | _ => False

instance (host : GoString) : Decidable (ipv4Host host) := by
  unfold ipv4Host
  exact match Net.splitBy 46 host [] with
  | [x1, x2, x3, x4] =>
    (inferInstance : Decidable (ipv4Octet x1 ∧ ipv4Octet x2 ∧ ipv4Octet x3 ∧ ipv4Octet x4))
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => isFalse id

/-- **A canonical dotted-IPv4 `host:port`** (I-B: "a member advertises a canonical dotted-IPv4 host:port", what
`examples/etcd/dist`'s members check with `scw.AddrOk`, `Net.addrOk`; m1-adv, 2026-12-12, coordinator-E #92): exactly
one `:` (58), before it a canonical dotted IPv4 address (`ipv4Host`: four decimal octets at most `255` without leading
zeros, joined by `.`), after it a non-empty port of decimal digits. The hosts of `normalizeHost`'s trust-boundary
axiom (`netutil.normalizeHost.spec`): on them `normalizeHost` takes `net.ParseIP`'s IPv4 branch and `IP.String()`
prints the host again. A host of `http.urlHostOk`'s grammar (`ipv4HostPort_urlHostOk`); `decide` checks a literal. -/
def ipv4HostPort (h : GoString) : Prop :=
  match Net.splitBy 58 h [] with
  | [host, port] => ipv4Host host ∧ port ≠ [] ∧ ∀ c ∈ port, types.digitByte c
  | _ => False

instance (h : GoString) : Decidable (ipv4HostPort h) := by
  unfold ipv4HostPort
  exact match Net.splitBy 58 h [] with
  | [host, port] => (inferInstance : Decidable (ipv4Host host ∧ port ≠ [] ∧ ∀ c ∈ port, types.digitByte c))
  | [] | [_] | _ :: _ :: _ :: _ => isFalse id

example : ipv4HostPort go!"127.0.0.1:2380" := by decide
example : ipv4HostPort go!"10.77.1.1:2379" := by decide
example : ¬ ipv4HostPort go!"127.0.0.01:2380" := by decide
example : ¬ ipv4HostPort go!"localhost:2380" := by decide
example : ¬ ipv4HostPort go!"127.0.0.1" := by decide
example : ¬ ipv4HostPort go!"256.0.0.1:2380" := by decide

/-- A canonical numeral at most `255` is an octet. -/
theorem ipv4Octet_of {x : GoString} {n : Nat} (h : Net.decNat x = some n) (hn : n ≤ 255) : ipv4Octet x := by
  unfold ipv4Octet; rw [h]; exact hn

/-- An octet is non-empty and all digits. -/
theorem ipv4Octet_digits {x : GoString} (h : ipv4Octet x) : x ≠ [] ∧ ∀ c ∈ x, Net.isDigit c = true := by
  unfold ipv4Octet at h
  split at h
  · rename_i n hn
    exact decNat_digits x n hn
  · exact h.elim

/-- Every byte of a dotted IPv4 address is a digit or `.`. -/
theorem ipv4Host_bytes {host : GoString} (h : ipv4Host host) : ∀ c ∈ host, c.toNat = 46 ∨ Net.isDigit c = true := by
  unfold ipv4Host at h
  split at h
  · rename_i x1 x2 x3 x4 hsp
    obtain ⟨h1, h2, h3, h4⟩ := h
    intro c hc
    rcases splitBy_cover 46 host [] c (Or.inr hc) with h46 | ⟨q, hq, hcq⟩
    · exact Or.inl (by simpa using h46)
    · rw [hsp] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      right
      rcases hq with rfl | rfl | rfl | rfl
      · exact (ipv4Octet_digits h1).2 c hcq
      · exact (ipv4Octet_digits h2).2 c hcq
      · exact (ipv4Octet_digits h3).2 c hcq
      · exact (ipv4Octet_digits h4).2 c hcq
  · exact h.elim

/-- A dotted IPv4 address is non-empty. -/
theorem ipv4Host_ne_nil {host : GoString} (h : ipv4Host host) : host ≠ [] := by
  rintro rfl
  simp [ipv4Host, Net.splitBy] at h

/-- **`host:port` of a dotted IPv4 address and a non-empty decimal port** is canonical. -/
theorem ipv4HostPort_of (host port : GoString) (hh : ipv4Host host) (hp : port ≠ [])
    (hd : ∀ c ∈ port, types.digitByte c) : ipv4HostPort (host ++ (58 : w8) :: port) := by
  have hfree : ∀ c ∈ host, c.toNat ≠ (58 : w8).toNat := by
    intro c hc
    rcases ipv4Host_bytes hh c hc with h | h
    · rw [h]; decide
    · unfold Net.isDigit at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have : (58 : w8).toNat = 58 := rfl
      omega
  have hpfree : ∀ c ∈ port, c.toNat ≠ (58 : w8).toNat := by
    intro c hc
    have := hd c hc
    unfold types.digitByte at this
    have : (58 : w8).toNat = 58 := rfl
    omega
  have hsp : Net.splitBy 58 (host ++ (58 : w8) :: port) [] = [host, port] := by
    rw [splitBy_append_free 58 host _ [] hfree, Net.splitBy.eq_2, if_pos rfl, splitBy_free 58 port hpfree]
    simp
  unfold ipv4HostPort
  rw [hsp]
  show ipv4Host host ∧ port ≠ [] ∧ ∀ c ∈ port, types.digitByte c
  exact ⟨hh, hp, hd⟩

/-- **A canonical dotted-IPv4 `host:port` is a host of `http.urlHostOk`'s grammar.** -/
theorem ipv4HostPort_urlHostOk {a : GoString} (h : ipv4HostPort a) : http.urlHostOk a := by
  unfold ipv4HostPort at h
  split at h
  · rename_i ip p hsp
    obtain ⟨hh, hpne, hpd⟩ := h
    obtain ⟨u, d, ha, hd, hu, hnc⟩ := splitBy_two 58 a [] ip p hsp
    simp only [List.reverse_nil, List.nil_append] at hu
    subst hu
    have hd' : d = (58 : w8) := BitVec.eq_of_toNat_eq hd
    subst hd'
    subst ha
    have hidx : (ip ++ (58 : w8) :: p).idxOf (58 : w8) = ip.length :=
      idxOf_sep ip p 58 (fun c hc hc58 => hnc c hc (by rw [hc58]))
    unfold http.urlHostOk
    simp only [hidx]
    refine ⟨List.length_pos_iff.2 (ipv4Host_ne_nil hh), ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons]
      have := List.length_pos_iff.2 hpne
      omega
    · rw [List.take_left' rfl]
      intro c hc
      unfold http.urlHostByte
      rcases ipv4Host_bytes hh c hc with h46 | hdig
      · exact Or.inr (Or.inr (Or.inr (Or.inl h46)))
      · unfold Net.isDigit at hdig
        exact Or.inl (by simpa using hdig)
    · have hdrop : (ip ++ (58 : w8) :: p).drop (ip.length + 1) = p := by simp
      rw [hdrop]
      exact hpd
  · exact h.elim

end netutil
end EtcdGrove
end Perennial
