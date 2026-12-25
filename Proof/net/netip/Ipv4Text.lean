/-
The text of a canonical dotted IPv4 address (`netutil.ipv4Host`), read a byte at a time as
`netip.parseIPv4Fields` does. Pure.
-/
module
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.HostDefs

@[expose] public section
namespace Perennial
namespace net.netip
open EtcdGrove.netutil

theorem digitsVal_append : ∀ (a b : GoString) (acc : Nat),
    Net.digitsVal (a ++ b) acc = (Net.digitsVal a acc).bind (Net.digitsVal b)
  | [], b, acc => rfl
  | c :: a, b, acc => by
    simp only [List.cons_append, Net.digitsVal]
    split
    · exact digitsVal_append a b _
    · rfl

theorem digitsVal_mono : ∀ (s : GoString) (acc n : Nat), Net.digitsVal s acc = some n → acc ≤ n
  | [], acc, n, h => by simp only [Net.digitsVal, Option.some.injEq] at h; omega
  | c :: s, acc, n, h => by
    simp only [Net.digitsVal] at h
    split at h
    · have := digitsVal_mono s _ n h; omega
    · cases h

/-- After the digits `a` (value `v`) of an octet, the byte `c` is a digit that keeps it an octet. -/
theorem octet_next {a b : GoString} {c : w8} {v : Nat} (h : ipv4Octet (a ++ c :: b))
    (hv : Net.digitsVal a 0 = some v) :
    Net.isDigit c = true ∧ v * 10 + (c.toNat - 48) ≤ 255 ∧ ¬ (a.length = 1 ∧ v = 0) := by
  unfold ipv4Octet at h
  split at h
  · rename_i n hn
    have hd : Net.digitsVal (a ++ c :: b) 0 = some n := by
      match a, hn with
      | [], hn =>
        cases b with
        | nil => exact hn
        | cons d b => simp only [List.nil_append, Net.decNat] at hn ⊢; split at hn; cases hn; exact hn
      | [e], hn => simp only [List.cons_append, List.nil_append, Net.decNat] at hn ⊢; split at hn; cases hn; exact hn
      | e :: e' :: a, hn => simp only [List.cons_append, Net.decNat] at hn ⊢; split at hn; cases hn; exact hn
    rw [digitsVal_append, hv] at hd
    simp only [Option.bind_some, Net.digitsVal] at hd
    split at hd
    · rename_i hc
      refine ⟨hc, Nat.le_trans (digitsVal_mono _ _ _ hd) h, ?_⟩
      rintro ⟨h1, rfl⟩
      match a, h1 with
      | [e], _ =>
        simp only [List.cons_append, List.nil_append, Net.decNat] at hn
        split at hn
        · cases hn
        · rename_i he
          simp only [Net.digitsVal] at hv
          split at hv
          · rename_i hde
            simp only [Net.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hde
            simp only [Option.some.injEq] at hv; omega
          · cases hv
    · cases hd
  · exact h.elim

/-- The first piece starts with what is already read. -/
theorem splitBy_head (sep : w8) : ∀ (s cur : GoString), ∃ x ps, Net.splitBy sep s cur = (cur.reverse ++ x) :: ps
  | [], cur => ⟨[], [], by simp [Net.splitBy]⟩
  | c :: s, cur => by
    simp only [Net.splitBy]
    split
    · exact ⟨[], _, by rw [List.append_nil]⟩
    · obtain ⟨x, ps, h⟩ := splitBy_head sep s (c :: cur)
      exact ⟨c :: x, ps, by rw [h]; simp⟩

/-- The scan is in octet `pos`, its digits `cur` read (reversed), `rest` to come. -/
def scanOk (cur rest : GoString) (pos : Nat) : Prop :=
  (Net.splitBy 46 rest cur).length + pos = 4 ∧ ∀ p ∈ Net.splitBy 46 rest cur, ipv4Octet p

theorem scanOk_of_host {s : GoString} (h : ipv4Host s) : scanOk [] s 0 := by
  unfold ipv4Host at h
  unfold scanOk
  split at h
  · rename_i x1 x2 x3 x4 hs
    rw [hs]
    refine ⟨rfl, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro p hp
    rcases hp with hp | hp | hp | hp <;> rw [hp]
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  · exact h.elim

theorem scan_digit {cur rest : GoString} {c : w8} {pos v : Nat} (h : scanOk cur (c :: rest) pos)
    (hc : c.toNat ≠ 46) (hv : Net.digitsVal cur.reverse 0 = some v) :
    Net.isDigit c = true ∧ v * 10 + (c.toNat - 48) ≤ 255 ∧ ¬ (cur.length = 1 ∧ v = 0) ∧
      scanOk (c :: cur) rest pos ∧
      Net.digitsVal (c :: cur).reverse 0 = some (v * 10 + (c.toNat - 48)) := by
  unfold scanOk at h
  simp only [Net.splitBy] at h
  rw [ite_eq_right (show ¬ c.toNat = (46 : w8).toNat from hc)] at h
  obtain ⟨x, ps, hx⟩ := splitBy_head 46 rest (c :: cur)
  have ho := h.2 (cur.reverse ++ c :: x) (by rw [hx]; simp)
  obtain ⟨h1, h2, h3⟩ := octet_next ho hv
  refine ⟨h1, h2, by simpa using h3, h, ?_⟩
  rw [List.reverse_cons, digitsVal_append, hv]
  simp only [Option.bind_some, Net.digitsVal, h1, if_true]

theorem octet_nil : ¬ ipv4Octet [] := by decide

theorem scan_dot {cur rest : GoString} {c : w8} {pos : Nat} (h : scanOk cur (c :: rest) pos)
    (hc : c.toNat = 46) : cur ≠ [] ∧ rest ≠ [] ∧ pos < 3 ∧ scanOk [] rest (pos + 1) := by
  unfold scanOk at h ⊢
  simp only [Net.splitBy] at h
  rw [ite_eq_left (show c.toNat = (46 : w8).toNat from hc)] at h
  obtain ⟨h1, h2⟩ := h
  rw [List.length_cons] at h1
  have hne := List.length_pos_iff.2 (splitBy_ne_nil 46 rest [])
  refine ⟨?_, ?_, by omega, by omega, fun p hp => h2 p (List.mem_cons_of_mem _ hp)⟩
  · rintro rfl
    exact octet_nil (h2 [] (by simp))
  · rintro rfl
    exact octet_nil (h2 [] (by simp [Net.splitBy]))

theorem scan_end {cur : GoString} {pos : Nat} (h : scanOk cur [] pos) : pos = 3 := by
  have := h.1
  simp only [Net.splitBy, List.length_cons, List.length_nil] at this
  omega

end net.netip
end Perennial
