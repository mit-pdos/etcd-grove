/- Lean-first (no Rocq counterpart).

# The stm workload of `examples/etcd/dist/client`, purely (#102 item 13, 2026-12-24)

The accounts are the keys `st/0` .. `st/3` (`stmKeyOf`); `stmBal v` is the balance the value `v` says (`stmBalance`'s
answer: `100` for `""`, the number `v` writes if it is between 0 and 400, else none). `StmOk s`: the key-values `s` of the
prefix are accounts, each with a balance, and the balances, `100` for each account absent, total 400. `stmPuts s`: the
puts the accounts have taken, the total of their versions (no account is ever deleted).

`StmXfer i j st`: the STM attempt `st` moves a part `x` of account `i`'s balance to account `j`. A committed attempt
keeps `StmOk`, and adds to `stmPuts` the keys it wrote (`StmXferLaw`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvSTM
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Perennial.Proof.internal.strconv.FormatBasics
public import Perennial.Proof.internal.strconv.AtoiBasics
public import Proof.strconv.FormatIntDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open concurrency internal.strconv

section pure
variable [GooseExts]

/-- The stm workload's prefix (`stmPrefix`). -/
abbrev stmPfx : GoString := go!"st/"

/-- Account `i`'s key (`stmKey(i)`). -/
def stmKeyOf (i : Nat) : GoString := stmPfx ++ fmtInt (W64 (i : Int)) (W64 10)

/-- The balance the value `v` says (`stmBalance(v)`, `none` for an error). -/
def stmBal (v : GoString) : Option Int :=
  if v = [] then some 100
  else match parseInt v 10 0 with
    | .ok n => if 0 ≤ n ∧ n ≤ 400 then some n else none
    | _ => none

theorem stmBal_range {v : GoString} {n : Int} (h : stmBal v = some n) : 0 ≤ n ∧ n ≤ 400 := by
  unfold stmBal at h
  split at h
  · cases h; decide
  · split at h
    · split at h
      · rename_i hr; cases h; exact hr
      · cases h
    · cases h

/-- The accounts' total: the balances present, and 100 for each account absent. -/
def stmTotal (s : List EtcdKv) : Int :=
  (s.map fun v => (stmBal v.value).getD 0).sum + 100 * (4 - (s.length : Int))

/-- The puts the accounts have taken: their versions' total. -/
def stmPuts (s : List EtcdKv) : Nat := (s.map fun v => uint.nat v.version).sum

/-- **The key-values of the prefix `st/` are the accounts'** (see the file header). -/
def StmOk (s : List EtcdKv) : Prop :=
  (s.map EtcdKv.key).Pairwise go.GoStringLt ∧ (∀ v ∈ s, ∃ i < 4, v.key = stmKeyOf i) ∧
    (∀ v ∈ s, (stmBal v.value).isSome) ∧ stmTotal s = 400

theorem stmOk_nil : StmOk [] := ⟨by simp, by simp, by simp, by decide⟩

/-- **The attempt `st` moves a part `x` of account `i`'s balance to account `j`** (`stmTransfer`'s function, when it
returns `nil`): what it wrote, from the balances it read. To the account itself: its own balance. -/
def StmXfer (i j : Nat) (st : STMSt) : Prop :=
  i < 4 ∧ j < 4 ∧ ∃ (ei : ReadM) (a x : Int), st.reads !! stmKeyOf i = some ei ∧ stmBal ei.value = some a ∧
    0 ≤ x ∧ x ≤ a ∧
    if i = j then st.writes = GMap.insert (stmKeyOf i) (.put (fmtInt (W64 a) (W64 10)) (W64 0)) ∅
    else ∃ (ej : ReadM) (b : Int), st.reads !! stmKeyOf j = some ej ∧ stmBal ej.value = some b ∧
      st.writes = GMap.insert (stmKeyOf j) (.put (fmtInt (W64 (b + x)) (W64 10)) (W64 0))
        (GMap.insert (stmKeyOf i) (.put (fmtInt (W64 (a - x)) (W64 10)) (W64 0)) ∅)

/-- The keys a transfer from account `i` to account `j` writes. -/
def stmXferPuts (i j : Nat) : Nat := if i = j then 1 else 2

/-- **A committed transfer keeps the accounts, and adds to the puts the keys it wrote** (the versions far from
wrapping). -/
def StmXferLaw : Prop :=
  ∀ (i j : Nat) (lvl lo R : w64) (st : STMSt) (s s' : List EtcdKv) (ops : List TxnOp), lvl ≠ isoRC →
    StmXfer i j st → STMCommitted stmPfx lvl lo st R s s' ops → StmOk s → stmPuts s + 2 < 2 ^ 63 →
    StmOk s' ∧ stmPuts s' = stmPuts s + stmXferPuts i j

/-! ## The keys -/

theorem stmKeyOf_pfx (i : Nat) : stmPfx <+: stmKeyOf i := List.prefix_append _ _

theorem stmKeyOf_length (i : Nat) : (stmKeyOf i).length ≤ 69 := by
  have := fmtInt_length_le (W64 (i : Int)) (W64 10)
  unfold stmKeyOf
  rw [List.length_append]
  have : (stmPfx : GoString).length = 3 := rfl
  omega

theorem stmKeyOf_inj {i j : Nat} (hi : i < 4) (hj : j < 4) (h : stmKeyOf i = stmKeyOf j) : i = j := by
  have h1 := List.append_cancel_left h
  have h2 := parseInt_fmtInt10 (W64 (i : Int))
  rw [h1, parseInt_fmtInt10] at h2
  injection h2 with h3
  word

/-- The balance written is the balance read back. -/
theorem stmBal_fmt {n : Int} (h : 0 ≤ n ∧ n ≤ 400) : stmBal (fmtInt (W64 n) (W64 10)) = some n := by
  have hne : fmtInt (W64 n) (W64 10) ≠ [] := by
    intro h0
    have := parseInt_fmtInt10_0 (W64 n)
    rw [h0] at this
    cases this
  have hs : sint.Z (W64 n) = n := by word
  unfold stmBal
  rw [if_neg hne, parseInt_fmtInt10_0, hs]
  simp [h]

/-! ## What the audit adds up -/

/-- A prefix of the accounts: balances below 1600, versions within the puts. -/
theorem stmBal_sum_take (s : List EtcdKv) (n : Nat) :
    0 ≤ ((s.take n).map fun v => (stmBal v.value).getD 0).sum ∧
      ((s.take n).map fun v => (stmBal v.value).getD 0).sum ≤ 400 * (n : Int) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    cases s with
    | nil => simp; omega
    | cons v s =>
      have h1 := ih s
      have h2 : 0 ≤ (stmBal v.value).getD 0 ∧ (stmBal v.value).getD 0 ≤ 400 := by
        cases hb : stmBal v.value with
        | none => simp
        | some m => simpa using stmBal_range hb
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      omega

theorem stmPuts_take_le (s : List EtcdKv) (n : Nat) : stmPuts (s.take n) ≤ stmPuts s := by
  unfold stmPuts
  conv => rhs; rw [← List.take_append_drop n s]
  rw [List.map_append, List.sum_append]
  omega

/-- There are four accounts. -/
theorem stmOk_length {s : List EtcdKv} (h : StmOk s) : s.length ≤ 4 := by
  have hn : (s.map EtcdKv.key).Nodup := by
    refine List.nodup_iff_pairwise_ne.2 (h.1.imp ?_)
    intro a b hlt he
    subst he
    exact go.goStringLt_irrefl _ hlt
  have hs : ∀ k ∈ s.map EtcdKv.key, k ∈ (List.range 4).map stmKeyOf := by
    intro k hk
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hk
    obtain ⟨i, hi, he⟩ := h.2.1 v hv
    exact List.mem_map.2 ⟨i, List.mem_range.2 hi, he.symm⟩
  simpa using List.Nodup.length_le_of_subset hn hs

end pure

/-! ## The write is one -/

/-- A transfer's commit writes. -/
theorem stmXfer_wrote [GooseExts] {i j : Nat} {st : STMSt} (h : StmXfer i j st) {ops : List TxnOp}
    (ho : WriteOpsOk st.writes ops) (R : w64) (s : List EtcdKv) : txnWrote (runOps R s ops).2 = true := by
  have hw : ∃ v l, st.writes !! stmKeyOf j = some (.put v l) := by
    obtain ⟨-, -, ei, a, x, -, -, -, -, h⟩ := h
    split at h
    · rename_i he; subst he; rw [h]; exact ⟨_, _, GMap.lookup_insert ..⟩
    · obtain ⟨ej, b, -, -, h⟩ := h; rw [h]; exact ⟨_, _, GMap.lookup_insert ..⟩
  obtain ⟨v, l, hw⟩ := hw
  obtain ⟨ks, hks, rfl⟩ := ho
  have hm : TxnOp.put (stmKeyOf j) v l ∈ ks.filterMap (fun k => (st.writes !! k).map (WriteM.op k)) :=
    List.mem_filterMap.2 ⟨stmKeyOf j, (hks.2 _).2 (by rw [hw]; rfl), by rw [hw]; rfl⟩
  generalize ks.filterMap (fun k => (st.writes !! k).map (WriteM.op k)) = ops at hm
  induction ops generalizing s with
  | nil => simp at hm
  | cons op ops ih =>
    simp only [runOps, txnWrote, List.any_cons, Bool.or_eq_true] at ih ⊢
    rcases List.mem_cons.1 hm with rfl | hm
    · left; simp [applyTxnOp, TxnOpResult.wrote]
    · right; exact ih _ hm

end etcd_dist_client
end EtcdGrove
end Perennial

end
