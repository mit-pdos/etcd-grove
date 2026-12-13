/- Lean-first (no Rocq counterpart).

**G2, option B: the first ordinary `Save`'s prefix lemma** (ledger W45 Addendum 11; #92 7672450562, codex-1's decision
"B for the fixed founders"; I-W). A founder's WAL history is written by its raft loop, whose first `Ready` carries the
boot batch committed (`raft/bootstrap.go:52-79`) and is saved before anything is sent (`etcdserver/raft.go:184-341`);
the received-snapshot record that made the snapshot-only cut (`nonissues/etcd-first-ready-snapshot-only-wal-restarts-
empty.md`) needs a `Ready` with a snapshot while the member still holds its initial durable raft state, which codex-1
excludes on reachable histories. This module is the WAL side of that exclusion:

* **The history predicate** (`walBootFirst b Hs`, the interface codex-1's exclusion feeds): the first operation of the
  history that writes a record (`Robust.walWrites`) is a `Save` whose hard state commits at least `b` (the boot batch's
  length, `Cluster.bootLen` at a founder). Stated over the history alone (no raft or cluster vocabulary), so that it can
  move below the raft durability invariant's history row unchanged.
* **Its maintenance**: `walBootFirst_nil` (`Create`'s history), `walBootFirst_take` (a crash's prefix),
  `walBootFirst_snoc` (an append: the one obligation is at a history that wrote nothing, where the new operation writes
  nothing or is that `Save`), `walBootFirst_snoc_written`/`walBootFirst_append_written` (**monotonic preservation**: once
  a record is written, every later operation keeps it, with no obligation).
* **The prefix lemma** (`walBootFirst_lastCommit`, `walBootFirst_floor`): with the saved commits monotone
  (`walCommitMono`, the durability invariant's `HistOkK0` row, also passed by `rnDurK_crash.law`'s callback), every
  prefix that holds a write reads a commit at least `b`. No `walFresh` disjunct: a prefix whose only write is a snapshot
  record violates `walBootFirst`. The blank/torn cut (no write) is untouched: it reads commit 0 and is not constrained.

Defs tier: a definition and pure lemmas. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalCommitBridge

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalG2Prefix

open go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (walNz walWrites walNz_nil walNz_append)

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- **The first write is the boot `Save`** (I-W; G2 option B, #92 7672450562): the first operation of the WAL history
`Hs` that writes a record (`walWrites`) is a `Save` (`wal.go:1489-1549`) whose hard state's commit is at least `b`. At a
founder `b` is `Cluster.bootLen`: its first `Ready` commits the boot batch (`raft/bootstrap.go:52-79`), and no snapshot
record precedes it on a reachable history (codex-1's exclusion: no received-snapshot `Ready` while the member holds its
initial durable raft state, before `SaveSnap`, `etcdserver/raft.go:255-264`). A history that wrote nothing satisfies it
vacuously. -/
def walBootFirst (b : Nat) (Hs : WalHist) : Prop :=
  ∀ k (hk : k < Hs.length), walNz (Hs.take k) = [] → walWrites Hs[k] = true →
    ∃ h es, Hs[k] = WalOpG.save h es ∧ b ≤ uint.nat h.Commit'

/-- `Create`'s history (no operation). -/
theorem walBootFirst_nil (b : Nat) : walBootFirst b [] := by
  intro k hk
  simp at hk

/-- **A crash's prefix keeps it.** -/
theorem walBootFirst_take {b : Nat} {Hs : WalHist} (hb : walBootFirst b Hs) (j : Nat) :
    walBootFirst b (Hs.take j) := by
  intro k hk hz hw
  have hkj : k < j := by simp only [List.length_take] at hk; omega
  have hkl : k < Hs.length := by simp only [List.length_take] at hk; omega
  have e : (Hs.take j).take k = Hs.take k := by rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hkj)]
  rw [e] at hz
  rw [List.getElem_take] at hw ⊢
  exact hb k hkl hz hw

/-- A singleton's writes. -/
theorem walNz_single (o : WalOp) : walNz [o] = if walWrites o then [o] else [] := by
  unfold walNz; rw [List.filter_cons, List.filter_nil]

/-- **An append keeps it** (the one obligation: at a history that wrote nothing, the new operation writes nothing or
is a `Save` committing at least `b`). -/
theorem walBootFirst_snoc {b : Nat} {Hs : WalHist} {o : WalOp} (hb : walBootFirst b Hs)
    (ho : walNz Hs = [] → walWrites o = true → ∃ h es, o = WalOpG.save h es ∧ b ≤ uint.nat h.Commit') :
    walBootFirst b (Hs ++ [o]) := by
  intro k hk hz hw
  simp only [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_or_ge k Hs.length with hkl | hkl
  · rw [List.take_append_of_le_length (Nat.le_of_lt hkl)] at hz
    rw [List.getElem_append_left hkl] at hw ⊢
    exact hb k hkl hz hw
  · have hk' : k = Hs.length := by omega
    subst hk'
    rw [List.take_left] at hz
    rw [List.getElem_concat_length rfl] at hw ⊢
    exact ho hz hw

/-- **Monotonic preservation under later writes**: once the history holds a write, any operation appended keeps it. -/
theorem walBootFirst_snoc_written {b : Nat} {Hs : WalHist} (hb : walBootFirst b Hs) (hne : walNz Hs ≠ [])
    (o : WalOp) : walBootFirst b (Hs ++ [o]) :=
  walBootFirst_snoc hb fun hz => absurd hz hne

/-- **… and any operations appended.** -/
theorem walBootFirst_append_written {b : Nat} {Hs : WalHist} (hb : walBootFirst b Hs) (hne : walNz Hs ≠ [])
    (U : WalHist) : walBootFirst b (Hs ++ U) := by
  induction U generalizing Hs with
  | nil => rw [List.append_nil]; exact hb
  | cons o U ih =>
    rw [show Hs ++ o :: U = (Hs ++ [o]) ++ U by simp]
    refine ih (walBootFirst_snoc_written hb hne o) ?_
    rw [walNz_append]
    intro h
    exact hne (List.append_eq_nil_iff.1 h).1

/-- An operation that writes nothing keeps it. -/
theorem walBootFirst_snoc_nowrite {b : Nat} {Hs : WalHist} {o : WalOp} (hb : walBootFirst b Hs)
    (ho : walWrites o = false) : walBootFirst b (Hs ++ [o]) :=
  walBootFirst_snoc hb fun _ hw => by rw [ho] at hw; cases hw

/-- **The first ordinary `Save`'s prefix lemma, at the last saved hard state**: with the saved commits monotone, every
prefix of the history that holds a write has its last saved commit at least `b`. -/
theorem walBootFirst_lastCommit {b : Nat} {Hs : WalHist} (hb : walBootFirst b Hs) (hm : walCommitMono Hs) :
    ∀ j, j ≤ Hs.length → walNz (Hs.take j) ≠ [] → b ≤ uint.nat (walLastHS (Hs.take j)).Commit' := by
  intro j
  induction j with
  | zero =>
    intro _ hne
    exact absurd (by rw [List.take_zero]; exact walNz_nil) hne
  | succ k ih =>
    intro hk hne
    have hkl : k < Hs.length := by omega
    by_cases h0 : walNz (Hs.take k) = []
    · -- the operation at `k` is the history's first write
      have hw : walWrites Hs[k] = true := by
        cases hw : walWrites Hs[k]
        · exfalso
          apply hne
          rw [List.take_succ_eq_append_getElem hkl, walNz_append, h0, walNz_single, hw]
          simp
        · rfl
      obtain ⟨h, es, he, hle⟩ := hb k hkl h0 hw
      rw [List.take_succ_eq_append_getElem hkl, he, walLastHS_snoc_saveP]
      by_cases hz : h.Term' = W64 0 ∧ h.Vote' = W64 0 ∧ h.Commit' = W64 0
      · have h00 : uint.nat h.Commit' = 0 := by rw [hz.2.2]; rfl
        omega
      · rw [phsNext_ne _ _ hz]
        exact hle
    · exact Nat.le_trans (ih (by omega) h0) (walCommitMono_take_succ hm hkl)

/-- **The first ordinary `Save`'s prefix lemma** (G2 option B; restores `WalP1Gate.P1Iface.floor`'s statement before
W45 Addendum 6): with the saved commits monotone, every prefix of the history that holds a write reads (`walRead`) a
commit at least `b`. -/
theorem walBootFirst_floor {b : Nat} {Hs : WalHist} (hb : walBootFirst b Hs) (hm : walCommitMono Hs)
    {j : Nat} (hj : j ≤ Hs.length) (hne : walNz (Hs.take j) ≠ []) {σ : StorContents}
    (hσ : walRead (Hs.take j) = some σ) : b ≤ σ.commit := by
  unfold StorContents.commit
  rw [walRead_hs_eq hσ]
  exact walBootFirst_lastCommit hb hm j hj hne

/-- **The prefix lemma at a whole history** (a crash's cut `H = Hs.take j`, as `rnDurK_crash.law`'s callback sees it,
with `walCommitMono H`): if `H` holds a write, its read commits at least `b`. -/
theorem walBootFirst_floor_cut {b : Nat} {H : WalHist} (hb : walBootFirst b H) (hm : walCommitMono H)
    (hne : walNz H ≠ []) {σ : StorContents} (hσ : walRead H = some σ) : b ≤ σ.commit := by
  have e : H.take H.length = H := List.take_of_length_le (Nat.le_refl _)
  exact walBootFirst_floor hb hm (j := H.length) (Nat.le_refl _) (by rw [e]; exact hne) (by rw [e]; exact hσ)

end pure

end WalG2Prefix
end Skel
end etcd_dist
end EtcdGrove
end Perennial
