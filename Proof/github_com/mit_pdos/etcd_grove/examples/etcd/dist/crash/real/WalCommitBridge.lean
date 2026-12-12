/- Lean-first (no Rocq counterpart).

**From the WAL's commit lower bound to K1's `walDurCommitGe`, the pure part** (raftcrash, 2026-12-11; for kveq's
joint slice `WDOk`, coordinator-approved): the reads of a WAL's history have monotone commits along its prefixes
(`walRead_commit_mono`: a read's hard state is the history's last saved one, `walReadCut_hs`, and the saved commits
never decrease, `walCommitMono_take_le`), so a prefix `n` reading a commit at least `c` bounds every read from `n` on
(`walDurCommitGe_of_read`, at any sync mark at least `n`, given that those reads are defined). `walCommitLb_hist`
(`WalCommitLb.lean`) gives the prefix; the store gives the sync mark and the reads' definedness.

Defs tier: pure lemmas. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashPure
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalReads
public import Proof.go_etcd_io.etcd.server.v3.storage.WalHistLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Maps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Model.WalDurCommit
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Model.Slices

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (WalMeta walReadsOf walAbsOfHist walReadsOf_getElem?_count walNz_take_mono walNz walNz_prefix walRead_walNz walRead_nil_fresh)

section bridge
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]

/-- A read's hard state is the history's last saved one. -/
theorem walRead_hs_eq {I : WalHist} {σ : StorContents} (h : walRead I = some σ) : σ.hs = walLastHS I :=
  walReadCut_hs (k := 0) (by rw [walReadCut_zero]; exact h)

/-- **The reads' commits are monotone along the history's prefixes** (`walCommitMono`). -/
theorem walRead_commit_mono {Hs : WalHist} (hm : walCommitMono Hs) {n k : Nat} (hnk : n ≤ k) (hk : k ≤ Hs.length)
    {σ σ' : StorContents} (h1 : walRead (Hs.take n) = some σ) (h2 : walRead (Hs.take k) = some σ') :
    σ.commit ≤ σ'.commit := by
  have e1 := walRead_hs_eq h1
  have e2 := walRead_hs_eq h2
  unfold StorContents.commit
  rw [e1, e2]
  have := walCommitMono_take_le (walCommitMono_take hm k) (j := n) (by simp only [List.length_take]; omega)
  rwa [List.take_take, Nat.min_eq_left hnk] at this

/-- **A prefix's read bounds the durable commit** (K1's `walDurCommitGe` at the WAL's abstract state through `walOf`):
a prefix `n` at most the sync mark `m` reading a commit at least `c` bounds every read the state constrains, those
from `m` on, when the reads from `n` on are defined. -/
theorem walDurCommitGe_of_read (md : WalMeta) {Hs : WalHist} (hm : walCommitMono Hs) {m n c : Nat}
    (hnm : n ≤ m) (hn : n ≤ Hs.length) {σ : StorContents} (hσ : walRead (Hs.take n) = some σ) (hc : c ≤ σ.commit)
    (hdef : ∀ k, n ≤ k → k ≤ Hs.length → (walRead (Hs.take k)).isSome) :
    Skel.Model.walDurCommitGe (walOf (walAbsOfHist md Hs m)) c := by
  intro md' H m' e i hi hmi
  simp only [walAbsOfHist, walOf_made] at e
  cases e
  have hi' : i < (walReadsOf Hs).length := by simpa using hi
  obtain ⟨k, -, hk2, hcnt, hkτ⟩ := walReadsOf_getElem?_count (List.getElem?_eq_getElem hi')
  -- the read `k` constrains is the read at `max n k`: below `n` no prefix writes past `k`'s records
  have hkn : walRead (Hs.take (max n k)) = walRead (Hs.take k) := by
    rcases Nat.le_total n k with h | h
    · rw [Nat.max_eq_right h]
    · rw [Nat.max_eq_left h]
      have h1 := walNz_take_mono Hs h
      have h2 := walNz_take_mono Hs hnm
      have hp : Hs.take k <+: Hs.take n := by
        rw [show Hs.take k = (Hs.take n).take k by rw [List.take_take, Nat.min_eq_left h]]
        exact List.take_prefix _ _
      have heq : walNz (Hs.take k) = walNz (Hs.take n) :=
        (walNz_prefix hp).eq_of_length (by first | omega | (simp only [List.length_map] at hmi ⊢; omega))
      rw [← walRead_walNz, ← heq, walRead_walNz]
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (hdef (max n k) (Nat.le_max_left _ _) (Nat.max_le.2 ⟨hn, hk2⟩))
  have hget : ((walReadsOf Hs).map rsOf)[i]'hi = rsOf τ := by
    rw [List.getElem_map]
    congr 1
    rw [← hkn, hτ] at hkτ
    exact hkτ.symm
  rw [hget]
  show c ≤ τ.commit
  exact Nat.le_trans hc (walRead_commit_mono hm (Nat.le_max_left _ _) (Nat.max_le.2 ⟨hn, hk2⟩) hσ hτ)

/-- (I-W; G5, ledger 5a7264a25f) **The keep's commit bound is K1's durable-commit bound**: a bound `c` of the history
at its synced mark `n` (`CommitBndK`; the reads defined from `n` on, the saved commits monotone) bounds every crash's
commit (`walDurCommitGe`) for any `j ≤ c`, and a positive one puts a written record below the mark
(`walSyncedPos`: the fresh read's commit is 0). -/
theorem walDurCommitGe_of_bnd (md : WalMeta) {Hs : WalHist} {n c j : Nat} (hb : CommitBndK Hs n c)
    (hm : walCommitMono Hs) (hn : n ≤ Hs.length)
    (hdef : ∀ k, n ≤ k → k ≤ Hs.length → ∃ σ, walRead (Hs.take k) = some σ) (hj : j ≤ c) :
    Skel.Model.walDurCommitGe (walOf (walAbsOfHist md Hs n)) j ∧
      (0 < j → Skel.Model.walSyncedPos (walOf (walAbsOfHist md Hs n))) := by
  rcases hb with rfl | ⟨σ, hσ, hc⟩
  · have hj0 : j = 0 := by omega
    subst hj0
    exact ⟨fun _ _ _ _ _ _ _ => Nat.zero_le _, fun h => absurd h (Nat.lt_irrefl 0)⟩
  refine ⟨walDurCommitGe_of_read md hm (Nat.le_refl n) hn hσ (Nat.le_trans hj hc)
    (fun k h1 h2 => let ⟨σ', h'⟩ := hdef k h1 h2; by rw [h']; rfl), fun hj0 => ?_⟩
  refine ⟨md, (walReadsOf Hs).map rsOf, (walNz (Hs.take n)).length, rfl, ?_⟩
  rcases hz : walNz (Hs.take n) with _ | ⟨o, t⟩
  · exfalso
    have e : walRead (Hs.take n) = walRead [] := by rw [← walRead_walNz, hz]
    rw [hσ, walRead_nil_fresh] at e
    cases e
    have : EtcdGrove.walFresh.commit = 0 := rfl
    omega
  · simp

end bridge

end Skel
end etcd_dist
end EtcdGrove
end Perennial
