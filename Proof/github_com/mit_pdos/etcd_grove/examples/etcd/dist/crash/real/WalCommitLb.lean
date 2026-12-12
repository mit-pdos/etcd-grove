/- Lean-first (no Rocq counterpart).

**A persistent lower bound on the WAL's durable commit** (I-W developer state; raftcrash, 2026-12-11, for kveq's
joint slice `WDOk`, coordinator-approved): `walCommitLb h c`, the WAL `h` has synced a prefix of its history whose read
has commit at least `c`. Derived from what the WAL already keeps, no new ghost: a lower bound of the history's prefixes
(`monoListLbOwn h.γh`, the authority is in the sealed `walHistH`, `WalRecsH.lean`) and the synced mark
(`walSyncedLb`). Minted from the history (`walCommitLb_mint`), or from a prefix lower bound (`walCommitLb_of_lb`,
D14: the snapshot batch's `Sync`, ledger 2026-12-12): live once the `Ready` carrying a commit is synced
(`<-apply.notifyc`, before a received image's rename), and at boot from the opened WAL, which is synced to its length.
`walCommitLb_hist` reads it back against the history's authority: the history's synced prefix reads a commit at least
`c`. It unfolds the sealed `walHistH` (`import all`; the storage package has no API list) and states nothing about it
but its body.

Defs tier: one definition, two lemmas. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecsH
import all Proof.go_etcd_io.etcd.server.v3.storage.WalRecsH

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode

section commitLb
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The WAL `h` has synced a prefix whose read has commit at least `c`** (see the module's docstring). -/
def walCommitLb (h : WalH GF) (c : Nat) : IProp GF :=
  letI := h.W
  iprop(∃ (Hr : List (WalOpG WalEnt)) (n : Nat), monoListLbOwn h.γh Hr ∗ WalFs.walSyncedLb h.dir h.γ.inc n ∗
    ⌜n ≤ Hr.length ∧ ∃ σ : StorContents, walRead ((walSrvHist Hr).take n) = some σ ∧ c ≤ σ.commit⌝)

instance walCommitLb_persistent (h : WalH GF) (c : Nat) : Persistent (walCommitLb h c) := by
  letI := h.W
  unfold walCommitLb; infer_instance

/-- **Minting**: at a synced mark `n` of the history `Hs`, the commit its synced prefix reads is a lower bound. -/
theorem walCommitLb_mint (h : WalH GF) (Hs : WalHist) (n : Nat) (σ : StorContents) (hn : n ≤ Hs.length)
    (hσ : walRead (Hs.take n) = some σ) :
    walHistH h Hs true ∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc n) ⊢
      walHistH h Hs true ∗ walCommitLb h σ.commit := by
  letI := h.W
  iintro ⟨HH, #Hs⟩
  unfold walHistH
  icases HH with ⟨%d, Hd, Ha, #Hn, %hd⟩
  ihave #Hlb := monoListLbOwn_get h.γh 1 d.H $$ Ha
  have hlen : n ≤ d.H.length := by rw [← walSrvHist_length, hd.2.2.2.1]; exact hn
  isplitl [Hd Ha]
  · iexists d
    iframe Hd Ha Hn
    ipureintro; exact hd
  · unfold walCommitLb
    iexists d.H, n
    iframe Hlb Hs
    ipureintro
    exact ⟨hlen, σ, by rw [hd.2.2.2.1]; exact hσ, Nat.le_refl _⟩

/-- **Reading the bound back**: against the history's authority, the bound's synced prefix is a prefix of the history,
so the history read at that mark has commit at least `c`. -/
theorem walCommitLb_hist (h : WalH GF) (Hs : WalHist) (c : Nat) :
    walHistH h Hs true ∗ walCommitLb h c ⊢
      walHistH h Hs true ∗ (letI := h.W; iprop(∃ n : Nat, WalFs.walSyncedLb h.dir h.γ.inc n ∗
        ⌜n ≤ Hs.length ∧ ∃ σ : StorContents, walRead (Hs.take n) = some σ ∧ c ≤ σ.commit⌝)) := by
  letI := h.W
  iintro ⟨HH, #Hc⟩
  unfold walHistH walCommitLb
  icases HH with ⟨%d, Hd, Ha, #Hn, %hd⟩
  icases Hc with ⟨%Hr, %n, #Hlb, #Hs, %hn, %σ, %hσ, %hc⟩
  ihave %hp0 := mono_list_auth_lb_valid h.γh 1 d.H Hr $$ Ha Hlb
  have hp := hp0.2
  isplitl [Hd Ha]
  · iexists d
    iframe Hd Ha Hn
    ipureintro; exact hd
  · iexists n
    iframe Hs
    ipureintro
    have hlen : Hr.length ≤ d.H.length := hp.length_le
    refine ⟨by rw [← hd.2.2.2.1, walSrvHist_length]; omega, σ, ?_, hc⟩
    rw [← hd.2.2.2.1]
    have e : (walSrvHist d.H).take n = (walSrvHist Hr).take n := by
      rw [← walSrvHist_take hp, List.take_take, Nat.min_eq_left hn]
    rw [e]; exact hσ

/-- **Weakening** the bound. -/
theorem walCommitLb_le (h : WalH GF) {c c' : Nat} (hc : c' ≤ c) : walCommitLb h c ⊢ walCommitLb h c' := by
  letI := h.W
  unfold walCommitLb
  iintro ⟨%Hr, %n, #Hl, #Hs, %hn, %σ, %hσ, %hcσ⟩
  iexists Hr, n
  iframe Hl Hs
  ipureintro
  exact ⟨hn, σ, hσ, Nat.le_trans hc hcσ⟩

/-- (D14, ledger 2026-12-12) **Minting from a prefix lower bound**: a non-empty prefix `Hp` of the history
(`walHistLb`), synced to its length, reading `σ`: its commit is a lower bound. No authority needed (what the raft
loop holds after a `Save`'s commit and the `Sync` that follows it). -/
theorem walCommitLb_of_lb (h : WalH GF) (Hp : WalHist) (σ : StorContents) (hne : Hp ≠ [])
    (hσ : walRead Hp = some σ) :
    walHistLb h Hp ∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc Hp.length) ⊢ walCommitLb h σ.commit := by
  letI := h.W
  unfold walHistLb walCommitLb
  iintro ⟨(%h0 | ⟨%H0, #Hl, %hp⟩), #Hs⟩
  · exact absurd h0 hne
  iexists H0, Hp.length
  iframe Hl Hs
  ipureintro
  have hlen : Hp.length ≤ H0.length := by
    have := hp.length_le; rw [walSrvHist_length] at this; exact this
  refine ⟨hlen, σ, ?_, Nat.le_refl _⟩
  rw [← List.prefix_iff_eq_take.mp hp]; exact hσ

end commitLb

end Skel
end etcd_dist
end EtcdGrove
end Perennial
