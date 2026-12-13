/- Lean-first (no Rocq counterpart).

# The WAL's crash with whole operations (etcd-dist D6, task T5; P6's `walImgS`)

`walInv_crash` (`Crash.lean`) hands the crash obligation the crash view `walCrashWal W W'`. Since P8
(2026-11-25) its relation is `walStCrashS s s'` (`CrashPure.lean`): the abstract disk's `walCrash` of each
WAL (`GooseLang/Ext/AbsDisk/Impl.lean`, whose image `walImg` still allows a torn `Save`: the first `k`
entries of operation `j`, its state record lost) **and** the narrower image the WAL's invariant proves
since the torn-`Save` fix: the prefix `H.take j` (`walImgS`, `WalNorm.lean`; `crashTo_start` returns it
beside `walCrash`). A restart reads such an image as the prefix's `walRead` (the trailing entry records
are dropped by `ReadAll`), which is what the server's crash law needs (`notes/etcd-dist-d6.md` §3, T2's
`rnDurK_crash.law`), and which a torn image does not give: `walRead` would apply its entries.

This module has the keep lemma that exposes it (`walDiskAt_crash_keepS`: the WAL's new state an image
`walImgS` of the old history at the synced mark). No trusted text: `walImg`/`walCrash` stay the
vocabulary of the trusted extension; the `_keep` lemmas of `Crash.lean` still give `walImg`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Crash

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc

section pure
variable [GooseExts]

/-- A whole-operation image at a mark is one at any lower mark. -/
theorem walImgS_mono {E : Type} {H I : List (WalOpG E)} {n n' : Nat} (hn : n ≤ n')
    (h : walImgS H n' I) : walImgS H n I := by
  obtain ⟨j, h1, h2, h3⟩ := h
  exact ⟨j, Nat.le_trans hn h1, h2, h3⟩

end pure

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF]

variable (W W' : WalGS GF)

/-- **A named WAL across the crash, with whole operations** (`walDiskAt_crash_keep`, with
the crash's whole-operation image): its new state is the old one with the history a prefix `walImgS` at the synced mark
`n`, its name kept in the new generation, and the whole new history synced there (the new generation's marks are
raised, `raiseM`: B4-R gap 3(b), 2026-12-05; `n` is below, `walImgS`). -/
theorem walDiskAt_crash_keepS (dir : GoString) (i : Nat) (d : WalDur) (n : Nat) :
    ⊢@{IProp GF} walCrashWal W W' -∗
      walDiskAtI (W := W) dir i d -∗ walSyncedLb (W := W) dir i n -∗ walNamed (W := W) dir i -∗
      walDiskAtI (W := W) dir i d ∗ ∃ (I : List (WalOpG WalEnt)) (k : Nat),
        ⌜walImgS d.H n I ∧ k ≤ min d.pur I.length⌝ ∗
        walDiskAtI (W := W') dir 0 { d with H := I, cut := k, unl := min d.unl I.length, pur := min d.pur I.length } ∗
        walSyncedLb (W := W') dir 0 I.length ∗ walNamed (W := W') dir 0 := by
  unfold walCrashWal walDiskAtI walDirIsI walSyncedLb walNamed
  iintro ⟨%s, %s', %hcS, HG, HM', HI', #Hp', -⟩ ⟨%M, %Iv, HM, HI, %HMd, %hi⟩ ⟨%p, %Ip, Hp, %Hdp⟩
    ⟨%q, %Iq, Hq, %Hdq⟩
  subst hi
  icases walOwn_agree (W := W) s M $$ HG HM with %HMs
  icases walGhost_inc (W := W) s Iv $$ HG HI with ⟨HG, HI⟩
  obtain ⟨dr, hdr, hle⟩ := walDiskAt_crash_real HMd HMs
  icases walPastI_ghost_le (W := W) s Iv (p, Ip) $$ HG Hp with %Hlp
  icases walPastI_ghost_le (W := W) s Iv (q, Iq) $$ HG Hq with %Hlq
  obtain ⟨he1, dp, hdp, hnp⟩ := Hdp.cur (p := (p, Ip)) Hlp
  obtain ⟨he2, dq, hdq, hnq⟩ := Hdq.cur (p := (q, Iq)) Hlq
  obtain ⟨d1, h1, hm1, -, -⟩ := Hlp.2.2.2 dir dp hdp he1.symm
  obtain ⟨d2, h2, -, -, hn2⟩ := Hlq.2.2.2 dir dq hdq he2.symm
  rw [hdr] at h1 h2; cases h1; cases h2
  have hn : n ≤ dr.m := Nat.le_trans hnp hm1
  have hnamed : dr.named = true := hn2 hnq
  obtain ⟨⟨-, -, hcw, -⟩, hS⟩ := hcS
  rcases hcw dir dr hdr with ⟨hnf, -⟩ | ⟨I, k, -, hk, hs'⟩
  · rw [hnamed] at hnf; cases hnf
  have hIS : walImgS dr.H n I := walImgS_mono hn (hS dir dr _ hdr hs')
  isplitl [HM HI]
  · iexists M, Iv; iframe HM HI; ipureintro; exact ⟨HMd, rfl⟩
  iexists I, k
  isplitr
  · ipureintro
    refine ⟨?_, ?_⟩
    · rw [hle.1]; exact hIS
    · rw [hle.2.2.1]; exact hk
  isplitl [HM' HI']
  · iexists (raiseM s').wal, ∅; iframe HM' HI'; ipureintro
    exact ⟨by rw [raiseM_lookup, hs']; exact walDurLe_trans (walDurLe_crash hle) (walDurLe_raise _),
      incOf_empty dir⟩
  isplitr
  · iexists raiseM s', ∅; iframe Hp'; ipureintro
    exact Or.inl ⟨incOf_empty dir, _, by rw [raiseM_lookup, hs']; rfl, Nat.le_max_right _ _⟩
  · iexists raiseM s', ∅; iframe Hp'; ipureintro
    exact Or.inl ⟨incOf_empty dir, _, by rw [raiseM_lookup, hs']; rfl, by exact hnamed⟩

/-- **A torn WAL at rest across a crash, again at rest** (T3 non-return, WAL lead 62; I-W): a named WAL synced to its
whole history (`walSyncedLb dir i n`, `|d.H| ≤ n`) whose incarnation `i` met a torn type survives the crash with its whole
history (`walImgS` at a mark past the end is the history itself), synced to it, named, and torn at incarnation `0` of the
new generation (`walTornI_crash_keepSy`). The new view `d'` has `d'.H = d.H`, so it meets this lemma's premises again
(`n := |d.H|`): the witness is kept by every crash before a successful `ReadAll`, however many (the repeated-crash
closure). The crash view is consumed (as `walDiskAt_crash_keepS`); the old view is given back. -/
theorem walTornI_crash_restS (dir : GoString) (i : Nat) (d : WalDur) (n : Nat) (hn : d.H.length ≤ n) :
    ⊢@{IProp GF} walCrashWal W W' -∗
      walDiskAtI (W := W) dir i d -∗ walSyncedLb (W := W) dir i n -∗ walNamed (W := W) dir i -∗ walTornI (W := W) dir i -∗
      walDiskAtI (W := W) dir i d ∗ ∃ k : Nat, ⌜k ≤ min d.pur d.H.length⌝ ∗
        walDiskAtI (W := W') dir 0 { d with cut := k, unl := min d.unl d.H.length, pur := min d.pur d.H.length } ∗
        walSyncedLb (W := W') dir 0 d.H.length ∗ walNamed (W := W') dir 0 ∗ walTornI (W := W') dir 0 := by
  iintro Hcw Hd #Hs #Hn #Ht
  icases walTornI_crash_keepSy W W' dir i d n hn $$ Hcw Hd Hs Hn Ht with ⟨Hcw, Hd, #Ht'⟩
  icases walDiskAt_crash_keepS W W' dir i d n $$ Hcw Hd Hs Hn with ⟨Hd, %I, %k, ⟨%hI, %hk⟩, Hd', #Hs', #Hn'⟩
  obtain ⟨j, hj1, hj2, rfl⟩ := hI
  have hj : j = d.H.length := by omega
  subst hj
  rw [List.take_length] at hk ⊢
  iframe Hd
  iexists k
  iframe Hd' Hs' Hn' Ht'
  ipureintro; exact hk

/-- **Two crashes before a successful `ReadAll`** (the repeated-crash closure, stated): the torn witness and the at-rest
premises cross a second crash, from the first one's output. -/
theorem walTornI_crash_restS_twice (W'' : WalGS GF) (dir : GoString) (i : Nat) (d : WalDur) (n : Nat)
    (hn : d.H.length ≤ n) :
    ⊢@{IProp GF} walCrashWal W W' -∗ walCrashWal W' W'' -∗
      walDiskAtI (W := W) dir i d -∗ walSyncedLb (W := W) dir i n -∗ walNamed (W := W) dir i -∗ walTornI (W := W) dir i -∗
      ∃ d'' : WalDur, ⌜d''.H = d.H⌝ ∗ walDiskAtI (W := W'') dir 0 d'' ∗ walSyncedLb (W := W'') dir 0 d''.H.length ∗
        walNamed (W := W'') dir 0 ∗ walTornI (W := W'') dir 0 := by
  iintro Hc1 Hc2 Hd #Hs #Hn #Ht
  icases walTornI_crash_restS W W' dir i d n hn $$ Hc1 Hd Hs Hn Ht with ⟨-, %k, -, Hd', #Hs', #Hn', #Ht'⟩
  icases walTornI_crash_restS W' W'' dir 0
    { d with cut := k, unl := min d.unl d.H.length, pur := min d.pur d.H.length } d.H.length (Nat.le_refl _) $$ Hc2 Hd' Hs' Hn' Ht' with
    ⟨-, %k', -, Hd'', #Hs'', #Hn'', #Ht''⟩
  iexists _
  iframe Hd'' Hn'' Ht''
  isplitr
  · ipureintro; rfl
  iexact Hs''

end crash

end WalFs
end EtcdGrove
end Perennial
