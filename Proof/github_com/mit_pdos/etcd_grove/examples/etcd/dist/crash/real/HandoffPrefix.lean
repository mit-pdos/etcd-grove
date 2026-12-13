/- I-W. Transfer the restart code's read to the actual history at the store.
A synchronized prefix may be shorter than the owner's history, even when
the two histories contain exactly the same sequence of writing operations. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepR

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs walNz walNz_prefix walNz_append walReadsOf walReadsOf_length
  walRead_walNz walLive_walNz walLastHS_walNz)

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- I-W. Every additional write would add another read at the end. -/
theorem handoffPrefix_nz {Hl H : WalHist} (hpre : Hl <+: H) (he : walReadsOf Hl = walReadsOf H) :
    walNz Hl = walNz H := by
  apply (walNz_prefix hpre).eq_of_length
  rw [← walReadsOf_length, ← walReadsOf_length, he]

/-- I-W. Removing empty saves preserves exactly the live snapshot records
and the hard state against which their indices are checked. -/
theorem handoffPrefix_noDangling {Hl H : WalHist} (hnz : walNz Hl = walNz H)
    (hl : walNoDangling Hl) : walNoDangling H := by
  intro m al hm
  have h : WalOpG.snap m al ∈ walNz (walLive H) := List.mem_filter.2 ⟨hm, rfl⟩
  rw [← walLive_walNz, ← hnz, walLive_walNz] at h
  rw [← walLastHS_walNz, ← hnz, walLastHS_walNz]
  exact hl m al (List.mem_filter.1 h).1

/-- I-W. All history facts at the handoff use the store's actual history.
The synchronized mark stays at the code's prefix length, followed only by
operations that wrote no record. The initial commit bounds the final read. -/
theorem handoffPrefix {Hs0 H Hl : WalHist} {md : Robust.WalMeta} {m : Nat} {w : WalAbs} {σ : StorContents}
    (hok : walRestOkR Hs0 md H m w) (hpre : Hl <+: H) (he : walReadsOf Hl = walReadsOf H)
    (hr : walRead Hl = some σ) (hd : walNeedsDrop Hl = false) :
    Hl.length ≤ H.length ∧ walNz (H.drop Hl.length) = [] ∧ walRead H = some σ ∧ walNoDangling H ∧
      walIdxLe (2 ^ 61 - 1) H ∧ walCommitLe H ∧ walCommitMono H ∧ SnapPos H ∧
      ((walRead Hs0).getD walFresh).commit ≤ σ.commit ∧ walNz Hl ≠ [] := by
  obtain ⟨-, hok, hm, hle, h0, -⟩ := hok
  have hend := hok H.length hle (Nat.le_refl _)
  rw [List.take_length] at hend
  obtain ⟨-, hcl, hmo, hix, hsp⟩ := hend
  have hnz := handoffPrefix_nz hpre he
  have hread : walRead H = some σ := by rw [← walRead_walNz, ← hnz, walRead_walNz, hr]
  refine ⟨hpre.length_le, ?_, hread, ?_, hix, hcl, hmo, hsp, ?_, ?_⟩
  · have h := congrArg walNz (List.take_append_drop Hl.length H)
    rw [walNz_append, ← List.prefix_iff_eq_take.1 hpre, hnz] at h
    have ht := congrArg List.length h
    rw [List.length_append] at ht
    exact List.length_eq_zero_iff.1 (by omega)
  · apply handoffPrefix_noDangling hnz
    have hml := walCommitMono_take hmo Hl.length
    rw [← List.prefix_iff_eq_take.1 hpre] at hml
    have hnd := walNoDangling_restartHist hml
    simpa only [walRestartHist, hd, Bool.false_eq_true, ite_false] using hnd
  · cases hr0 : walRead Hs0 with
    | none => exact Nat.zero_le _
    | some τ =>
      rw [List.prefix_iff_eq_take.1 h0] at hr0
      exact walRead_commit_mono hmo h0.length_le (Nat.le_refl _) hr0 (by rw [List.take_length]; exact hread)
  · rw [hnz]
    intro h
    have hp := (walNz_prefix (List.take_prefix m H)).length_le
    rw [h, List.length_nil] at hp
    exact hm (List.length_eq_zero_iff.1 (Nat.eq_zero_of_le_zero hp))

end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
