/- Lean-first (no Rocq counterpart). SCRATCH (boot1p, 2026-12-11): compArmII's B-ii row in the catch-up window.

`walDanglingValidC cl sl c Hs`: `walDanglingValid` with the saved `.snap.db` excused for dangling records at or below
`c`. Catch-up's case (B) snapshot record (`bootstrap.go:826`, at the backend's index `ci`, written without a
`.snap.db`: the backend is the image) is dangling between its `SaveSnapshot` (synced) and the `Save` at `:829`; a crash
there keeps it. At the next restart the backend's index is still at least `ci` (no apply before `newRaftNode`), and the
restart's catch-up (or, not ahead, the read's commit) puts the commit at or above the backend's index, so the record is
no longer dangling after it: `walDanglingValidC_catchUp` gives the full `walDanglingValid` at the caught-up history.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BrHistLaws

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- `walDanglingValid` with the `.snap.db` excused at or below `c`. -/
def walDanglingValidC (cl : Cluster) (sl : Option GName) (c : Nat) (Hs : WalHist) : IProp GF :=
  iprop(□ ∀ (m : SnapshotMetadataM) (al : Bool),
    ⌜WalOpG.snap m al ∈ Hs ∧ uint.nat (walLastHS Hs).Commit' < uint.nat m.Index'⌝ -∗
      snapshotValid cl (SnapshotM.mk [] m) ∗
      (⌜uint.nat m.Index' ≤ c⌝ ∨ ∀ γd, ⌜sl = some γd⌝ -∗ snapSaved γd m.Index'))

instance walDanglingValidC_persistent (cl : Cluster) (sl : Option GName) (c : Nat) (Hs : WalHist) :
    Persistent (walDanglingValidC (GF := GF) cl sl c Hs) := by
  unfold walDanglingValidC; infer_instance

theorem walDanglingValidC_of (cl : Cluster) (sl : Option GName) (c : Nat) (Hs : WalHist) :
    walDanglingValid (GF := GF) cl sl Hs ⊢ walDanglingValidC cl sl c Hs := by
  iintro #H
  iunfold walDanglingValid at H
  iunfold walDanglingValidC
  imodintro
  iintro %m %al %hm
  icases H $$ %m %al %hm with ⟨#Hv, Hs⟩
  isplitr
  · iexact Hv
  iright; iexact Hs

/-- **Catch-up (or not ahead) at the backend's index `i` turns it into `walDanglingValid`** at the caught-up history's
restart form. -/
theorem walDanglingValidC_catchUp (cl : Cluster) (sl : Option GName) {σ σ' : StorContents} {Hs Hs' : WalHist}
    {i t : w64} {D : backend.Data} (hr : walRead Hs = some σ) (hrel : catchUpRel σ Hs i t D σ' Hs') :
    walDanglingValidC (GF := GF) cl sl (uint.nat i) Hs ⊢ walDanglingValid cl sl (walRestartHist Hs') := by
  have hσ := walRead_hs hr
  have hσc : σ.commit = uint.nat σ.hs.Commit' := rfl
  -- every record dangling after is dangling before and above `i`
  have hpure : ∀ (m : SnapshotMetadataM) (al' : Bool),
      WalOpG.snap m al' ∈ walRestartHist Hs' ∧ uint.nat (walLastHS (walRestartHist Hs')).Commit' < uint.nat m.Index' →
      (WalOpG.snap m al' ∈ Hs ∧ uint.nat (walLastHS Hs).Commit' < uint.nat m.Index') ∧ uint.nat i < uint.nat m.Index' := by
    intro m al' ⟨hm, hlt⟩
    rcases hrel with ⟨hle, -, hE⟩ | ⟨hc, rt, cs, al, -, -, hres⟩
    · subst hE
      rw [walLastHS_restartHist] at hlt
      refine ⟨⟨walRestartHist_snap_mem hm, hlt⟩, ?_⟩
      rw [← hσ, ← hσc] at hlt; omega
    have hHs' : Hs' = (catchUpRes σ Hs i t rt cs al).2 := congrArg Prod.snd hres
    have hnd : walRestartHist Hs' = Hs' := by rw [hHs']; exact catchUpRes_restartHist hr hc
    rw [hnd] at hm hlt
    have hne := catchUpHS_ne σ.hs i t rt (by omega)
    have hlast : ∀ T : WalHist, walLastHS (T ++ [WalOpG.save (catchUpHS σ.hs i t rt) []]) =
        catchUpHS σ.hs i t rt := by
      intro T; rw [walLastHS_snoc_saveP]; unfold phsNext; exact if_neg hne
    have hold : uint.nat (walLastHS Hs).Commit' < uint.nat i := by rw [← hσ, ← hσc]; exact hc
    rw [hHs'] at hm hlt
    unfold catchUpRes at hm hlt
    by_cases hin : catchUpInLogσ σ (uint.nat i) t
    · rw [if_pos hin] at hm hlt
      rw [hlast, catchUpHS_commit] at hlt
      refine ⟨⟨?_, by omega⟩, hlt⟩
      rcases List.mem_append.1 hm with hm | hm
      · exact walRestartHist_snap_mem hm
      · simp at hm
    · rw [if_neg hin] at hm hlt
      have e : walRestartHist Hs ++
          [WalOpG.snap (catchUpMeta cs i t) al, WalOpG.save (catchUpHS σ.hs i t rt) []] =
          walRestartHist Hs ++ [WalOpG.snap (catchUpMeta cs i t) al] ++
            [WalOpG.save (catchUpHS σ.hs i t rt) []] := by simp
      rw [e, hlast, catchUpHS_commit] at hlt
      refine ⟨⟨?_, by omega⟩, hlt⟩
      rcases List.mem_append.1 hm with hm | hm
      · exact walRestartHist_snap_mem hm
      · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hm
        rcases hm with hm | hm
        · cases hm
          exact absurd hlt (by have : (catchUpMeta cs i t).Index' = i := rfl; rw [this]; omega)
        · cases hm
  iintro #H
  iunfold walDanglingValidC at H
  iunfold walDanglingValid
  imodintro
  iintro %m %al' %hm
  have ⟨hm0, hi⟩ := hpure m al' hm
  icases H $$ %m %al' %hm0 with ⟨#Hv, Hs⟩
  isplitr
  · iexact Hv
  icases Hs with (%hle | Hs)
  · exfalso; omega
  · iexact Hs

/-- **The catch-up window**: the prefix after case (B)'s `SaveSnapshot` at the backend's index `i`, before its `Save`,
from the history read before it with its rows; the new record needs only its certificate (`brRecTie`'s). -/
theorem walDanglingValidC_window (cl : Cluster) (sl : Option GName) (Hs : WalHist) (m : SnapshotMetadataM) (al : Bool)
    (c : Nat) (hc : uint.nat m.Index' ≤ c) :
    walDanglingValidC (GF := GF) cl sl c Hs ∗ snapshotValid cl (SnapshotM.mk [] m) ⊢
      walDanglingValidC cl sl c (Hs ++ [WalOpG.snap m al]) := by
  iintro ⟨#H, #Hv⟩
  iunfold walDanglingValidC at H
  iunfold walDanglingValidC
  imodintro
  iintro %m' %al' %hm
  obtain ⟨hmem, hlt⟩ := hm
  rw [walLastHS_snoc_snapP] at hlt
  rcases List.mem_append.1 hmem with hmem | hmem
  · iapply H $$ %m' %al'
    ipureintro; exact ⟨hmem, hlt⟩
  · simp only [List.mem_singleton, WalOpG.snap.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    isplitr
    · iexact Hv
    ileft; ipureintro; exact hc

end laws

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
