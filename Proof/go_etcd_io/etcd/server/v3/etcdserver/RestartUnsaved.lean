/-
**A restart's WAL is not unsaved** (bootstrap restart S5, 2026-12-03, L2 of `notes/bootstrap-restart-s5.md`):
`bootstrap`'s `wal.Unsaved` answers `true` only on a blank history (`wal.Unsaved.spec`: `walBlank` of the durable
state's operations), and a blank history reads as records of commit `0` (`walRead_blank_commit`: every `Save` of a
blank history carries the empty hard state, which `phsNext` skips, and a snapshot record keeps the hard state). So
files whose records have a commit at least the bootstrap log's non-empty length are not unsaved
(`walFilesFactsC_not_blank`), and `bootstrap`'s `removeBackendDurably`/`wal.Discard` branch is not taken. Pure; defs
tier. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.OpenWalDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.UnsavedDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- **A blank history's fold keeps the hard state**: every `Save` of it has no entries and the empty hard state
(`phsNext` keeps the old one), every snapshot record keeps it (`walSaveSnap`), drop records are none. -/
theorem walFoldChkFrom_blank_hs : ∀ (H : WalHist) (σ0 σ : StorContents) (d : Bool),
    WalFs.walBlank H → walFoldChkFrom σ0 H d = some σ → σ.hs = σ0.hs
  | [], σ0, σ, d, _, h => by
    simp only [walFoldChkFrom, Option.some.injEq] at h
    rw [h]
  | .snap m al :: H, σ0, σ, d, hb, h => by
    simp only [walFoldChkFrom] at h
    have ih := walFoldChkFrom_blank_hs H _ σ _ (fun o ho => hb o (List.mem_cons_of_mem _ ho)) h
    rw [ih]
    unfold walSaveSnap
    split <;> rfl
  | .save hs es :: H, σ0, σ, d, hb, h => by
    have h0 := hb _ (List.mem_cons_self ..)
    simp only [WalFs.walOpBlank] at h0
    obtain ⟨hes, hemp⟩ := h0
    subst hes
    simp only [walFoldChkFrom, List.foldlM_nil, pure_bind] at h
    have ih := walFoldChkFrom_blank_hs H _ σ _ (fun o ho => hb o (List.mem_cons_of_mem _ ho)) h
    rw [ih]
    exact phsNext_empty σ0.hs hs hemp
  | .drop _ :: H, σ0, σ, d, hb, _ => by
    have h0 := hb _ (List.mem_cons_self ..)
    simp only [WalFs.walOpBlank] at h0

/-- **A blank history reads as records of commit `0`.** -/
theorem walRead_blank_commit {H : WalHist} {σ : StorContents} (hb : WalFs.walBlank H)
    (h : walRead H = some σ) : σ.commit = 0 := by
  unfold walRead at h
  have hb' : WalFs.walBlank ((walLive H).filter (walKeep (uint.nat (walLastHS H).Commit'))) :=
    fun o ho => hb o ((walLive_sublist H).subset (List.mem_filter.1 ho).1)
  have hs := walFoldChkFrom_blank_hs _ walFresh σ false hb' h
  unfold StorContents.commit
  rw [hs]
  rfl

/-- **Blank before the entries' unwrap, blank after** (`walSrvHist` maps only the entries). -/
theorem walBlank_srvHist (H : List (WalOpG WalEnt)) (hb : WalFs.walBlank (H.map WalOpG.toM)) :
    WalFs.walBlank (walSrvHist H) := by
  intro o ho
  unfold walSrvHist at ho
  obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
  have h0 := hb o' ho'
  cases o' with
  | save h es =>
    simp only [WalFs.walOpBlank] at h0
    obtain ⟨rfl, he⟩ := h0
    exact ⟨rfl, he⟩
  | snap m al => exact h0
  | drop h => exact (h0 : False).elim

/-- **A restart's files are not unsaved** (see the file header): files whose records `σ` have a positive commit
(`0 < bootLen ≤ σ.commit` in the contracts) do not hold a blank durable history, so `wal.Unsaved`'s `true` is
excluded. -/
theorem walFilesFactsC_not_blank {id cid : w64} {σ : StorContents} {Hs : WalHist} {d : WalDur}
    (hf : walFilesFactsC id cid σ Hs d) (hc : 0 < σ.commit) :
    ¬ WalFs.walBlank (d.H.map WalOpG.toM) := by
  intro hb
  have hb' := walBlank_srvHist d.H hb
  rw [hf.1] at hb'
  have := walRead_blank_commit hb' hf.2.1
  omega

end pure

end EtcdGrove
end Perennial
