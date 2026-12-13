/- Lean-first (no Rocq counterpart).

**A non-empty handed log makes the synced prefix write a record** (I-W; WAL lead 53, #92 7679045384, for W06's
`restartFloorBound.law`: a positive retired floor needs a synced *writing* record, codex-1 7678766229). A prefix with no
writing record (`walNz`) reads as the fresh records, and the fresh records hold no durable state with a log
(`imgOk_fresh_nil`), so the body's crash facts at its synced mark (`CrashReadsHold … (crashOk vk)`) give a writing
record there whenever the view's log is non-empty (`histOk_idle_nz`, `histOk_idle_nil` at any mark).

Defs tier: pure lemmas.
-/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashPure
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalReads
@[expose] public section
noncomputable section
namespace Perennial
namespace EtcdGrove
open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- The fresh records hold no durable state with a log. -/
theorem imgOk_fresh_nil {S : RaftState} {l : List LogEntry}
    (h : ImgOk S l walFresh) (hd : DurAgrees S l) : l = [] := by
  obtain ⟨h1, -, h3, -⟩ := h
  cases l with
  | nil => rfl
  | cons e l =>
    exfalso
    simp only [walFresh] at h1 h3
    have hb : uint.Z S.base.index' = 0 := by
      have h1' := h1; have h2 : uint.Z (W64 0) = 0 := rfl
      have h3 := uint_nat_eq S.base.index'; omega
    have hents : S.ents = [] := by
      simp only [RaftState.entsFrom, hb] at h3
      simpa using h3.symm
    have := hd 0 e (by have : uint.nat S.base.index' = 0 := by simp only [uint.nat]; simp only [uint.Z] at hb; omega
                       omega) rfl
    simp [plogTermAt, hents, hb] at this

open Robust in
/-- A prefix with no writing record reads as the fresh records. -/
theorem walRead_take_fresh {Hs : WalHist} {n : Nat} (h : walNz (Hs.take n) = []) :
    walRead (Hs.take n) = some walFresh := by
  rw [← walRead_walNz, h, walRead_nil_fresh]

open Robust in
/-- **The synced prefix of an idle history whose view hands a non-empty log writes a record** (generalizes
`histOk_idle_nil` from mark 0 to any mark: its `CrashReadsHold` at the mark `n` itself). -/
theorem histOk_idle_nz {v : WalView} {Hs : WalHist} {n : Nat} (h : HistOkK (v, none) Hs n)
    (hd : DurAgrees v.S v.l) (hl : v.l ≠ []) : walNz (Hs.take n) ≠ [] := by
  intro h0
  obtain ⟨σ, hσ, hok⟩ := h.1.2.2.1 n (Nat.le_refl _) h.1.1
  rw [walRead_take_fresh h0] at hσ
  cases hσ
  exact hl (imgOk_fresh_nil hok hd)

end EtcdGrove
end Perennial
