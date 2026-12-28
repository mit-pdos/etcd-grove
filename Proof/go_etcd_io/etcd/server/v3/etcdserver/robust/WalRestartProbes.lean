/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M4 Bt's WAL helper; branch `robust-m4-bt-wal2/2026-12-09`, not for landing).** `bootstrap`'s
probes of the WAL before `Open` over the restart's store (`WalRestart.lean`): B4-R's lent forms
(`RestartWalProbeLent.lean`) at the store's lens (`walStoreR_lent`), the rows' fact `walRowAt` from the closed rows:

- `walClosedRows_at`: the closed rows at `o` hold the WAL at `o.iw`, of a history that is not blank, when the read `σ`
  of the pinned history has a positive commit (`walFilesFactsC_not_blank`; a restart's contract has
  `0 < bootLen ≤ σ.commit`). Any drop bit (the drop record does not change the read).
- `wal.Exist.wp_storeR` (`true`), `wal.Unsaved.wp_storeR` (`false`), `bootstrapWalDirWriteable.wp_storeR` (an error,
  printable or nil): code's witness `walRW … o` comes back at the same phase, with `walFilesH` and the area.

Defs tier: the callee specs are hypotheses.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalProbeLent
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartUnsaved

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc WalFs go_etcd_io.raft.v3

section probes
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The closed rows hold a WAL that is not blank** (`walRowAt`), when the read `σ` of the pinned history has a
positive commit. -/
theorem walClosedRows_at (a : WalA GF) (o : WalRPh) (σ : StorContents) (hσ : walRead o.Hs = some σ)
    (hc : 0 < σ.commit) : walRowAt (walClosedRows a) a o.iw o := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walRowAt walClosedRows
  rcases o with ⟨w, iw, Hs, dr, ic⟩
  simp only at hσ ⊢
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walClosedK]; iintro H; iexfalso; iexact H
  · simp only [walClosedK]; iintro H; iexfalso; iexact H
  simp only [walClosedK]
  iintro ⟨%d, %σ', Hd, #Hn, #Hsy, Ht, %hf⟩
  have hr : walRead (if dr then walRestartHist Hs else Hs) = some σ := by
    cases dr <;> simp only [Bool.false_eq_true, ↓reduceIte, walRead_restartHist, hσ]
  have he : σ' = σ := Option.some.inj (hf.1.2.1.symm.trans hr)
  have hc' : 0 < σ'.commit := by rw [he]; exact hc
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact walFilesFactsC_not_blank hf.1 hc'
  iintro Hd
  iexists d, σ'
  iframe Hd Hn Hsy Ht
  ipureintro; exact hf

/-- **A probe's lens fact framed** (`walRowAt` with a frame `F` beside the rows). -/
theorem walRowAt_frame {Ph : Type} (R F : Ph → IProp GF) (a : WalA GF) (iw : Nat) (o : Ph)
    (h : walRowAt R a iw o) : walRowAt (fun o => iprop(R o ∗ F o)) a iw o := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walRowAt at h ⊢
  dsimp only
  iintro ⟨HR, HF⟩
  ihave ⟨%d, Hd, %hd, Hback⟩ := h $$ HR
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact hd
  iintro Hd
  ihave HR := Hback $$ Hd
  iframe HR HF

/-- `walClosedRows_at` with the store's extra body. -/
theorem walClosedRowsX_at (a : WalA GF) (X : WalAbs → IProp GF) (o : WalRPh) (σ : StorContents)
    (hσ : walRead o.Hs = some σ) (hc : 0 < σ.commit) : walRowAt (walClosedRowsX a X) a o.iw o :=
  walRowAt_frame (walClosedRows a) (fun o => X o.w) a o.iw o (walClosedRows_at a o σ hσ hc)

end probes

end Robust
end EtcdGrove
end Perennial
