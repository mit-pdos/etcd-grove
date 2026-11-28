/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/sharedBoltTx__reset.lean`. Lean-first (no Rocq
counterpart). The rollback goroutine's proof is `batchTxBuffered.unsafeCommit`'s before
etcd-io/etcd#22215 moved the goroutine here.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.sharedBoltTx__reset
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBbolt
public import Spec.go_etcd_io.bbolt.Tx__Rollback

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

variable [go_etcd_io.bbolt.Assumptions]

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
/-- bbolt's canonical spec in the backend's vocabulary, at `theFs` (from `unsafeCommit`'s proof). -/
private theorem bbolt.kvGlue_Tx__Rollback_kv (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Rollback.spec (GF := GF) (hG := hG)) :
  ∀ (tx : Loc) (γ : DBNames) (D : backend.Data),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ txLive tx γ 1 (bbolt.TxView.ro D) }}
    (App (Val (tx @!! go.GoType.PointerType go_etcd_io.bbolt.Tx.ty @!! go!"Rollback")) (Val #()))
  {{ RET #GoInterface.nil; backend.txDone tx ∗ threadTok }} := by
  intro tx γ D
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.ownDB, backend.isDB, backend.txLive, backend.txBytes, backend.ownWTx, backend.ownWTxG,
      backend.wBkt, backend.ownCur, backend.txDone, backend.txDB, onFs_none hfs]
    iintro %Φ ⟨-, H⟩ HΦ
    iexfalso; iexact H
  · simp only [backend.ownDB, backend.isDB, backend.txLive, backend.txBytes, backend.ownWTx, backend.ownWTxG,
      backend.wBkt, backend.ownCur, backend.txDone, backend.txDB, backend.curAt_eq, backend.bktEnts_eq, backend.seekIdx_eq,
      onFs_some hfs]
    iintro %Φ ⟨-, Hl⟩ HΦ
    have h' := h tx γ (TxView.ro D)
    try simp only [wView.proj_rw, wView.proj_base, wView.proj_cur, wView.proj_gen, TxView.ro.proj_rw, TxView.ro.proj_base, TxView.ro.proj_cur, TxView.ro.proj_gen, wView_setBkt, wView_dropBkt] at h'
    wp_apply h' $$ [$Hl] as ⟨#Hd, Ht⟩
    iapply HΦ; iframe Ht; iexact Hd

theorem backend.sharedBoltTx.reset.wp_proof
    (hRollback : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Rollback.spec (GF := GF) (hG := hG)) :
    backend.sharedBoltTx.reset.spec (GF := GF) (hG := hG) := by
  replace hRollback := bbolt.kvGlue_Tx__Rollback_kv hRollback
  intro st cm tx wg lg
  wp_start as ⟨Hcm, Htx, Hwg, Hrr⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  icases Hrr with (%Hnull | ⟨%γ, Hrb⟩)
  · -- no transaction: the fields only
    subst Hnull
    try wp_auto
    wp_apply (wp_map_make1 (K := w64) (V := Loc)) as %m Hm
    try wp_auto
    iapply HΦ
    iframe
    ileft; ipureintro; rfl
  ihave %Hrnn : ⌜tx ≠ Loc.null⌝ $$ [Hrb]
  · unfold rollbackRes
    icases Hrb with ⟨%γwg, %γw, %γo, %γd, %D, %db1, -, -, -, -, Hl1, -⟩
    iapply txLive_nonnull $$ Hl1
  wp_auto
  try rw [decide_eq_false Hrnn]
  try wp_auto
  -- (2026-11-06, `notes/begin-tok-plan.md`) the fork's fresh token is the caller's; the rollback
  -- goroutine exits with the old transaction's
  wp_apply wp_fork_tok_self $$ [Hrb] as Htok
  · wp_auto
    wp_apply (wp_rollback_Wait γ tx wg) $$ [$Hrb] as ⟨%D, Hl1⟩
    wp_apply (hRollback tx γ.db D) $$ [$Hl1] as ⟨-, Htok⟩
    iframe Htok
    itrivial
  try wp_auto
  wp_apply (wp_map_make1 (K := w64) (V := Loc)) as %m Hm
  try wp_auto
  iapply HΦ
  iframe


end proof

end EtcdGrove
end Perennial
