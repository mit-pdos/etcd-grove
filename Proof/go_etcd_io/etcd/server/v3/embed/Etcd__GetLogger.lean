/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/Etcd__GetLogger.lean`: a reader slot borrowed from the pool, `RLock`, the field, `RUnlock`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.Etcd__GetLogger
public import Perennial.Proof.sync.Results

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

-- The proof only reads the configuration, at any fraction: without the store instances the load ones are found.
attribute [-instance] go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_loggerMu
  go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_logger

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.Etcd.GetLogger.wp_proof :
    embed.Etcd.GetLogger.spec (GF := GF) (hG := hG) := by
  intro e dq c γ
  wp_start as ⟨Hc, #Hpool, Htok⟩
  iunfold embed.loggerPool at Hpool
  iapply wp_fupd
  wp_auto_lc 1
  iapply fupd_wp
  imod threadPool.borrowL_lc _ 1 γ (embed.loggerSlot c.loggerMu') ⊤ CoPset.subseteq_top $$ [$Hlc1 $Hpool $Htok] with ⟨Hmu, Hloan⟩
  imodintro
  iunfold embed.loggerSlot at Hmu
  wp_apply _root_.Perennial.sync.RWMutex.wp_RLock c.loggerMu' _ $$ [$Hpkg $Hmu] as ⟨Hmu, HP⟩
  wp_apply _root_.Perennial.sync.RWMutex.wp_RUnlock c.loggerMu' _ $$ [$Hpkg $Hmu $HP] as Hmu
  imod threadPool.giveBackL _ 1 γ (embed.loggerSlot c.loggerMu') ⊤ CoPset.subseteq_top $$ [Hloan Hmu] with Htok
  · unfold embed.loggerSlot
    iframe Hpool Hloan Hmu
  imodintro
  iapply HΦ
  iframe

theorem embed.Etcd.GetLogger.wp_proofSlot :
    embed.Etcd.GetLogger.specSlot (GF := GF) (hG := hG) := by
  intro e dq c
  wp_start as ⟨Hc, Hmu⟩
  wp_auto
  iunfold embed.loggerSlot at Hmu
  wp_apply _root_.Perennial.sync.RWMutex.wp_RLock c.loggerMu' _ $$ [$Hpkg $Hmu] as ⟨Hmu, HP⟩
  wp_apply _root_.Perennial.sync.RWMutex.wp_RUnlock c.loggerMu' _ $$ [$Hpkg $Hmu $HP] as Hmu
  iapply HΦ
  unfold embed.loggerSlot
  iframe

end proof

end EtcdGrove
end Perennial
