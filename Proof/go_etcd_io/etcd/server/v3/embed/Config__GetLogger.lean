/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/Config__GetLogger.lean`: `RLock`, the field, `RUnlock`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.Config__GetLogger
public import Perennial.Proof.sync.Results

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

-- The proof only reads the configuration, at any fraction: without the store instances the load ones are found.
attribute [-instance] go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_loggerMu
  go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_logger

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.Config.GetLogger.wp_proof :
    embed.Config.GetLogger.spec (GF := GF) (hG := hG) := by
  intro p dq c P
  wp_start as ⟨Hc, Hmu⟩
  wp_auto
  wp_apply _root_.Perennial.sync.RWMutex.wp_RLock c.loggerMu' P $$ [$Hpkg $Hmu] as ⟨Hmu, HP⟩
  wp_apply _root_.Perennial.sync.RWMutex.wp_RUnlock c.loggerMu' P $$ [$Hpkg $Hmu $HP] as Hmu
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
