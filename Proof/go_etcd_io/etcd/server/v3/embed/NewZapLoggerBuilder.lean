/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/NewZapLoggerBuilder.lean`: the function's one captured variable, `lg`, is never
written again; the closure locks `loggerMu`, stores the logger and unlocks. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.NewZapLoggerBuilder
public import Perennial.Proof.sync.Results

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.NewZapLoggerBuilder.wp_proof : embed.NewZapLoggerBuilder.spec (GF := GF) (hG := hG) := by
  intro lg
  wp_start
  iapply wp_fupd
  wp_auto
  ipersist lg
  imodintro
  iapply HΦ
  unfold embed.setsLogger
  iintro %p %c %R !> %Ψ ⟨#Hsync, #Hmu, Hc⟩ HΨ
  wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply _root_.Perennial.sync.RWMutex.wp_Lock_guard c.loggerMu' R $$ [$Hsync $Hmu] as ⟨Hlk, HR⟩
  wp_apply _root_.Perennial.sync.RWMutex.wp_Unlock_guard c.loggerMu' R $$ [$Hsync $Hlk $HR]
  iapply HΨ
  iexact Hc

end proof

end EtcdGrove
end Perennial
