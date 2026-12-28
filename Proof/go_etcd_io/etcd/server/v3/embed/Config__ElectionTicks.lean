/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/Config__ElectionTicks.lean`: one division. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.Config__ElectionTicks

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

-- The proof only reads the configuration, at any fraction: without the store instances the load ones are found.
attribute [-instance] go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_ElectionMs
  go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_TickMs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.Config.ElectionTicks.wp_proof :
    embed.Config.ElectionTicks.spec (GF := GF) (hG := hG) := by
  intro p dq c hne
  wp_start as Hc
  wp_auto
  have h0 : ¬ uint.Z c.TickMs' = 0 := by
    intro h
    exact hne (by word)
  rw [if_neg h0]
  wp_auto
  iapply HΦ
  iexact Hc

end proof

end EtcdGrove
end Perennial
