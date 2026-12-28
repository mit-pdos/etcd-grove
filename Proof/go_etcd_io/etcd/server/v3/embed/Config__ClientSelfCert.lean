/-
Proof of `embed.Config.ClientSelfCert.law` (`Spec/go_etcd_io/etcd/server/v3/embed/configureClientListeners.lean`): with no `--auto-tls` the method
(`server/embed/config.go`) returns nil at its first test. Lean-first, no Rocq counterpart.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.configureClientListeners

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.embed (Config)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.Config.ClientSelfCert.wp_proof : embed.Config.ClientSelfCert.law (GF := GF) (hG := hG) := by
  intro p c hc
  wp_start as Hc
  wp_auto
  rw [hc]
  wp_auto
  iapply HΦ
  iexact Hc

end proof

end EtcdGrove
end Perennial
