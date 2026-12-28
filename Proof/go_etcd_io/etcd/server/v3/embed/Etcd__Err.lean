/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/Etcd__Err.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.Etcd__Err

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.Etcd.Err.wp_proof :
    embed.Etcd.Err.spec (GF := GF) (hG := hG) := by
  intro e dq errc
  wp_start as He
  wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
