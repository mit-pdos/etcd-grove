/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/configureHTTPServer.lean`. (real start-up P11, 2026-12-25) Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.configureHTTPServer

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

theorem embed.configureHTTPServer.wp_proof : embed.configureHTTPServer.spec (GF := GF) (hG := hG) := by
  intro s sv cfg
  wp_start as Hs
  wp_auto
  wp_apply wp_min_uint32 _ _
  irename «$r0» => Hh2
  iapply HΦ
  iframe Hs Hh2

end proof

end EtcdGrove
end Perennial
