/-
`StartEtcd`'s statements from `NewServer` to `e.Server.Start()` (`StartServerLaw.lean`), with the proof of `CorruptionChecker`. (p2-su-start, 2026-12-24)
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.StartServerLaw
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__CorruptionChecker

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- See `embed.startServer.law`. -/
theorem embed.startServer.law_linked : embed.startServer.law (GF := GF) (hG := hG) :=
  embed.startServer.law_holds EtcdServer.CorruptionChecker.wp_proof

end linked

end EtcdGrove
end Perennial
