/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootClusterRows.lean` (rows (C), etcd-grove-d4 M1,
2026-12-11; `notes/specs-only/ledger.md`, "`membership.peerURLsOk` …"): the new cluster's members, `bootGo.memMap`,
are the directory's, `membersDirOk memMap ps dir` (the developer invariant I-M: the members a static cluster keeps
are its boot members, each under its own id, in ascending order, with its boot peer URLs), from `bootGo.membersOk`
alone (the peers distinct; `bootGo.membersDirOk_memMap`, `BootParts.lean`); the separation-logic part is a frame. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootClusterRows

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem bootClusterRows.wp_proof : bootClusterRows.spec (GF := GF) (hG := hG) := by
  intro cfg U c hok
  iintro ⟨-, -, Hcm⟩
  iframe Hcm
  ipureintro
  exact bootGo.membersDirOk_memMap U _ hok.2.1

end proof

end EtcdGrove
end Perennial
