/-
`newCorruptionChecker(lg, s, storage)` (`corrupt.go`): names-only. Lean-first (no Rocq counterpart); the server-construction unit, stage N0 (2026-10-16, D13:
`notes/decisions.md`), for `NewServer`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CorruptionCheckerDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `newCorruptionChecker(lg, s, storage)` returns a fresh `*corruptionChecker` `c` whose hasher is
`hasherAdapter{s, storage}`: given that `lg` is a zap logger, a checker of that hasher
(`CorruptionCheck.checkerOk`, its `mux` guarding `latestRevisionChecked = 0`), and one reader token of
its `mux` (`checkerReader`, for the compaction hash monitor's `uncheckedRevisions`). (#99, 2026-12-19:
until then it returned only some pointer.) -/
abbrev newCorruptionChecker.spec : Prop :=
  ∀ (lg s : Loc) (h : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.newCorruptionChecker)) (Val #lg))
      (Val #s)) (Val #h))
  {{ (c : Loc), RET #c;
      □ (zapLoggerOk lg -∗ CorruptionCheck.checkerOk c
          (interface.mkOk hasherAdapter.ty #(hasherAdapter.mk s h))) ∗
      CorruptionCheck.checkerReader c }}

end spec

end EtcdGrove
end Perennial
