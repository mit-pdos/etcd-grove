/-
`verifyBulkCopyConsistency(odb, tmpdb, lastKeys)` (`backend.go:1048`): verification code (under
`ETCD_VERIFY` it hashes each safe-range bucket of both databases up to its last copied key and panics on a
mismatch). With `ETCD_VERIFY` off (`EtcdVerifyOff`) its closure is not run: it returns, touching nothing.
Lean-first (no Rocq counterpart); defrag plan step 2, 2026-12-17.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Base
public import Proof.go_etcd_io.etcd.client.pkg.v3.verify.Env

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `verifyBulkCopyConsistency(odb, tmpdb, lastKeys)` returns, with `ETCD_VERIFY` off. -/
abbrev backend.verifyBulkCopyConsistency.spec : Prop :=
  ∀ (odb tmpdb : Loc) (lk : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.backend.verifyBulkCopyConsistency))
      (Val #odb)) (Val #tmpdb)) (Val #lk))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
