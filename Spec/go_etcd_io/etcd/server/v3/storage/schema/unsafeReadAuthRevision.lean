/-
`schema.unsafeReadAuthRevision(lg, tx)` (`auth.go`): the big-endian value the `auth` bucket holds at
`authRevision`, `0` if none (`revisionOf`; the value 8 bytes: `revWf`, under which the branch that warns through `lg` and
returns `0` on a value of another length, etcd-io/etcd#22806, is not taken, so `lg` is any pointer), read through the `UnsafeReader` `tx` over the snapshot `D` under the token `H`. The auth plan's S1 (2026-10-23; `notes/auth-plan.md`; the contracts: `Proof/go_etcd_io/etcd/server/v3/etcdserver/InvAuthBackend.lean`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvAuthBackend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Any logger pointer `lg` and the reader `r` over the auth buckets `D` (its revision 8 bytes) under `H`: returns
`revisionOf D`. -/
abbrev schema.unsafeReadAuthRevision.spec : Prop :=
  ∀ (lg : Loc) (r : GoInterfaceOk) (H : IProp GF) (D : schema.AuthData), schema.revWf D.auth →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗ schema.authReader r H D ∗ H }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.schema.unsafeReadAuthRevision)) (Val #lg)) (Val #(GoInterface.ok r)))
  {{ (x : w64), RET #x; H ∗ ⌜x = schema.revisionOf D⌝ }}

end spec

end EtcdGrove
end Perennial
