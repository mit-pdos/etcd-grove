/-
`Size` (the backend's `snapshot`, `backend.go`: the method its embedded `*bolt.Tx` promotes; names
only until S4b, 2026-11-18). `s.Size()`: the size of the database the snapshot's read transaction
sees (bbolt's `Tx.Size`: its high-water page id times the page size). Until S4b the trust boundary
(D22 S-h, 2026-10-20, an axiom); now proved over bbolt's `Tx.Size`
(`Proof/go_etcd_io/etcd/server/v3/storage/backend/snapshot__Size.lean`). Lean-first (no Rocq
counterpart); the vocabulary is `InvSnapshot.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.SnapshotExact

@[expose] public section

set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.backend backend

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- `s.Size()` of a share of an open snapshot: some number in `[0, 2^62)` (sweep repairs 1, S2,
2026-11-08: the database's file size bound; S4b: bbolt's `Tx.Size` of a read transaction) (the merged message's size field, which
the sender only logs and the transport's exact-size reader checks the stream against), the share
given back (`Size` only reads; after `Close` it would dereference the transaction's nil `meta`). -/
abbrev backend.snapshot.Size.spec : Prop :=
  ∀ (sp : Loc) (D : Data) (γ : GName) (q : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      snapOpenQ sp D γ q }}
    (App (Val (sp @!! go.GoType.PointerType snapshot.ty @!! go!"Size")) (Val #()))
  {{ (n : w64), RET #n; snapOpenQ sp D γ q ∗ ⌜0 ≤ sint.Z n ∧ sint.Z n < 2 ^ 62⌝ }}

/-- The signed count equals the size reserved for the snapshot writer. -/
abbrev backend.snapshot.Size.specExact (F : IProp GF := threadTokFrom 1) : Prop :=
  ∀ (sp : Loc) (D : Data) (γ : GName) (q : Qp) (T size : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      measuredShare sp D γ q T size F }}
    (App (Val (sp @!! go.GoType.PointerType snapshot.ty @!! go!"Size")) (Val #()))
  {{ (n : w64), RET #n; snapOpenLe sp D γ q T F ∗ ⌜sint.Z n = size ∧ sint.Z n < 2 ^ 62⌝ }}

end spec

end EtcdGrove
end Perennial
