/-
## `(*authBatchTx).UnsafePutUser(msg)`

**Users.** `UserAdd`, `UserChangePassword`, `UserGrantRole`, `UserRevokeRole`, `RoleDelete`'s revocations (`auth/store.go`). Snippet: `examples/specreq/schema/schema.go` (`ReqAuthWriteRead`).

**Proof sketch.** `proto.Marshal(msg)` (`Proto.Marshal.spec`: `fits`, `marshalOk`: no error, so
`lg.Panic` unreachable), the fresh bytes made read-only; the message's `Name` field (3h's law: its
slice holds `userName c`, read-only for good at `discard`); `tx.UnsafePut(AuthUsers, Name, bytes)` (`txWr`:
the backend keeps both slices, hence the message read-only for good; bbolt's key limit: `keyFits`,
the auth store's `Auth.recordsFit`, round 1, F4; a value over bbolt's entry limit is the backend's
`lg.Fatal`, an exit).

**Changes.** New (the old auth proofs had no batch-side spec). 2026-12-04 (#89,
`notes/specs-only/ledger.md`): the premise `∀ bs, encodes c bs → putFits name bs` (the encoding
within bbolt's entry limit) is `keyFits name`: an oversized record is a fatal exit, not excluded. **Margin.** The value is any encoding
of the content (`Marshal` is deterministic for these map-free types: `Proto.marshalOut`).
-/
module

public import SpecPlan.Spec.go_etcd_io.etcd.server.v3.storage.schema.Api

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Schema

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- **Stores the record** under its name. -/
def authBatchTx.UnsafePutUser.spec : Prop :=
  ∀ (atx lg : Loc) (tx : GoInterface) (S : Scope) (R : View → IProp GF) (V : View) (m0 : BData)
    (p : Loc) (c : Proto.Content),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗ (atx ↦□ (go_etcd_io.etcd.server.v3.storage.schema.authBatchTx.mk tx lg) : IProp GF) ∗ txWr tx S R ∗ R V ∗ ⌜S.has .authUsers (userName c) ∧ V .authUsers = some m0⌝ ∗
      Proto.msgAt go_etcd_io.etcd.api.v3.authpb.User.ty p DFrac.discard c ∗ ⌜c.fits ∧ Proto.marshalOk c⌝ ∗
      ⌜keyFits (userName c)⌝ }}
    (App (Val (atx @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.schema.authBatchTx.ty @!! go!"UnsafePutUser")) (Val #p))
  {{ RET #(); ∃ bs : GoString, ⌜Proto.encodes go_etcd_io.etcd.api.v3.authpb.User.ty c bs⌝ ∗ R (V.put .authUsers (userName c) bs) }}

end spec
end Schema
end EtcdGrove
end Perennial
