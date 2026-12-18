/-
`(*authReadTx).RLock()` (`auth.go`): the transaction's `tx.RLock()`. The auth plan's S1 (2026-10-23; `notes/auth-plan.md`; the contracts: `Proof/go_etcd_io/etcd/server/v3/etcdserver/InvAuthBackend.lean`). Lean-first (no Rocq counterpart).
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

/-- An `authReadTx` whose `tx` is the transaction `rt` over the auth buckets for `R`: `R` becomes
the token of a well-formed snapshot, under which the transaction's reads are the snapshot's; and a later credit
(auth-schema-srv A6, form: the realization observes its invariant after the call). -/
abbrev schema.authReadTx.RLock.spec : Prop :=
  ∀ (atx : Loc) (rt : GoInterfaceOk) (R : IProp GF) (Held : schema.Sess → schema.AuthData → IProp GF)
    {ι : Type} (L : ι → IProp GF) (i : ι),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗ schema.atxF go!"tx" atx ↦□ (GoInterface.ok rt : GoInterface) ∗ schema.authRTx rt R L Held ∗ R ∗ L i }}
    (App (Val (atx @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.schema.authReadTx.ty @!! go!"RLock")) (Val #()))
  {{ RET #(); (∃ (x : schema.Sess) (D : schema.AuthData), ⌜schema.authWf D⌝ ∗ Held x D ∗ L i ∗ schema.authReader rt (Held x D) D) ∗ £ 1 }}

end spec

end EtcdGrove
end Perennial
