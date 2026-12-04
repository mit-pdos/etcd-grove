/-
`unsafeValidate(lg, tx)` (`schema.go`): the detected storage version's migration plan to the local
binary's version (`newPlan`), its error; `nil` (a warning logged) if no version is detected.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindex
public import GeneratedProof.go_etcd_io.etcd.server.v3.storage.schema
public import Spec.go_uber_org.zap.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.storage.schema

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- `unsafeValidate(lg, r)`, as `UnsafeDetectSchemaVersion.spec`'s reader: some error; the token back. -/
abbrev schema.unsafeValidate.spec : Prop :=
  ∀ (lg : Loc) (r : GoInterfaceOk) (E : CoPset) (View : MetaCI → IProp GF) (Tok : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗ zapLoggerOk lg ∗ □ svRangeSpec r Tok ∗ metaReader r E View (fun _ => iprop(True)) Tok ∗
      metaViewOpen E View ∗ Tok }}
    (App (App (Val (@! unsafeValidate)) (Val #lg)) (Val #(GoInterface.ok r)))
  {{ (err : GoInterface), RET #err; Tok }}

end spec

end EtcdGrove
end Perennial
