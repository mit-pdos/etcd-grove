/-
**`builder.Build(target, cc, opts)`** (`resolver.go`; #102 item 7, 2026-12-22): for a client and a target that names a
service, a resolver that reports the service's addresses to `cc` (`connOk`), from no revision (`R 0`); or, when the
watch channel did not open (its get failed), no resolver and an error, `cc` untouched.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.naming.resolver.ResDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace naming

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.client.v3.naming go_etcd_io.etcd.api.v3
  go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.naming.resolver.Assumptions]

/-- See the file header. -/
abbrev builder.Build.spec : Prop :=
  ∀ (cl api w : Loc) (t : google_golang_org.grpc.resolver.Target) (ci : GoInterfaceOk)
    (o : google_golang_org.grpc.resolver.BuildOptions) (γ : KVNames) (dup : Bool) (R : Nat → IProp GF),
  cl ≠ null → resTarget t ≠ [] → epSizeOk (resTarget t) → epWatchSizeOk (resTarget t) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.naming.resolver ∗ levelTok 0 ∗ namingCli cl api γ dup ∗ epWatchCli cl w γ ∗ ctxErrClientAllW ∗ epWatchAU γ ∗
      epLaw γ (resTarget t) ∗ connOk ci γ (resTarget t) R ∗ R 0 }}
    (App (App (App (Val #(methods resolver.builder.ty go!"Build" #({ c' := cl } : resolver.builder))) (Val #t))
      (Val #(GoInterface.ok ci))) (Val #o))
  {{ (res err : GoInterface), RET (PairV #res #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ r : Loc, ⌜res = resIface r⌝ ∗ isResolver r R) ∨
        (⌜err ≠ GoInterface.nil ∧ res = GoInterface.nil⌝ ∗ R 0)) }}

end spec

end naming
end EtcdGrove
end Perennial
