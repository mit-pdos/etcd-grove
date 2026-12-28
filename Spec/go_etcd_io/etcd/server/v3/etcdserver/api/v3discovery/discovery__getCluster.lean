/-
`d.getCluster()` (`discovery.go`). Lean-first (discovery, 2026-12-28).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Contract

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`d.getCluster()`** waits until the cluster is complete, if it is not (`ErrFullCluster` says that it is): the text of the
first `size` registrations (`clusterGot`); or an error. It registers nothing. -/
abbrev discovery.getCluster.spec : Prop :=
  ∀ (d dc : Loc) (dq : DFrac) (t : w64) (tok : GoString) (id : w64) (γ : KVNames) (dup : Bool) (size : w64),
  tok.length ≤ 2 ^ 27 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery ∗ levelTok 0 ∗ ownDisc d dc dq t tok id γ dup ∗ discLaw γ tok size ∗
      discReads γ }}
    (App (Val (d @!! go.GoType.PointerType discovery.ty @!! go!"getCluster")) (Val #()))
  {{ (s : GoString) (err : GoInterface), RET (PairV #s #err); levelTok 0 ∗ ownDisc d dc dq t tok id γ dup ∗
      ((⌜err = GoInterface.nil⌝ ∗ clusterGot γ tok size s) ∨ ⌜err ≠ GoInterface.nil⌝) }}
end spec

end v3discovery
end EtcdGrove
end Perennial
