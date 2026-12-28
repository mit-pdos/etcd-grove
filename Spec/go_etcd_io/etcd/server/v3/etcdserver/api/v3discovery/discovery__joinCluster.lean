/-
`d.joinCluster(config)` (`discovery.go`). Lean-first (discovery, 2026-12-28).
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

/-- **`d.joinCluster(config)`** registers `config` for this member and waits until the cluster is complete: the text of the
first `size` registrations, this member's among them (`joined`); or an error. -/
abbrev discovery.joinCluster.spec : Prop :=
  ∀ (d dc : Loc) (dq : DFrac) (t : w64) (tok : GoString) (id : w64) (γ : KVNames) (dup : Bool) (size : w64) (config : GoString),
  tok.length ≤ 2 ^ 27 → config.length ≤ 2 ^ 27 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery ∗ levelTok 0 ∗ ownDisc d dc dq t tok id γ dup ∗ discLaw γ tok size ∗
      discReads γ ∗ discPuts γ (memberKey tok (types.idStr id)) config }}
    (App (Val (d @!! go.GoType.PointerType discovery.ty @!! go!"joinCluster")) (Val #config))
  {{ (s : GoString) (err : GoInterface), RET (PairV #s #err); levelTok 0 ∗ ownDisc d dc dq t tok id γ dup ∗
      ((⌜err = GoInterface.nil⌝ ∗ joined γ tok size (memberKey tok (types.idStr id)) config s) ∨
        ⌜err ≠ GoInterface.nil⌝) }}
end spec

end v3discovery
end EtcdGrove
end Perennial
