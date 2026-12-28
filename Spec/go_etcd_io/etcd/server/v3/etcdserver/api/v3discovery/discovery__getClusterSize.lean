/-
`d.getClusterSize()` (`discovery.go`). Lean-first (discovery, 2026-12-28).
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

/-- **`d.getClusterSize()`** of a discovery service whose size key, if there, holds `size` (`discLaw`): `size`, or an
error, a failed call's or `ErrSizeNotFound`. `ErrBadSizeKey` is not possible under the law. -/
abbrev discovery.getClusterSize.spec : Prop :=
  ∀ (d dc : Loc) (dq : DFrac) (t : w64) (tok : GoString) (id : w64) (γ : KVNames) (dup : Bool) (size : w64),
  tok.length ≤ 2 ^ 27 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery ∗ levelTok 0 ∗ ownDisc d dc dq t tok id γ dup ∗ discLaw γ tok size ∗
      discReads γ }}
    (App (Val (d @!! go.GoType.PointerType discovery.ty @!! go!"getClusterSize")) (Val #()))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err); levelTok 0 ∗ ownDisc d dc dq t tok id γ dup ∗
      (⌜err = GoInterface.nil ∧ n = size⌝ ∨
        ⌜err ≠ GoInterface.nil⌝ ∗ go_etcd_io.etcd.cache.v3.statusErrOk err) }}
end spec

end v3discovery
end EtcdGrove
end Perennial
