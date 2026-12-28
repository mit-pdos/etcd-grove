/-
`d.checkCluster()` (`discovery.go`). Lean-first (discovery, 2026-12-28).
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

/-- **`d.checkCluster()`**, called after the KV was in the state `σ₀`: the registrations at a revision `c`, no earlier
than `σ₀`'s, the cluster's size and `c`. If this member is registered, it is one of the first `size`. Otherwise an error:
`ErrFullCluster`, with the registrations (`checkErr`), no size key, or too many retries of a failed call. -/
abbrev discovery.checkCluster.spec : Prop :=
  ∀ (d dc : Loc) (dq : DFrac) (t : w64) (tok : GoString) (id : w64) (γ : KVNames) (dup : Bool) (size : w64) (σ₀ : KVState),
  tok.length ≤ 2 ^ 27 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery ∗ levelTok 0 ∗ ownDisc d dc dq t tok id γ dup ∗ discLaw γ tok size ∗
      discReads γ ∗ kvPast γ σ₀ }}
    (App (Val (d @!! go.GoType.PointerType discovery.ty @!! go!"checkCluster")) (Val #()))
  {{ (cls : Loc) (n rev : w64) (err : GoInterface), RET (PairV (PairV (PairV #cls #n) #rev) #err); levelTok 0 ∗
      ownDisc d dc dq t tok id γ dup ∗
      ((⌜err = GoInterface.nil ∧ n = size⌝ ∗ ∃ (c : Nat) (ms : List memberInfo), ownCls cls tok ms ∗
          regsAt γ tok size c ms ∗
          ⌜σ₀.rev ≤ c ∧ rev = W64 (c : Int) ∧ selfOk (memberKey tok (types.idStr id)) size ms⌝) ∨
        checkErr γ tok size σ₀.rev cls n err) }}
end spec

end v3discovery
end EtcdGrove
end Perennial
