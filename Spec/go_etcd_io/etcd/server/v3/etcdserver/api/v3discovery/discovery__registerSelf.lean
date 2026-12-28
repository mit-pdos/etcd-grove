/-
`d.registerSelf(contents)` (`discovery.go`). Lean-first (discovery, 2026-12-28).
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

/-- **`d.registerSelf(contents)`** puts `contents` at this member's key, again until a call succeeds (`discPuts`: any number
of times): the KV has then been in a state with that registration. Or `ErrTooManyRetries`. -/
abbrev discovery.registerSelf.spec : Prop :=
  ∀ (d dc : Loc) (dq : DFrac) (t : w64) (tok : GoString) (id : w64) (γ : KVNames) (dup : Bool) (contents : GoString),
  tok.length ≤ 2 ^ 27 → contents.length ≤ 2 ^ 27 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery ∗ levelTok 0 ∗ ownDisc d dc dq t tok id γ dup ∗
      discPuts γ (memberKey tok (types.idStr id)) contents }}
    (App (Val (d @!! go.GoType.PointerType discovery.ty @!! go!"registerSelf")) (Val #contents))
  {{ (err : GoInterface), RET #err; levelTok 0 ∗ ownDisc d dc dq t tok id γ dup ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ σ : KVState, kvPast γ σ ∗ ⌜∃ m, Reg tok σ σ.rev m ∧
          m.peerRegKey' = memberKey tok (types.idStr id) ∧ m.peerURLsMap' = contents⌝) ∨
        ⌜err ≠ GoInterface.nil⌝) }}
end spec

end v3discovery
end EtcdGrove
end Perennial
