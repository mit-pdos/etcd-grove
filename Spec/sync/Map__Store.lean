/-
`(*sync.Map).Store` for a string key (quepaxa-plain plan §9 axiom 16,
`/shared/tmp/quepaxa-grpc/PLAN.md` §1e, 2026-12-01): over the map's fixed opaque ownership
`syncMapOwn` (`Proof/sync/MapDefs.lean`). Until then the hypothesis `MapHyp.Store` of quepaxa's
`Dsverify/Proof/raxos/Hyp.lean` (`Map.Store.spec`, this statement over its vocabulary's `own`).
Proof: a trust-boundary axiom (`Proof/sync/Map__Store.lean`): Perennial translates no `sync.Map`
method.
-/
module

public import Proof.sync.MapDefs
public import Perennial.Proof.sync.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `m.Store(k, v)` for a string key `k`: logically atomic, at its linearization point the map's
contents become `M[k := v]`. It takes `sync`'s package fact. -/
abbrev sync.Map.Store.spec : Prop :=
  ∀ (m : Loc) (k : GoString) (v : GoInterface) (Φ : val → IProp GF),
  ⊢ isPkgInit (PROP := IProp GF) pkg_id.sync -∗
  (AU <{ ∃∃ (M : GMap GoString GoInterface), syncMapOwn (hG := hG) m M }> @ ⊤, ∅
    <{ syncMapOwn (hG := hG) m (M.insert k v), COMM Φ #() }>) -∗
  WP (App (App (Val (m @!! go.GoType.PointerType _root_.Perennial.sync.Map.ty @!! go!"Store"))
    (Val #(strKey k))) (Val #v)) {{ Φ }}

end spec

end EtcdGrove
end Perennial
