/-
`(*sync.Map).Load` for a string key (quepaxa-plain plan §9 axiom 15,
`/shared/tmp/quepaxa-grpc/PLAN.md` §1e, 2026-12-01): over the map's fixed opaque ownership
`syncMapOwn` (`Proof/sync/MapDefs.lean`). Until then the hypothesis `MapHyp.Load` of quepaxa's
`Dsverify/Proof/raxos/Hyp.lean` (`Map.Load.spec`, this statement over its vocabulary's `own`).
Proof: a trust-boundary axiom (`Proof/sync/Map__Load.lean`): Perennial translates no `sync.Map`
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

/-- `m.Load(k)` for a string key `k`: logically atomic, at its linearization point the map's contents
`M` are unchanged and it returns `(M[k], true)` if `M` has `k`, else `(nil, false)`. It takes `sync`'s
package fact. -/
abbrev sync.Map.Load.spec : Prop :=
  ∀ (m : Loc) (k : GoString) (Φ : val → IProp GF),
  ⊢ isPkgInit (PROP := IProp GF) pkg_id.sync -∗
  (AU <{ ∃∃ (M : GMap GoString GoInterface), syncMapOwn (hG := hG) m M }> @ ⊤, ∅
    <{ syncMapOwn (hG := hG) m M, COMM Φ (PairV #((M !! k).getD interface.nil) #((M !! k).isSome)) }>) -∗
  WP (App (Val (m @!! go.GoType.PointerType _root_.Perennial.sync.Map.ty @!! go!"Load"))
    (Val #(strKey k))) {{ Φ }}

end spec

end EtcdGrove
end Perennial
