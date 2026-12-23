/-
`Changer.makeVoter` adds or promotes an id to a voter of the incoming config.
Lean-first (no Rocq counterpart); see `InvConfchange.lean`.
-/
module

public import RaftWitness.Proof.go_etcd_io.raft.v3.InvConfchange

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- `makeVoter(cfg, trk, id)`: `makeVoterM`. (Generalized 2026-10-12 from the voters-only
config `Restore` builds.) raft#168 made it return an `error` ("cannot change witness to
non-witness voter", for an id tracked as a witness): on a witness-free configuration
(`ownWork`'s `ownNewPr`: no `IsWitness`) it is `nil`, and the rest is as before. -/
abbrev confchange.Changer.makeVoter.spec : Prop :=
  ∀ (cfgp trk : Loc) (chg : confchange.Changer) (base : GMap w64 tracker.Progress)
    (s : CCState) (id : w64),
  (0 ≤ sint.Z chg.Tracker'.MaxInflight' ∧ sint.Z chg.Tracker'.MaxInflight' < 2 ^ 62) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.confchange ∗ ownWork chg base cfgp trk s }}
    (App (App (App (Val (chg @!! confchange.Changer.ty @!! go!"makeVoter")) (Val #cfgp)) (Val #trk)) (Val #id))
  {{ (err : GoInterface), RET #err; ownWorkO chg base cfgp trk (makeVoterO id s) err }}

end spec

end EtcdGrove
end Perennial
