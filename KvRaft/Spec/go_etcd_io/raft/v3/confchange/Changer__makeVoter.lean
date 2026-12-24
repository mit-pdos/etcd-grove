-- The copy for the part `KvRaft/` of `RaftNoAx/Spec/go_etcd_io/raft/v3/confchange/Changer__makeVoter.lean` (etc/copy-part.py; rerun it, do not edit).
/-
`Changer.makeVoter` adds or promotes an id to a voter of the incoming config.
Lean-first (no Rocq counterpart); see `InvConfchange.lean`.
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.InvConfchange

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
config `Restore` builds.) -/
abbrev confchange.Changer.makeVoter.spec : Prop :=
  ∀ (cfgp trk : Loc) (chg : confchange.Changer) (base : GMap w64 tracker.Progress)
    (s : CCState) (id : w64) (A : w64 → Prop),
  -- (2026-12-13, W02 `hBF` stage 3) a fresh `Progress` (an untracked id) meets `A`
  (id ∉ s.prs → A id) →
  (0 ≤ sint.Z chg.Tracker'.MaxInflight' ∧ sint.Z chg.Tracker'.MaxInflight' < 2 ^ 62) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.confchange ∗ ownWork chg base cfgp trk s A }}
    (App (App (App (Val (chg @!! confchange.Changer.ty @!! go!"makeVoter")) (Val #cfgp)) (Val #trk)) (Val #id))
  {{ RET #(); ownWork chg base cfgp trk (makeVoterM id s) A }}

end spec

end EtcdGrove
end Perennial
