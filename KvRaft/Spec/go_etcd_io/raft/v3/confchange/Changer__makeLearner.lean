-- The copy for the part `KvRaft/` of `RaftNoAx/Spec/go_etcd_io/raft/v3/confchange/Changer__makeLearner.lean` (etc/copy-part.py; rerun it, do not edit).
/-
`Changer.makeLearner` makes an id a learner, or stages it in `LearnersNext`.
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

/-- `makeLearner(cfg, trk, id)`: `makeLearnerM`. -/
abbrev confchange.Changer.makeLearner.spec : Prop :=
  ∀ (p cfgp trk : Loc) (chg : confchange.Changer) (base : GMap w64 tracker.Progress)
    (s : CCState) (id : w64) (dq : DFrac) (A : w64 → Prop),
  -- (2026-12-13, W02 `hBF` stage 3) a fresh `Progress` (an untracked id) meets `A`
  (id ∉ s.prs → A id) →
  (0 ≤ sint.Z chg.Tracker'.MaxInflight' ∧ sint.Z chg.Tracker'.MaxInflight' < 2 ^ 62) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.confchange ∗ p ↦{dq} chg ∗ ownWork chg base cfgp trk s A }}
    (App (App (App (Val (p @!! go.GoType.PointerType confchange.Changer.ty @!! go!"makeLearner")) (Val #cfgp)) (Val #trk)) (Val #id))
  {{ RET #(); p ↦{dq} chg ∗ ownWork chg base cfgp trk (makeLearnerM id s) A }}

end spec

end EtcdGrove
end Perennial
