-- The copy for the part `KvRaft/` of `RaftNoAx/Spec/go_etcd_io/raft/v3/confchange/Changer__initProgress.lean` (etc/copy-part.py; rerun it, do not edit).
/-
`Changer.initProgress` adds a fresh `Progress` for a new voter or learner. Lean-first
(no Rocq counterpart); see `InvConfchange.lean`.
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

/-- `initProgress(cfg, trk, id, isLearner)` on an untracked id: `initProgressM` (an
incoming voter, or a learner via `nilAwareAdd`), with a fresh `Progress` (`FreshPr`, its
`NewInflights(MaxInflight, MaxInflightBytes)` owned). The `MaxInflight` bound is
`NewInflights`'s premise. (Generalized 2026-10-12 from `isLearner = false`.) -/
abbrev confchange.Changer.initProgress.spec : Prop :=
  ∀ (p cfgp trk : Loc) (chg : confchange.Changer) (base : GMap w64 tracker.Progress)
    (s : CCState) (id : w64) (b : Bool) (dq : DFrac) (A : w64 → Prop),
  id ∉ s.prs →
  -- (2026-12-13, W02 `hBF` stage 3) the fresh key's condition (`ownNewPr`'s `A`)
  A id →
  (0 ≤ sint.Z chg.Tracker'.MaxInflight' ∧ sint.Z chg.Tracker'.MaxInflight' < 2 ^ 62) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.confchange ∗ p ↦{dq} chg ∗ ownWork chg base cfgp trk s A }}
    (App (App (App (App (Val (p @!! go.GoType.PointerType confchange.Changer.ty @!! go!"initProgress"))
      (Val #cfgp)) (Val #trk)) (Val #id)) (Val #b))
  {{ RET #(); p ↦{dq} chg ∗ ownWork chg base cfgp trk (initProgressM id b s) A }}

end spec

end EtcdGrove
end Perennial
