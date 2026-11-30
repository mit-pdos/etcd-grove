/-
`raft.(*Raft).CommitIndex`'s spec (#68 hook R4: the API a client reads the commit index with, e.g. the
traced deployment's FSM and stores, on any goroutine).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.core.Laws

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std
open github_com.hashicorp.raft github_com.hashicorp.raft.gprot github_com.hashicorp.raft.proto

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]

/-- `(*Raft).CommitIndex()`, by any goroutine: the commit index `c` with its provenance (`cidxProv`: `0`,
or, within `i`'s durable prefix (`durLb`), a leader commit of `i` with its quorum of acknowledgements, a
follower commit within a valid request's that `i` acknowledged (`ackIs`), or a commit index restored at boot);
(#68 H2b, helper ci) at least any lower bound `k` of the commit index the caller holds (`cidxLb`: the commit index
only grows; an applied entry's index is one, `isFSM`'s `Apply` row). -/
abbrev github_com.hashicorp.raft.Raft.CommitIndex.spec : Prop :=
  ∀ (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (k : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗ isRaft r γ rc i ∗ cidxLb rc k }}
    (App (Val (r @!! go.GoType.PointerType Raft.ty @!! go!"CommitIndex")) (Val #()))
  {{ (c : w64), RET #c; cidxProv γ rc i (uint.nat c) ∗ ⌜k ≤ uint.nat c⌝ }}

end spec

end Perennial
