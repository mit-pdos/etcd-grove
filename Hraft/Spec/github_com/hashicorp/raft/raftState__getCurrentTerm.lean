/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Spec/github_com/hashicorp/raft/raftState__getCurrentTerm.lean (241f27e).
-/
/-
`raft.(*raftState).getCurrentTerm`'s spec (raft-internal interface, notes/raft-iface.md). On the `raftState` that the `*Raft` `r` embeds. Strong form: the main goroutine, with its protocol state, reads its term; weak form (any goroutine): a term at least any lower bound it knows, and a lower bound for the term read (the replication goroutine's final term check uses it to refute `termLb γ i (T+1)`).
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.core.Laws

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

/-- `(*raftState).getCurrentTerm`: On the `raftState` that the `*Raft` `r` embeds. Strong form: the main goroutine, with its protocol state, reads its term; weak form (any goroutine): a term at least any lower bound it knows, and a lower bound for the term read (the replication goroutine's final term check uses it to refute `termLb γ i (T+1)`). -/
abbrev github_com.hashicorp.raft.raftState.getCurrentTerm.spec : Prop :=
  (∀ (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗ Inv γ ∗ termCell r γ rc i ∗
     srvDurInv γ rc i ∗ srvV rc s }}
    (App (Val (r.[Raft, go!"raftState"] @!! go.GoType.PointerType raftState.ty @!! go!"getCurrentTerm")) (Val #()))
  {{ RET #(W64 s.term); srvV rc s }}) ∧
  (∀ (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (t0 : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗ termCell r γ rc i ∗
     srvDurInv γ rc i ∗ termLb γ i t0 }}
    (App (Val (r.[Raft, go!"raftState"] @!! go.GoType.PointerType raftState.ty @!! go!"getCurrentTerm")) (Val #()))
  {{ (t : w64), RET #t; termLb γ i (uint.nat t) ∗ ⌜t0 ≤ uint.nat t⌝ }})

end spec

end Perennial
