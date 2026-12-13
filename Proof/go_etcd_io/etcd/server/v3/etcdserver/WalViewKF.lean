/- Lean-first (no Rocq counterpart).

**The loop's crash-aware WAL view at a fresh flag** (d4-hsc close, 2026-12-10; D6 of #92): `rnWalViewKF` forgets its
flag into `rnWalViewK` (`∃`-intro), so the view a lent first start parks at the flag `f` rebuilds the loop's token with
`rnLoopTokPreK` (`rnLoopTok_of_preKF`, `rnLoopTok_of_preK` at any flag).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NodeStart

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The loop's view at the fresh flag `f` is the loop's view (`rnWalViewK`: at some flag). -/
theorem rnWalViewK_of_KF (νk : WalNamesK GF) (vk : WalViewK) (f : Bool) :
    rnWalViewKF νk vk f ⊢ rnWalViewK νk vk := by
  iintro H
  iunfold rnWalViewK
  iexists f
  iexact H

/-- `rnLoopTok_of_preK` from the view at a fresh flag (raft's lend parks `rnWalViewKF … rnViewK0 true`). -/
theorem rnLoopTok_of_preKF (γ : RNNames GF) (f : Bool) :
    rnLoopTokPreK γ ∗ rnWalViewKF γ.walK rnViewK0 f ⊢ rnLoopTok γ [] := by
  iintro ⟨Hpre, Hv⟩
  iapply rnLoopTok_of_preK γ
  iframe Hpre
  iapply rnWalViewK_of_KF
  iexact Hv

end lemmas

end EtcdGrove
end Perennial
