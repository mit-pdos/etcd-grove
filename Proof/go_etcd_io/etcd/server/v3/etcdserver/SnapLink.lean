/- I-L. Snapshot operations at the server's installed apply link. -/
module
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__getTxPostLockInsideApplyHook
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLinkClose
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WinTieChan

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 640000
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [go_etcd_io.raft.v3.Assumptions]

/-- I-L. The swap owns the new counter half at the materialized prefix.
The subsequent restore changes only the mirror, at the same physical state.
These are the operations used by the snapshot walk and its new applier. -/
structure SnapLink (γr : ReadNames) (γw : GName) (Lk : TLink GF) : Prop where
  move : ∀ γ : ApplyNames, lkMoveK γ Lk iprop(True)
  hook : ∀ (γ : ApplyNames) (s : ApplyState) (i : w64), s.pending = false →
    lendHalf γw false ∗ consLk γ Lk s ⊢ |==> (lendHalf γw false ∗ consLk γ Lk { s with k := i, pending := true })
  mirror : ∀ (γ : ApplyNames) (nm : SrvLate) (s : ApplyState), s.pending = true →
    latePub γw nm ∗ consInv γ TRow.triv Lk ∗ ghostVar γ.st (1 : Qp).half s ⊢
      ghostVar γ.st (1 : Qp).half s ∗ ixLinkAt γr.raft.raft nm s ∗
        (ixLinkAt γr.raft.raft nm s -∗ consInv γ TRow.triv Lk)
  swap : ∀ (γ : ApplyNames) (π : ApplyPhys) (s s' : ApplyState) (A : List EntryModel),
    γr.raft.ai0 = W64 0 → s'.pending = false → s'.eff = s'.p → s'.p = π.m0.1 →
    uint.Z s'.p = uint.Z γr.raft.ai0 + A.length →
    lendHalf γw false ∗ unbumpWit γw ∗ lsOwn π ∗ srvRLogLb γr.raft A ∗ consLk γ Lk s ⊢
      |==> (unbumpWit γw ∗ consLk (γ.withPh π) Lk s' ∗ ∃ (nm : SrvLate) (v : mvcc.Log × Option (List mvcc.Change)),
        ghostVar nm.γs.st (1 : Qp).half.half.half v ∗ lentOut γw nm (uint.nat s.p) ∗
        -- (2026-12-14, #92 7705547907) the OLD backend's claim slot, given back
        lpSlotN γr.raft.raft nm γ.ph s)
  restore : ∀ (γ : ApplyNames) (nm : SrvLate) (n : Nat) (s : ApplyState)
    (A : List EntryModel) (pd : Option (List mvcc.Change)),
    n ≤ uint.nat s.p → ixLinkOk s (uint.Z nm.ai0 + A.length) → s.eff = s.p →
    lentOut γw nm n ∗ ghostVar nm.γs.st (1 : Qp).half.half.half (kvModel nm.γk A, pd) ∗
      srvRLogLb (lateRN γr.raft.raft nm) A ∗ consLk γ Lk s ∗
      -- (2026-12-14) the incoming backend's claim slot
      lpSlotN γr.raft.raft nm γ.ph s ⊢ |==> (consLk γ Lk s ∗ lendHalf γw false)

/-- I-L. Plain servers already provide the swap and mirror operations. -/
theorem snapLink_srvLink (γr : ReadNames) (γw : GName) :
    SnapLink γr γw (srvLink (GF := GF) γr.raft.raft γw) where
  move γ := lkMoveK_srvLink γ γr.raft.raft γw
  hook γ s i _ := lkStepR_srvLink_hook γ γr.raft.raft γw s i
  mirror γ := consInv_srvLink_at γ TRow.triv γr.raft.raft γw
  swap γ π s s' A _ hps _ _ _ := by
    iintro ⟨Hh, Hu, Hls, -, HL⟩
    iapply srvLink_lendU γ γr.raft.raft γw π s s' hps $$ [$Hh $Hu $Hls $HL]
  restore γ := srvLink_relink_restore γ γr.raft.raft γw

/-- I-L. The hook constructor takes exactly the selected link's move
and post-lock update. The linked call supplies both from `SnapLink`. -/
abbrev SnapHook.spec : Prop :=
  ∀ (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF)
        (Lk : TLink GF) (γw : GName),
      lkMoveK γ Lk iprop(True) →
      (∀ (st : ApplyState) (i : w64), st.pending = false →
        lendHalf γw false ∗ consLk γ Lk st ⊢ |==> (lendHalf γw false ∗ consLk γ Lk { st with k := i, pending := true })) →
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
          isServerCI s γ ci cl TRow.triv Lk }}
        (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"getTxPostLockInsideApplyHook")) (Val #()))
      {{ (g : GoFunc), RET #g; ⌜g ≠ func.nil⌝ ∗ hookSpec γ ci cl TM γw #g }}

end Perennial.EtcdGrove
