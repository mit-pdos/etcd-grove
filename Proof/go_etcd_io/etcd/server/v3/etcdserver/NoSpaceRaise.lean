/-
**The apply thread raises the `NOSPACE` alarm** (#89 piece F, 2026-12-24): what `applyEntryNormal`'s second branch
(`server.go:2053-2071`) needs beyond the request itself (`srvAlarmRaiseOk`, `InvAlarmRaise.lean`): the literal
`&pb.AlarmRequest{MemberID: s.MemberID(), Action: pb.AlarmRequest_ACTIVATE, Alarm: pb.AlarmType_NOSPACE}` frozen for the
codec, its size, and the premise of the waiter's `Trigger`, which the goroutine carries (`trigPre`): the entry's result is
handed to its waiter after the alarm's proposal returned, by the goroutine, not the apply thread.

Until 2026-12-24 the branch was proved dead (`NoSpaceDead.lean`, deleted): no applied entry was answered `ErrNoSpace`
without the alarm raised, since the quota's estimate never refused (the premise `apply.backendUnderQuota`, dropped the same day).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvAlarmRaise
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.IrrOwn
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbInternalRaftRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ReqSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ReplySize
public import Proof.go_etcd_io.etcd.pkg.v3.wait.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

/-- The alarm request's content: `ACTIVATE` of `NOSPACE` by the member `mid`. -/
def raiseReqC (mid : w64) : EtcdPb.AlarmReqC := ⟨W32 1, mid, W32 1, []⟩

theorem raiseReqC_size (mid : w64) : EtcdPb.alarmReqSize (raiseReqC mid) < EtcdPb.reqSizeMax := by
  unfold EtcdPb.alarmReqSize raiseReqC EtcdPb.reqSizeMax
  have h1 := EtcdPb.varSize_le (W64 (sint.Z (W32 1)))
  have h2 := EtcdPb.varSize_le mid
  simp only [List.length_nil]
  omega

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- An `AlarmRequest` literal frozen at the codec's content. -/
theorem alarmReq_freeze_lit (l : Loc) (v : etcdserverpb.AlarmRequest) (E : CoPset) :
    l ↦ v ∗ ⌜v.unknownFields' = slice.nil⌝ ⊢
      |={E}=> EtcdPb.alarmReqRoC (GF := GF) l ⟨v.Action', v.MemberID', v.Alarm', []⟩ := by
  iintro ⟨Hl, %hn⟩
  iapply EtcdPb.alarmReqDecSt_freezeRo l _ (ufWire_nil _) E
  unfold EtcdPb.alarmReqDecSt
  iexists v
  iframe Hl
  rw [hn]
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl⟩
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

/-- **`Trigger(id, x)`'s premise** (`isWait`'s, `Proof/go_etcd_io/etcd/pkg/v3/wait/Defs.lean`), named: nobody waits for
`id` any more, or the caller holds its hand-off, or `x` meets every expectation registered under `id`. The goroutine that
raises the alarm carries it. -/
def trigPre (γw : GName) (R : w64 → (GoInterface → IProp GF) → IProp GF) (id : w64) (x : GoInterface) : IProp GF :=
  iprop((∃ t : GName, waitGone γw id t) ∨
    (∃ γh : HandoffNames, ⌜x = GoInterface.nil⌝ ∗ handoffConsumer γh false ∗ waitRegd γw id γh.takenName) ∨
    waitTrig R id x)

end defs

end EtcdGrove
end Perennial
