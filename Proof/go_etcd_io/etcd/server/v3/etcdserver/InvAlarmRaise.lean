/-
**What the apply thread's alarm goroutine runs** (#89 piece F, 2026-12-24). `applyEntryNormal` raises the `NOSPACE` alarm when
an entry answered `ErrNoSpace` and the alarm store holds no `NOSPACE` alarm (`server.go:2048-2071`): the quota applier's
refusal without a proposer's check (`apply/quota.go`), at any member. It does so in a goroutine (`GoAttach`) that calls
`s.raftRequest(s.ctx, {Alarm: ACTIVATE NOSPACE by this member})` and only then triggers the entry's waiter.

`srvAlarmRaiseOk s` is that call's triple, with the two fields it reads. It is stated as a triple, not as the request path's
views (`isServerReqM`, `isServerReadM`, the revocation's pool of lead-timing readers), because the apply thread's
predicates are below those (`RevokeCtx.lean` imports them); `start` proves it from them (`AlarmRaise.lean`). The call's
result is dropped, as in Go (its error too: a lost proposal is retried by the next refused entry).
-/
module

public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.IrrOwn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The alarm goroutine's request** (persistent; see the file header): `s.ctx`, the member's id, and
`s.raftRequest(s.ctx, p)` for an owned `{Alarm: {ACTIVATE, NOSPACE, id}}`, on the goroutine's thread tokens (and a later credit, to borrow a
reader slot with them). -/
def srvAlarmRaiseOk (s : Loc) : IProp GF :=
  iprop(∃ (ctx : GoInterface) (mid : w64),
    structFieldRef EtcdServer go!"ctx" s ↦□ ctx ∗ structFieldRef EtcdServer go!"memberID" s ↦□ mid ∗
    □ (∀ p : Loc,
      {{ £ 1 ∗ irrReqOwn p (irrAlarm ⟨W32 1, W32 1, mid⟩) ∗ threadTokFrom 1 }}
        (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"raftRequest")) (Val #ctx)) (Val #p))
      {{ (resp err : GoInterface), RET (PairV #resp #err); threadTokFrom 1 }}))

instance srvAlarmRaiseOk_persistent (s : Loc) : Persistent (srvAlarmRaiseOk (GF := GF) s) := by
  unfold srvAlarmRaiseOk; infer_instance

end defs

end EtcdGrove
end Perennial
