/-
Lean-first (no Rocq counterpart).

# The refinement to Antithesis's binding: the transfer messages' `recv` and `send` (#33 parity B1)

`antSim_recvX` (`Stmts.lean`): a `MsgTimeoutNow` or forwarded `MsgTransferLeader` a node handles,
sent to it, is reported (`evRecvX`) and taken (`Recv`, B 199-204): it is no request (`IsReq`), so
`Recv` only sets `pending[n]` to it, which the node's view now says (`told`, the transfer arm).

`antSim_sendX` (`Stmts.lean`): the next unreported transfer message of a node's `Ready` is reported
(`evSendX`) and taken (`Send`, B 510-524): a `MsgTimeoutNow` is the node's own, a `MsgTransferLeader`
forwarded (`isForwarded`), to another server (`XPendOk`); of an unmodelled type (`isUnmodelled`,
B 702), so `Send` only takes back the announced write. C4's transfer part (`XNetOk`) of the new
message: its term is at most the node's (`XPendOk`), which is `currentTerm[n]` (sync disk). (A
`MsgTimeoutNow`'s term at most the transferee's, design §6.4, is read at its receipt: `Reach.input`.)
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.Recv
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.SendRel

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Perennial
namespace EtcdGrove
namespace AntSim

open AntCheck

section xmsgs
variable [GooseExts]

theorem orM_ok_true_x (b : Bool) : AntCheck.orM (.ok b) (.ok true) = .ok true := by cases b <;> rfl

theorem isForwarded_transfer : isForwarded go!"transfer" = true := by decide
theorem isUnmodelled_transfer : isUnmodelled go!"transfer" = true := by decide
theorem isUnmodelled_timeoutnow : isUnmodelled go!"timeoutnow" = true := by decide

theorem xmsgOf_typ (x : XMsg) :
    (xmsgOf x).typ = .ok (match x.ty with | .transferLeader => go!"transfer" | .timeoutNow => go!"timeoutnow") :=
  rfl

theorem isReq_xmsgOf (x : XMsg) : isReq (xmsgOf x) = .ok false := by
  unfold isReq
  rw [xmsgOf_typ, eok_bind]
  cases x.ty <;> rfl

/-- `Recv` of a transfer message: no request, so `pending[n]` is set to it. -/
theorem recvX_eq {R : RunCfg} {S : State} (n : Fin R.N) (x : XMsg) (hc : S.cfg = R.cfg)
    (hdst : x.dst = nodeId n) :
    S.step (evRecvX (nodeId n) x) = .ok (some (recvS S n.val (xmsgOf x))) := by
  unfold State.step
  simp (config := { decide := true }) only [evRecvX, idx_name hc, State.bind, State.recv, eok_bind, epure,
    ite_true, ite_false, need, Bool.false_eq_true]
  have hto : (xmsgOf x).to_ = .ok (nameOf (nodeId n)) := by rw [← hdst]; rfl
  simp only [hto, server_of hc n, bne_self_eq_false, isReq_xmsgOf, eok_bind, andM_false, ite_false,
    Bool.false_eq_true, epure]
  rfl

/-- `Send` of a transfer message: from the node or forwarded, to another server, unmodelled. -/
theorem sendX_eq {R : RunCfg} {S : State} (n : Fin R.N) (x : XMsg) (b : Str) (hc : S.cfg = R.cfg)
    (hsrv : S.cfg.server.has (nameOf x.dst) = true) (hne : (nameOf x.dst != nameOf (nodeId n)) = true)
    (hsrc : x.ty = .timeoutNow → x.src = nodeId n) :
    S.step (evSendX (nodeId n) b x) = .ok (some (sendS S n.val S.msgs S.confirmed)) := by
  unfold State.step
  simp (config := { decide := true }) only [evSendX, idx_name hc, State.bind, State.send, eok_bind, epure,
    pure_bind, ite_true, ite_false, need, Bool.false_eq_true]
  have hto : (xmsgOf x).to_ = .ok (nameOf x.dst) := rfl
  have hfrom : (xmsgOf x).from_ = .ok (nameOf x.src) := rfl
  cases hty : x.ty
  · have ht : (xmsgOf x).typ = .ok go!"transfer" := by rw [xmsgOf_typ, hty]
    simp (config := { decide := true }) only [hto, hfrom, ht, server_of hc n, hsrv, hne, isReq_xmsgOf,
      isForwarded_transfer, isUnmodelled_transfer, eok_bind, epure, pure_bind, orM_ok_true_x, andM_true, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ite_false, ite_true, Option.isSome_none, Bool.or_false,
      Bool.false_or, Bool.or_true, Bool.true_or]
    rfl
  · have ht : (xmsgOf x).typ = .ok go!"timeoutnow" := by rw [xmsgOf_typ, hty]
    have hs : nameOf x.src = nameOf (nodeId n) := by rw [hsrc hty]
    simp (config := { decide := true }) only [hto, hfrom, ht, hs, server_of hc n, hsrv, hne, isReq_xmsgOf,
      isUnmodelled_timeoutnow, beq_self_eq_true, orM_true, eok_bind, epure, pure_bind, andM_true,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, Option.isSome_none,
      Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or]
    rfl

end xmsgs

end AntSim
end EtcdGrove
end Perennial
