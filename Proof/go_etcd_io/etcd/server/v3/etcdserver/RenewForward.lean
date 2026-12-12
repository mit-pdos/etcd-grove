/-
**R2's hookup vocabulary: the server's renewal promise as `RenewHTTP`'s `rp`** (#90 lease timing, R2, 2026-12-12).
`leasehttp.RenewHTTP.specProto` is abstract in the promise `rp` its `nil` arm gives; the server's is
`renewPromiseK ρ.kv`, `leaseRenewAsPrimary.spec`'s nil arm at a send time. `renewPromiseK_nilArm` turns
`specProto`'s `nil` arm at it into `EtcdServer.LeaseRenew.spec`'s forwarded `nil` arm, word for word (the text of
`lease-timing-ka/2026-12-12`'s `LeaseRenew.spec`, R2 §4); the host's protocol comes from Phase B's
`srvLeaderUrls_hosts`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Proof.go_etcd_io.etcd.server.v3.lease.InvLessor
public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.RenewProto

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The server's renewal promise** (persistent), `RenewHTTP.specProto`'s `rp` at the KV names `γk`: in revocable
mode, past `xS3`, the lease `id` is valid under `γk` until the promise of a request sent at `τ0` answered with
TTL `ttl` (`leaseRenewAsPrimary.spec`'s nil arm). -/
def renewPromiseK (γk : KVNames) (id : w64) (τ0 : Rat) (ttl : w64) : IProp GF :=
  iprop(⌜γk.lm = .revocable⌝ -∗ ⌜lease.xS3⌝ -∗ ∃ e : w64, validUntilUnderK γk id e (promiseUntilK τ0 ttl))

/-- **`specProto`'s `nil` arm at the server's promise is `LeaseRenew.spec`'s forwarded `nil` arm.** -/
theorem renewPromiseK_nilArm (γk : KVNames) (id ttl : w64) (oτ0 : Option Nat) :
    (∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ renewPromiseK (GF := GF) γk id (τ0 : Rat) ttl) ⊢
      (⌜γk.lm = .revocable⌝ -∗ ⌜lease.xS3⌝ -∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ ∃ e : w64,
        validUntilUnderK γk id e (promiseUntilK (τ0 : Rat) ttl)) := by
  iintro H %hl %hx %τ0 %ho
  ihave Hp := H $$ %τ0 %ho
  iunfold renewPromiseK at Hp
  iapply Hp $$ %hl %hx

end defs

end EtcdGrove
end Perennial

end
