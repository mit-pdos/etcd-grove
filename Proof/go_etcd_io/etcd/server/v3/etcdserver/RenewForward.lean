/-
**R2's hookup vocabulary: the server's renewal promise as `RenewHTTP`'s `rp`** (#90 lease timing, R2, 2026-12-12).
`leasehttp.RenewHTTP.spec` (until session 19 `specProto`) is abstract in the promise `rp` its `nil` arm gives; the server's is
`renewPromiseK ρ.kv`, `leaseRenewAsPrimary.spec`'s nil arm at a send time. `renewPromiseK_nilArm` turns
`RenewHTTP.spec`'s `nil` arm at it into `EtcdServer.LeaseRenew.spec`'s forwarded `nil` arm, word for word (the text of
`lease-timing-ka/2026-12-12`'s `LeaseRenew.spec`, R2 §4); the host's protocol comes from Phase B's
`srvLeaderUrls_hosts`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Proof.go_etcd_io.etcd.server.v3.lease.InvLessor
public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.RenewProto
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLink
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvNet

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

/-- **The server's renewal promise** (persistent), `RenewHTTP.spec`'s `rp` at the KV names `γk`: in revocable
mode, past `xS3`, the lease `id` is valid under `γk` until the promise of a request sent at `τ0` answered with
TTL `ttl` (`leaseRenewAsPrimary.spec`'s nil arm). -/
def renewPromiseK (γk : KVNames) (id : w64) (τ0 : Rat) (ttl : w64) : IProp GF :=
  iprop(⌜γk.lm = .revocable⌝ -∗ ⌜lease.xS3⌝ -∗ ∃ e : w64, validUntilUnderK γk id e (promiseUntilK τ0 ttl))

/-- **`RenewHTTP.spec`'s `nil` arm at the server's promise is `LeaseRenew.spec`'s forwarded `nil` arm.** -/
theorem renewPromiseK_nilArm (γk : KVNames) (id ttl : w64) (oτ0 : Option Nat) :
    (∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ renewPromiseK (GF := GF) γk id (τ0 : Rat) ttl) ⊢
      (⌜γk.lm = .revocable⌝ -∗ ⌜lease.xS3⌝ -∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ ∃ e : w64,
        validUntilUnderK γk id e (promiseUntilK (τ0 : Rat) ttl)) := by
  iintro H %hl %hx %τ0 %ho
  ihave Hp := H $$ %τ0 %ho
  iunfold renewPromiseK at Hp
  iapply Hp $$ %hl %hx

instance renewPromiseK_persistent (γk : KVNames) (id : w64) (τ0 : Rat) (ttl : w64) :
    Persistent (renewPromiseK (GF := GF) γk id τ0 ttl) := by
  unfold renewPromiseK; infer_instance

/-- **The promise moves between congruent KV names** (`validUntilUnderK_kvCongr`; `kvCongr` keeps `lm`). -/
theorem renewPromiseK_congr {γk γk' : KVNames} (h : kvCongr γk γk') (id : w64) (τ0 : Rat) (ttl : w64) :
    renewPromiseK (GF := GF) γk id τ0 ttl ⊢ renewPromiseK γk' id τ0 ttl := by
  unfold renewPromiseK
  iintro H %hl %hx
  have hlm : γk.lm = γk'.lm := h.2.2.2.2.2.2.2.2.1
  ihave ⟨%e, He⟩ := H $$ %(hlm.trans hl) %hx
  iexists e
  iapply validUntilUnderK_kvCongr h $$ He

/-- (#90 R2 texts 3+4, the client side) **The network's renewal promise at a member's own KV names**: behind the
pin, through the member's tie (`srvKvTie`). -/
theorem srvNet_renewP_elim (γ : SrvRaft) (γk : KVNames) (id : w64) (τ0 : Rat) (ttl : w64) :
    srvKvTie (GF := GF) γ γk ⊢ (srvNet γ).renewP id τ0 ttl -∗ renewPromiseK γk id τ0 ttl := by
  show srvKvTie γ γk ⊢ iprop(∃ γk : KVNames, dghostVar γ.kvp DfracDiscarded γk ∗
      (⌜γk.lm = .revocable⌝ -∗ ⌜lease.xS3⌝ -∗ ∃ e : w64, validUntilUnderK γk id e (promiseUntilK τ0 ttl))) -∗ renewPromiseK γk id τ0 ttl
  iintro #Ht Hp
  iunfold srvKvTie at Ht
  icases Ht with ⟨%γk', #Hpin, %hc⟩
  icases Hp with ⟨%γk'', #Hpin', Hpr⟩
  iunfold srvKvPin at Hpin
  ihave %Heq := dghostVar_agree _ _ _ _ _ $$ Hpin Hpin'
  subst Heq
  iapply renewPromiseK_congr hc.symm
  unfold renewPromiseK
  iexact Hpr

/-- (#90 R2 texts 3+4, the handler side) **A member's promise is the network's**: wrapped behind the pin, through
the member's tie. -/
theorem srvNet_renewP_intro (γ : SrvRaft) (γk : KVNames) (id : w64) (τ0 : Rat) (ttl : w64) :
    srvKvTie (GF := GF) γ γk ⊢ renewPromiseK γk id τ0 ttl -∗ (srvNet γ).renewP id τ0 ttl := by
  show srvKvTie γ γk ⊢ renewPromiseK γk id τ0 ttl -∗ iprop(∃ γk : KVNames, dghostVar γ.kvp DfracDiscarded γk ∗
      (⌜γk.lm = .revocable⌝ -∗ ⌜lease.xS3⌝ -∗ ∃ e : w64, validUntilUnderK γk id e (promiseUntilK τ0 ttl)))
  iintro #Ht Hp
  iunfold srvKvTie at Ht
  icases Ht with ⟨%γk', #Hpin, %hc⟩
  ihave Hp' := renewPromiseK_congr hc id τ0 ttl $$ Hp
  iunfold renewPromiseK at Hp'
  iexists γk'
  isplitr
  · iunfold srvKvPin at Hpin; iexact Hpin
  · iexact Hp'

end defs

end EtcdGrove
end Perennial

end
