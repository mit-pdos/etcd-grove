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
  iapply renewPromiseK_congr hc.1.symm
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
  ihave Hp' := renewPromiseK_congr hc.1 id τ0 ttl $$ Hp
  iunfold renewPromiseK at Hp'
  iexists γk'
  isplitr
  · iunfold srvKvPin at Hpin; iexact Hpin
  · iexact Hp'

/-- (#90 R2 (A)) **A grant's witness reads only the lease timing's names** (`lt`, which `kvCongr` keeps). -/
theorem grantSeenK_kvCongr {γk γk' : KVNames} (h : kvCongr γk γk') (id : w64) :
    grantSeenK (GF := GF) γk id = grantSeenK γk' id := by
  unfold grantSeenK; rw [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

/-- (#90 R2 (B)) **A revocation's evidence reads only the cluster's KV names** (`rt`, `clk` and the promise's,
`validUntilUnderK_kvCongr_eq`). -/
theorem revokedK_kvCongr {γk γk' : KVNames} (h : kvCongr γk γk') (id : w64) :
    revokedK (GF := GF) γk id = revokedK γk' id := by
  have hrt : γk.rt = γk'.rt := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hclk : γk.clk = γk'.clk := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hv : ∀ X, validUntilK (GF := GF) γk id X = validUntilK γk' id X := fun X => by
    unfold validUntilK; simp only [validUntilUnderK_kvCongr_eq h]
  unfold revokedK revokeSpentK expiryEvK realTimeLbK
  simp only [hv, hrt, hclk]

/-- (#90 R2 (B)) **The leader's not-found evidence moves between congruent KV names with the same auth flag.** -/
theorem nfK_congr {γk γk' : KVNames} (h : kvCongr γk γk') (hau : γk.au = γk'.au) (id : w64) :
    (⌜γk.lm = .revocable⌝ -∗ ⌜γk.au = true⌝ ∨ revokedK (GF := GF) γk id) ⊢
      (⌜γk'.lm = .revocable⌝ -∗ ⌜γk'.au = true⌝ ∨ revokedK γk' id) := by
  rw [revokedK_kvCongr h id, hau, h.2.2.2.2.2.2.2.2.1]
  all_goals (iintro H; iexact H)

/-- (#90 R2 (A), the follower side) **A member's grant witness is the network's**: behind the pin, through its tie. -/
theorem srvNet_grantW_intro (γ : SrvRaft) (γk : KVNames) (id : w64) :
    srvKvTie (GF := GF) γ γk ⊢ grantSeenK γk id -∗ (srvNet γ).grantW id := by
  show srvKvTie γ γk ⊢ grantSeenK γk id -∗ iprop(∃ γk : KVNames, dghostVar γ.kvp DfracDiscarded γk ∗ grantSeenK γk id)
  iintro #Ht #Hg
  iunfold srvKvTie at Ht
  icases Ht with ⟨%γk', #Hpin, %hc⟩
  iexists γk'
  isplitr
  · iunfold srvKvPin at Hpin; iexact Hpin
  · rw [← grantSeenK_kvCongr hc.1 id]; iexact Hg

/-- (#90 R2 (A), the leader side) **The network's grant witness at a member's own KV names.** -/
theorem srvNet_grantW_elim (γ : SrvRaft) (γk : KVNames) (id : w64) :
    srvKvTie (GF := GF) γ γk ⊢ (srvNet γ).grantW id -∗ grantSeenK γk id := by
  show srvKvTie γ γk ⊢ iprop(∃ γk : KVNames, dghostVar γ.kvp DfracDiscarded γk ∗ grantSeenK γk id) -∗ grantSeenK γk id
  iintro #Ht Hp
  iunfold srvKvTie at Ht
  icases Ht with ⟨%γk', #Hpin, %hc⟩
  icases Hp with ⟨%γk'', #Hpin', Hg⟩
  iunfold srvKvPin at Hpin
  ihave %Heq := dghostVar_agree _ _ _ _ _ $$ Hpin Hpin'
  subst Heq
  rw [grantSeenK_kvCongr hc.1 id]; iexact Hg

/-- (#90 R2 (B), the leader side) **A member's not-found evidence is the network's.** -/
theorem srvNet_nfP_intro (γ : SrvRaft) (γk : KVNames) (id : w64) :
    srvKvTie (GF := GF) γ γk ⊢ (⌜γk.lm = .revocable⌝ -∗ ⌜γk.au = true⌝ ∨ revokedK γk id) -∗ (srvNet γ).nfP id := by
  show srvKvTie γ γk ⊢ (⌜γk.lm = .revocable⌝ -∗ ⌜γk.au = true⌝ ∨ revokedK γk id) -∗ iprop(⌜γ.lr = false⌝ ∨
      ∃ γk : KVNames, dghostVar γ.kvp DfracDiscarded γk ∗ (⌜γk.lm = .revocable⌝ -∗ ⌜γk.au = true⌝ ∨ revokedK γk id))
  iintro #Ht Hp
  iunfold srvKvTie at Ht
  icases Ht with ⟨%γk', #Hpin, %hc⟩
  iright
  iexists γk'
  isplitr
  · iunfold srvKvPin at Hpin; iexact Hpin
  · iapply nfK_congr hc.1 hc.2 id; iexact Hp

/-- (#90 R2 (B), the follower side) **The network's not-found evidence at a member's own KV names.** -/
theorem srvNet_nfP_elim (γ : SrvRaft) (γk : KVNames) (id : w64) (hlr : γ.lr = true) :
    srvKvTie (GF := GF) γ γk ⊢ (srvNet γ).nfP id -∗ (⌜γk.lm = .revocable⌝ -∗ ⌜γk.au = true⌝ ∨ revokedK γk id) := by
  show srvKvTie γ γk ⊢ iprop(⌜γ.lr = false⌝ ∨ ∃ γk : KVNames, dghostVar γ.kvp DfracDiscarded γk ∗
      (⌜γk.lm = .revocable⌝ -∗ ⌜γk.au = true⌝ ∨ revokedK γk id)) -∗ (⌜γk.lm = .revocable⌝ -∗ ⌜γk.au = true⌝ ∨ revokedK γk id)
  iintro #Ht Hp
  iunfold srvKvTie at Ht
  icases Ht with ⟨%γk', #Hpin, %hc⟩
  icases Hp with (%hf | ⟨%γk'', #Hpin', Hpr⟩)
  · rw [hlr] at hf; exact absurd hf (by decide)
  iunfold srvKvPin at Hpin
  ihave %Heq := dghostVar_agree _ _ _ _ _ $$ Hpin Hpin'
  subst Heq
  iapply nfK_congr hc.1.symm hc.2.symm id; iexact Hpr

/-- (#90 R2 (iv-b)) **Where the peer addresses do not route `/leases`, the not-found evidence is free**: the
transport mux served directly at a peer address answers a forwarded renewal with its own `404`. -/
theorem srvNet_nfP_vac (γ : SrvRaft) (hlr : γ.lr = false) (id : w64) : ⊢ (srvNet (GF := GF) γ).nfP id := by
  show ⊢ iprop(⌜γ.lr = false⌝ ∨ ∃ γk : KVNames, dghostVar γ.kvp DfracDiscarded γk ∗
      (⌜γk.lm = .revocable⌝ -∗ ⌜γk.au = true⌝ ∨ revokedK γk id))
  ileft; ipureintro; exact hlr

end defs

end EtcdGrove
end Perennial

end
