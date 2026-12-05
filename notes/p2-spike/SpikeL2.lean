/- #84 part 2, group L (2026-12-04): the lease view entries' specs and their member conversions.
Checked with `lean` on the VM, not part of the build. Untrusted library; nothing here touches `etcdSvc`. -/
import Proof.go_etcd_io.etcd.client.v3.InvLeaseGrant
import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.S2Interim

noncomputable section
namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- Monotone `LeaseGrant`, view form (no `EtcdModel`). -/
def etcdLeaseGrantSpecV (γl : GName) : w64 × w64 → (LeaseGrantRespM → IProp GF) → IProp GF :=
  fun (_ : w64 × w64) (Φ : LeaseGrantRespM → IProp GF) =>
    iprop(∀ m : LeaseGrantRespM, ⌜m.id ≠ W64 0⌝ -∗ (∃ i : Nat, lease.leaseGrantedAt γl i m.id) -∗ Φ m)

theorem etcdLeaseGrantSpecV_M [EM : EtcdModel GF] (γl : GName) (req : w64 × w64)
    (Φ : LeaseGrantRespM → IProp GF) :
    etcdLeaseGrantSpecV γl req Φ ⊢ etcdLeaseGrantSpecW γl req Φ := by
  unfold etcdLeaseGrantSpecV etcdLeaseGrantSpecW
  iintro H %m %hm _ Hg
  iapply H $$ %m %hm Hg

/-- Revocable `LeaseGrant`, view form: the member's `etcdLeaseGrantSpecLiveW` without `etcdReached`. -/
def etcdLeaseGrantSpecLiveV (γl : GName) : w64 × w64 → (LeaseGrantRespM → IProp GF) → IProp GF :=
  fun (req : w64 × w64) (Φ : LeaseGrantRespM → IProp GF) =>
    iprop(⌜req.2 = W64 0⌝ ∗ ∀ m : LeaseGrantRespM, ⌜m.id ≠ W64 0⌝ -∗
      (∃ (i : Nat) (l : Loc), lease.leaseLiveFrom γl i m.id l ∗ lease.leaseReqIs γl m.id req.1) -∗ Φ m)

theorem etcdLeaseGrantSpecLiveV_M [EM : EtcdModel GF] (γl : GName) (req : w64 × w64)
    (Φ : LeaseGrantRespM → IProp GF) :
    etcdLeaseGrantSpecLiveV γl req Φ ⊢ etcdLeaseGrantSpecLiveW γl req Φ := by
  unfold etcdLeaseGrantSpecLiveV etcdLeaseGrantSpecLiveW etcdLeaseGrantSpecGRW etcdLeaseGrantSpecGW
  iintro ⟨%hr, H⟩
  isplitl []
  · ipureintro
    exact hr
  · iintro %m %hm _ Hg
    iapply H $$ %m %hm Hg

/-- `LeaseTimeToLive`, view form: the reply is about the asked lease. Mode-free. -/
def etcdLeaseTTLSpecV : w64 × Bool → (LeaseTTLRespM → IProp GF) → IProp GF :=
  fun (req : w64 × Bool) (Φ : LeaseTTLRespM → IProp GF) =>
    iprop(∀ resp : LeaseTTLRespM, ⌜resp.id = req.1⌝ -∗ Φ resp)

/-- The revocable member meets it, given a lower bound of its own lessor (the member's, at serving). -/
theorem etcdLeaseTTLSpecV_M (γl : GName) (R : IProp GF) (n : Nat) (req : w64 × Bool)
    (Φ : LeaseTTLRespM → IProp GF) :
    lease.lessorLb γl n ∗ etcdLeaseTTLSpecV req Φ ⊢ etcdLeaseTTLSpecLiveW γl R req Φ := by
  unfold etcdLeaseTTLSpecV etcdLeaseTTLSpecLiveW
  iintro ⟨Hlb, H⟩
  iexists n
  isplitl [Hlb]
  · iexact Hlb
  · iintro %resp %hid _
    iapply H $$ %resp %hid

end

end EtcdGrove
end Perennial
end
