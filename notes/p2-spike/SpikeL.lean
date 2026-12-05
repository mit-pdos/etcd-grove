/- #84 part 2 spike (2026-12-04): group L's `LeaseGrant` view entry. Not part of the build. -/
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

/-- The view form: no `EtcdModel` (heap- and member-free), what a table shared by every machine holds. -/
def etcdLeaseGrantSpecV (γl : GName) : w64 × w64 → (LeaseGrantRespM → IProp GF) → IProp GF :=
  fun (_ : w64 × w64) (Φ : LeaseGrantRespM → IProp GF) =>
    iprop(∀ m : LeaseGrantRespM, ⌜m.id ≠ W64 0⌝ -∗ (∃ i : Nat, lease.leaseGrantedAt γl i m.id) -∗ Φ m)

/-- A caller of the view spec meets the member's spec, at any member model (server side of the entry). -/
theorem etcdLeaseGrantSpecV_M [EM : EtcdModel GF] (γl : GName) (req : w64 × w64)
    (Φ : LeaseGrantRespM → IProp GF) :
    etcdLeaseGrantSpecV γl req Φ ⊢ etcdLeaseGrantSpecW γl req Φ := by
  unfold etcdLeaseGrantSpecV etcdLeaseGrantSpecW
  iintro H %m %hm _ Hg
  iapply H $$ %m %hm Hg

/-- The view spec at `Γ.ls mid` gives `view.Lease_Grant_dist`'s success post (client side). -/
theorem etcdLeaseGrantSpecV_post (γl : GName) (ttl : w64) :
    ⊢ etcdLeaseGrantSpecV γl (ttl, W64 0)
        (fun (m : LeaseGrantRespM) =>
          (iprop(⌜m.id ≠ W64 0⌝ ∗ ∃ i : Nat, lease.leaseGrantedAt γl i m.id) : IProp GF)) := by
  unfold etcdLeaseGrantSpecV
  iintro %m %hm Hg
  isplitl []
  · ipureintro
    exact hm
  · iexact Hg

end

end EtcdGrove
end Perennial
end
