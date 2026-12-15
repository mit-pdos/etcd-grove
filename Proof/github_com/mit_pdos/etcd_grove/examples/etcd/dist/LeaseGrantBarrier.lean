/- A client supplies a committed prefix seen before requesting a grant.
The success continuation receives a floor for this member's later listings. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.S2Interim
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest
@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [GoLocalContext] [go.Semantics]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF]
attribute [local instance] GooseGlobalGS.gooseInvGS

def grantListingFloor (γl : GName) (γk : KVNames) (P : List EntryModel) : IProp GF :=
  iprop(∃ j : Nat, lease.lessorLb γl j ∗
    □ (∀ n : Nat, ∀ ids : List w64, ⌜j ≤ n⌝ -∗ lease.leaseIdsAt γl n ids ={⊤}=∗
      ∃ B : List EntryModel, monoListLbOwn γk.rlog B ∗
        ⌜P <+: B ∧ (srvGrantLog B).Nodup ∧ ∀ u, u ∈ ids ↔ u ∈ (kvLeases γk B).ids⌝))

def leaseGrantBarrierV (γl : GName) (γk : KVNames) :
    w64 × w64 → (LeaseGrantRespM → IProp GF) → IProp GF :=
  fun req Φ => iprop(kvLeaseRight γk ∗ ⌜req.2 = W64 0⌝ ∗
    ∃ P : List EntryModel, monoListLbOwn γk.rlog P ∗
      ∀ m : LeaseGrantRespM, ⌜m.id ∉ srvGrantLog P⌝ -∗ grantListingFloor γl γk P -∗ Φ m)

end Perennial.EtcdGrove.etcd_dist
