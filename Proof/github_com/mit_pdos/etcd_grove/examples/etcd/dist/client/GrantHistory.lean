module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseGrantBarrier

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI etcd_dist go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- After the first grant, a later listing on this member either contains the id
or certifies a committed prefix where it has been removed. -/
abbrev grantFirstLaw : Prop :=
  ∀ (γ : GName) (k : KVNames) (id : w64), grantPast (GF := GF) γ k [] id ⊢
    ∃ j : Nat, lease.lessorLb γ j ∗ □ (∀ n : Nat, ∀ ids : List w64, ⌜j ≤ n⌝ -∗
      lease.leaseIdsAt γ n ids ={⊤}=∗ ⌜id ∈ ids⌝ ∨ ∃ B : List EntryModel, monoListLbOwn k.rlog B ∗
        ⌜id ∈ srvGrantLog B ∧ id ∉ (kvLeases k B).ids⌝)

/-- The confirming grant puts all later listings past the revocation. -/
abbrev grantMissingLaw : Prop :=
  ∀ (γ : GName) (k : KVNames), k.lm = .revocable → ∀ (P : List EntryModel) (id fresh : w64),
    id ∈ srvGrantLog P → id ∉ (kvLeases k P).ids → grantPast (GF := GF) γ k P fresh ⊢
      ∃ j : Nat, lease.lessorLb γ j ∗ □ (∀ n : Nat, ∀ ids : List w64, ⌜j ≤ n⌝ -∗
        lease.leaseIdsAt γ n ids ={⊤}=∗ ⌜id ∉ ids⌝)

end Perennial.EtcdGrove.etcd_dist_client
