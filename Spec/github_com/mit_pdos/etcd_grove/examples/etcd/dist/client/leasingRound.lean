/- `leasingRound(cli, owner, other, key, cnt)` (`examples/etcd/dist/client/leasing.go`, #102 item 14): one round on a key
of its own. The owner writes it through its leasing KV and reads it back, every reply checked; the other client puts it
through its own, half way. Lean-first (no Rocq counterpart).

The round uses up the key: its holder in the ledger and its tokens of both leasing KVs. A write that ends in an error may
still commit, so nothing is known of the key after it, and the Go ends the round there. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.LeasingWorkOwner

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI client leasing
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- See the file header. `γ1`, `γ2`: the owner's and the other client's leasing KVs, both committing by the ledger's
right (`lkvCommits`). -/
abbrev leasingRound.spec : Prop :=
  ∀ (γ : KMNames) (ℓ : LeaseLedger) (cl o1 o2 : Loc) (γ1 γ2 : LeasingNames) (key : GoString) (cnt : Loc) (n : Nat)
    (F2 : GoString → Option LeaseVal) (q : Qp),
  letI : EtcdModel GF := etcdModelOfKV γ
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  ℓ.pfx = lwPfx → (∀ l, γ.W l → LeasedUnder (fun k => lwPfx <+: k) l) → (∀ k ∈ ℓ.keys, LeasingDataKey lwPfx k) →
  LeasingDataKey lwPfx key → key.length ≤ 2 ^ 20 → key ∈ γ1.keys → key ∈ γ2.keys → F2 key = none →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗ threadTok ∗
      lwReader cl key ∗ kmInvR γ (leaseR ℓ) ∗ isLeasingCount cnt ∗
      isLeasingKV o1 γ1 lwPfx ∗ lkvCommits o1 (ledgerRight ℓ lwTxn) ∗ leasingOpen γ1 q ∗
      isLeasingKV o2 γ2 lwPfx ∗ lkvCommits o2 (ledgerRight ℓ lwTxn) ∗
      leaseHolder ℓ key n ∗ lwOwns γ1 key n ∗ leasingToks γ2 (lwOnly key) F2 }}
    (App (App (App (App (App (Val (@! client.leasingRound)) (Val #cl)) (Val #(GoInterface.ok (lkvIface o1))))
      (Val #(GoInterface.ok (lkvIface o2)))) (Val #key)) (Val #cnt))
  {{ RET #(); threadTok ∗ leasingOpen γ1 q }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
