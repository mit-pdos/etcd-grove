/- `leasingCheck(ctx, cli, key, resp, seen, cnt)` (`examples/etcd/dist/client/leasing.go`, #102 item 14): the owner's
reply `resp` for `key`, against the store. Lean-first (no Rocq counterpart).

It panics if the reply differs from the store although the lease record of the key has lived since the reply. It does
not: the caller holds the key's `leaseHolder`, so nobody changed the key since the holder's revision `n`, which is not
after the reply's, while its lease record was there. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.LeasingWorkDefs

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

/-- See the file header. The reply is at a revision `R` etcd reached, with the record `c` of the key (`lwReply`), and
tells `leasedAt`. -/
abbrev leasingCheck.spec : Prop :=
  ∀ (γ : KMNames) (ℓ : LeaseLedger) (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) (cl : Loc)
    (key : GoString) (resp : Loc) (seen : w64) (cnt : Loc) (R : w64) (c : Option EtcdKv) (n : Nat),
  letI : EtcdModel GF := etcdModelOfKV γ
  ℓ.pfx = lwPfx → key.length ≤ 2 ^ 27 → (n : Int) ≤ sint.Z R →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗ levelTok 0 ∗
      context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗ lwReader cl key ∗ kmInvR γ (leaseR ℓ) ∗
      leaseHolder ℓ key n ∗ lwReply resp R c.toList ∗ leasedAt lwPfx key R c ∗ etcdReached R ∗ isLeasingCount cnt }}
    (App (App (App (App (App (App (Val (@! client.leasingCheck)) (Val #(GoInterface.ok ctx))) (Val #cl)) (Val #key))
      (Val #resp)) (Val #seen)) (Val #cnt))
  {{ (r : w64), RET #r; levelTok 0 ∗ leaseHolder ℓ key n }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
