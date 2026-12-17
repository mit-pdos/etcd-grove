/-
A client acting as `who` tries to revoke another principal's lease. A successful revocation
requires the lease to be live, in which case the caller refutes its update. A successful
`TimeToLive` response with keys must pass a read check for each key it returns. The caller
refutes this for any key for v and for `forbidden` for u. The ID listing may succeed, including after expiry.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthLeaseEnv
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.authlease.barrier

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_authlease

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver client etcd_auth

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.authlease.Assumptions]
/-- See the file header. -/
abbrev foreign.spec : Prop :=
  ∀ [_root_.Perennial.errors.Assumptions]
    [_root_.Perennial.fmt.Assumptions] [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
    (cli : Loc) (who addr : GoString) (id : w64) (forbidden : GoString) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (γa : auth.AuthNames) (n m : Nat) (Qr : KVState → IProp GF) (R : IProp GF),
  who = go!"u" ∨ who = go!"v" → E.authOn = true →
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.authlease ∗ levelTok 0 ∗ (clientTokAt cli [addr] (akTokP γa who) ∗ etcdstart.etcdLeaseServedOn addr s E ρ ∗
      auth.authPubLbM E.authMode n ∗ lease.lessorLb (mvcc.api.mvccLeases E.γ) m ∗ R ∗
      □ (∀ (conn : Loc) (ctx : GrpcMd), attemptTokOk conn (akTokP γa who) -∗
          ⌜ctx = akOut who⌝ -∗ clientOpAuOn (srvTLSId s) E ρ conn ctx (.leaseRevoke id) Qr) ∗
      □ (∀ σ : KVState, ⌜id ∈ σ.leases.ids⌝ -∗ Qr σ -∗ R ={⊤}=∗ False) ∗
      □ (∀ k : GoString, ⌜who = go!"v" ∨ k = forbidden⌝ -∗
          ∀ (tok : Option GoString) (keys : List GoString), ⌜k ∈ keys⌝ -∗ akTokSeen γa who tok -∗
          leaseCheckFrom (srvTLSId s) E tok n (fun info =>
            [∗list] j ∈ keys, auth.permVerdictFrom E.authMode n info j [] .read GoInterface.nil) ={⊤}=∗ False)) }}
    (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.authlease.foreign)) (Val #cli))
      (Val #who)) (Val #id)) (Val #forbidden))
  {{ RET #(); levelTok 0 ∗ (R) }}

end spec

end etcd_authlease
end EtcdGrove
end Perennial
