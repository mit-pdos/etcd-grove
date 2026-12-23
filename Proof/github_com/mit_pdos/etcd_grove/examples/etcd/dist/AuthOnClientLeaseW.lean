/- Lean-first (no Rocq counterpart).

**The auth-on dist lease client's writes, `Lease/LeaseGrant` and `Lease/LeaseRevoke`, at an attempt** (#98, 2026-12-19;
`AuthOnClient.lean`'s design, for `Lease_GrantOn_dist`/`Lease_RevokeOn_dist` over `lessor.Grant.spec`/`lessor.Revoke.spec`):

* **The client** (`leaseUserAt_connW`): a lease client of the one endpoint `ep` of member `mid` (`leaseUserAt`) has its
  `*lessor` over the connection whose attempts carry the principal's tokens (`userTokAt`'s `clientTokAt` names the
  same `Lease` field), and the endpoint's address fact.
* **The registration** (`etcdSvcOn_leaseGrantW`, `etcdSvcOn_leaseRevokeW`, `isGrpcRpcsMd_oneW`): the one endpoint
  registers its member's entry, revocable mode.
* **The entries at an attempt** (`etcdLeaseGrantSpecVOn_Datt`, `etcdLeaseRevokeSpecVOn_Datt`): AuthOnLeaseW's `_D`
  directions with the attempt's token fact (`attTokV`) taken in the atomic update (`kvAu1G_of_Datt`) and in the
  reply's continuation, which is stated under `|={⊤}=>` (`tokAttV_of_attempt`; the caller eliminates it after the call).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnLeaseW

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authon

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open authd

section leaseClientW
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **An auth-on lease client's `*lessor` is over a connection whose attempts carry the principal's tokens** (C1):
`userTokAt`'s `Lease` field is `leaseClientAt`'s, so its `lessorRemoteAtC` is over the connection of its
`attemptTokOk`; and the endpoint serves member `mid`. -/
theorem leaseUserAt_connW [π : NetProtoGS] (cl lp : Loc) (ep : GoString) (V : WEnv GF) (Γ : DistView) (mid : w64)
    (cfg : go_etcd_io.etcd.client.v3.Config) (hauth : Γ.auth = true) :
    leaseUserAt cl lp ep V Γ mid cfg ⊢
      ∃ conn : Loc, lessorRemoteAtC lp conn [ep] ∗ attemptTokOk conn (userTokP Γ.cl (principalOf cfg)) ∗
        etcdAddrAt (Gg := hG.goose_globalGS) ep Γ mid := by
  iintro H
  iunfold leaseUserAt at H
  icases H with ⟨#Hlc, -, -, #Hut⟩
  iunfold view.leaseClientAt at Hlc
  icases Hlc with ⟨-, -, #Hlf, #Ha⟩
  iunfold userTokAt at Hut
  iunfold clientTokAt at Hut
  icases Hut with ⟨%api, %conn, -, -, #Hat, -, -, %lp', #Hlf', #Hrem⟩
  ihave %Hag := typedPointsto_agree_wand _ _ _ _ _ $$ Hlf Hlf'
  have hlp : lp' = lp := by
    have h := ((interface_mkOk_inj _ _ _ _).1 Hag).2
    exact (go.intoVal_inj h).symm
  subst hlp
  iexists conn
  isplit
  · iexact Hrem
  isplit
  · have he : attemptTokOk (GF := GF) conn (userTokP Γ.cl (principalOf cfg)) =
        attemptTokOk conn (fun t => iprop(∃ u, ⌜principalOf cfg = some u⌝ ∗ tokCmtV Γ.cl t u)) := rfl
    rw [he]
    iexact Hat
  iapply callerAddrAt_authOn ep Γ mid hauth $$ Ha

/-- The one endpoint of member `mid` serves it. -/
theorem servedBy_oneW [π : NetProtoGS] (ep : GoString) (Γ : DistView) (mid : w64) :
    etcdAddrAt (Gg := hG.goose_globalGS) ep Γ mid ⊢ servedBy [ep] Γ mid := by
  iintro #Ha
  iunfold servedBy
  iexists ep
  iframe Ha
  ipureintro
  exact List.mem_singleton_self ep

/-- **The one endpoint of member `mid` registers its member's entry** for a unary method of `etcdSvcOn`. -/
theorem isGrpcRpcsMd_oneW [π : NetProtoGS] {Req Rep : ProtoMsg GF} (ep name : GoString) (Γ : DistView)
    (mid : w64) (hauth : Γ.auth = true) (Spec : GrpcSpecMd Req Rep) (nr : Bool)
    (h : etcdSvcOn (GF := GF) Γ mid name = some (.unary ⟨Req.wire, Rep.wire, Spec, nr⟩)) :
    etcdAddrAt (Gg := hG.goose_globalGS) ep Γ mid ⊢ isGrpcRpcsMd [ep] name Spec :=
  isGrpcRpcMd_on_of_addr ep name Γ mid hauth Spec nr h

/-- `Lease/LeaseGrant`'s entry in an auth-on view, revocable mode. -/
theorem etcdSvcOn_leaseGrantW (Γ : DistView) (mid : w64) (hlm : Γ.kv.lm = .revocable) :
    etcdSvcOn (GF := GF) Γ mid go!"/etcdserverpb.Lease/LeaseGrant" =
      some (.unary ⟨(pbLeaseGrantRequestU (GF := GF)).wire, (pbLeaseGrantResponse (GF := GF)).wire,
        etcdLeaseGrantSpecVOn (GF := GF) Γ mid, false⟩) := by
  unfold etcdSvcOn
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl, if_pos hlm]
  rfl

/-- `Lease/LeaseRevoke`'s entry in an auth-on view, revocable mode. -/
theorem etcdSvcOn_leaseRevokeW (Γ : DistView) (mid : w64) (hlm : Γ.kv.lm = .revocable) :
    etcdSvcOn (GF := GF) Γ mid go!"/etcdserverpb.Lease/LeaseRevoke" =
      some (.unary ⟨(pbLeaseRevokeRequestU (GF := GF)).wire, (pbLeaseRevokeResponse (GF := GF)).wire,
        etcdLeaseRevokeSpecVOn (GF := GF) Γ mid, false⟩) := by
  unfold etcdSvcOn
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_pos rfl, if_pos hlm]
  rfl

/-- **`etcdLeaseGrantSpecVOn_D` at an attempt**: the token fact from the attempt (`attTokV`), in the update
(`kvAu1G_of_Datt`) and in the reply's continuation, which is under `|={⊤}=>`. -/
theorem etcdLeaseGrantSpecVOn_Datt (Γ : DistView) (mid : w64) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (ttl : w64) (L₀ : List EntryModel) (n₀ : Nat) (Q : w64 → KVState → IProp GF)
    (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        auth.authPubLbM (.on (Γ.au mid)) n₀ ∗ □ (∀ id : w64, writeAuD Γ.kv P (.leaseGrant id ttl) L₀ (Q id)) ⊢
      etcdLeaseGrantSpecVOn Γ mid md (ttl, W64 0)
        (fun m => iprop(|={⊤}=> grantPostD Γ mid P n₀ ttl Q m)) Ψe := by
  unfold etcdLeaseGrantSpecVOn
  iintro ⟨#HΨe, #Hat, #HL0, #Hn, #Hau⟩
  isplitr
  · iexact HΨe
  isplitr
  · ipureintro; rfl
  iexists n₀
  iframe Hn
  iexists (fun id σ => iprop(Q id σ ∗
    writeGrantG Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrLeaseGrant id ttl) L₀ σ)), L₀
  isplitr
  · rw [← hr]; iunfold srvReqLogLb at HL0; iexact HL0
  isplitl []
  · iintro %id
    ihave Hau' := Hau $$ %id
    iunfold writeAuD at Hau'
    icases Hau' with #Hau'
    iapply (kvAu1G_of_Datt Γ P om ho conn md _ _ L₀ (Q id))
    iframe Hat
    simp only [opGrantD]
    iexact Hau'
  iintro %m %Hid ⟨%σ, HQ, -⟩ Hc
  iunfold attTokV at Hat
  imod (tokAttV_of_attempt conn Γ.cl P om md ⊤ (fun _ _ => CoPset.mem_full)) $$ Hat with #Ha
  imodintro
  unfold grantPostD
  isplitr
  · ipureintro; exact Hid
  isplitl [HQ]
  · iexists σ; iexact HQ
  iexists n₀
  iframe Hn
  isplitr
  · ipureintro; exact Nat.le_refl _
  iapply (leaseCheckD_of_V (Γ.au mid) Γ.cl P om ho _ n₀ _)
  iframe Ha Hc

/-- **`etcdLeaseRevokeSpecVOn_D` at an attempt** (as `etcdLeaseGrantSpecVOn_Datt`). -/
theorem etcdLeaseRevokeSpecVOn_Datt [NetProtoGS] (eps : List GoString) (Γ : DistView) (mid : w64)
    (γR : ServerRaftNames) (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om)
    (conn : Loc) (md : GrpcMd) (id : w64) (L₀ : List EntryModel) (n₀ : Nat) (Q : KVState → IProp GF)
    (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        auth.authPubLbM (.on (Γ.au mid)) n₀ ∗ writeAuD Γ.kv P (.leaseRevoke id) L₀ Q ⊢
      etcdLeaseRevokeSpecVOn Γ mid md id
        (fun m => iprop(|={⊤}=> revokePostD eps Γ γR mid P n₀ id L₀ Q m)) Ψe := by
  unfold etcdLeaseRevokeSpecVOn writeAuD
  iintro ⟨#HΨe, #Hat, #HL0, #Hn, #Hau⟩
  isplitr
  · iexact HΨe
  iexists n₀
  iframe Hn
  iexists (fun σ => iprop(Q σ ∗
    writeGrantG Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrLeaseRevoke id) L₀ σ)), L₀
  isplitr
  · rw [← hr]; iunfold srvReqLogLb at HL0; iexact HL0
  isplitl []
  · iapply (kvAu1G_of_Datt Γ P om ho conn md _ _ L₀ Q)
    iframe Hat
    simp only [opGrantD]
    iexact Hau
  iintro %m ⟨%σ, %Hlive, HQ, #Hg⟩ Hc
  iunfold attTokV at Hat
  imod (tokAttV_of_attempt conn Γ.cl P om md ⊤ (fun _ _ => CoPset.mem_full)) $$ Hat with #Ha
  imodintro
  unfold revokePostD
  iintro Hs
  isplitl [HQ]
  · iexists σ; iframe HQ; ipureintro; exact Hlive
  isplitl [Hs]
  · iapply (writeCheckedD_of_GL eps Γ γR hr P _ L₀ σ mid)
    iframe Hs Hg
  iexists n₀
  iframe Hn
  isplitr
  · ipureintro; exact Nat.le_refl _
  iapply (leaseCheckD_of_V (Γ.au mid) Γ.cl P om ho _ n₀ _)
  iframe Ha Hc

end leaseClientW

end authon
end etcd_dist
end EtcdGrove
end Perennial
