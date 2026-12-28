/- Lean-first (no Rocq counterpart).

**The auth-on lease reads' client side at an attempt** (#98, 2026-12-19; `AuthOnClient.lean`'s design, as
`AuthOnClientRT.lean` for `Range`): what `Lease_LeasesOn_dist` and `Lease_TimeToLiveOn_dist` take, over the client's
generic `lessor.Leases.spec`/`lessor.TimeToLive.specKeys`.

* **The stub's connection** (`leaseUserAt_connR`): `leaseUserAt`'s `*lessor` is the one `userTokAt` (C1's
  `clientTokAt`) names, so it is over the connection whose attempts carry the principal's tokens.
* **The registrations** (`etcdSvcOn_leaseLeasesR`, `etcdSvcOn_leaseTTLR`): in the revocable mode the auth-on table
  has the two entries.
* **The entries at an attempt** (`etcdLeaseLeasesSpecVOn_Datt`, `etcdLeaseTTLSpecVOn_Datt`): `AuthOnLease.lean`'s
  `_D` directions with the attempt's token fact taken from the attempt (`attTokV`), in the reply's continuation,
  which is under `|={⊤}=>` (the caller eliminates it after the call).

(The names end in `R`, the reads, so that the writes' helpers of the same kind can be added beside them.)
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnLease

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authon

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open authd

section client
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **An auth-on lease client's `*lessor` is over a connection whose attempts carry the principal's tokens** (C1:
`clientTokAt`'s `Lease` field is `leaseClientAt`'s), and its endpoint serves member `mid`. -/
theorem leaseUserAt_connR [π : NetProtoGS] (cl lp : Loc) (ep : GoString) (V : WEnv GF) (Γ : DistView) (mid : w64)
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
  icases Hut with ⟨%api', %conn, -, -, #Hat, -, -, %lp', #Hlf', #Hrem⟩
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

/-- In the revocable mode the auth-on table's `Lease/LeaseLeases` entry is `etcdLeaseLeasesSpecVOn`. -/
theorem etcdSvcOn_leaseLeasesR (Γ : DistView) (mid : w64) (hlm : Γ.kv.lm = .revocable) :
    etcdSvcOn (GF := GF) Γ mid go!"/etcdserverpb.Lease/LeaseLeases" =
      some (.unary ⟨(pbLeaseLeasesRequestU (GF := GF)).wire, (pbLeaseLeasesResponse (GF := GF)).wire,
        etcdLeaseLeasesSpecVOn (GF := GF) Γ mid, false⟩) := by
  unfold etcdSvcOn
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left hlm]
  try rfl

/-- In the revocable mode the auth-on table's `Lease/LeaseTimeToLive` entry is `etcdLeaseTTLSpecVOn`. -/
theorem etcdSvcOn_leaseTTLR (Γ : DistView) (mid : w64) (hlm : Γ.kv.lm = .revocable) :
    etcdSvcOn (GF := GF) Γ mid go!"/etcdserverpb.Lease/LeaseTimeToLive" =
      some (.unary ⟨(pbLeaseTimeToLiveRequestU (GF := GF)).wire, (pbLeaseTimeToLiveResponse (GF := GF)).wire,
        etcdLeaseTTLSpecVOn (GF := GF) Γ mid, false⟩) := by
  unfold etcdSvcOn
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left hlm]
  try rfl

/-- **`etcdLeaseLeasesSpecVOn_D` at an attempt**: the token fact from the attempt (`attTokV`), in the reply's
continuation, which is under `|={⊤}=>`. -/
theorem etcdLeaseLeasesSpecVOn_Datt (Γ : DistView) (mid : w64) (P : Option GoString) (om : GrpcMd)
    (ho : outTokOk P om) (conn : Loc) (md : GrpcMd) (n₀ : Nat) (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ auth.authPubLbM (.on (Γ.au mid)) n₀ ⊢
      etcdLeaseLeasesSpecVOn Γ mid md () (fun r => iprop(|={⊤}=> leasesPostD Γ mid P n₀ r)) Ψe := by
  unfold etcdLeaseLeasesSpecVOn
  iintro ⟨#HΨe, #Hat, #Hn⟩
  isplitr
  · iexact HΨe
  iexists n₀
  iframe Hn
  iintro %r %Hnd Hc
  iunfold attTokV at Hat
  imod (tokAttV_of_attempt conn Γ.cl P om md ⊤ (fun _ _ => CoPset.mem_full)) $$ Hat with #Ha
  imodintro
  unfold leasesPostD
  iexists n₀
  iframe Hn
  isplitr
  · ipureintro; exact Nat.le_refl _
  iapply (leaseCheckD_of_V (Γ.au mid) Γ.cl P om ho _ n₀ _)
  iframe Ha Hc

/-- **`etcdLeaseTTLSpecVOn_D` at an attempt**: the token fact from the attempt (`attTokV`), in the reply's
continuation, which is under `|={⊤}=>`. -/
theorem etcdLeaseTTLSpecVOn_Datt (Γ : DistView) (mid : w64) (P : Option GoString) (om : GrpcMd)
    (ho : outTokOk P om) (conn : Loc) (md : GrpcMd) (n₀ : Nat) (req : w64 × Bool) (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ auth.authPubLbM (.on (Γ.au mid)) n₀ ⊢
      etcdLeaseTTLSpecVOn Γ mid md req (fun r => iprop(|={⊤}=> ttlPostD Γ mid P n₀ req r)) Ψe := by
  obtain ⟨id, b⟩ := req
  unfold etcdLeaseTTLSpecVOn
  iintro ⟨#HΨe, #Hat, #Hn⟩
  isplitr
  · iexact HΨe
  iexists n₀
  iframe Hn
  iintro %r %Hid Hc Hkv
  iunfold attTokV at Hat
  imod (tokAttV_of_attempt conn Γ.cl P om md ⊤ (fun _ _ => CoPset.mem_full)) $$ Hat with #Ha
  imodintro
  unfold ttlPostD
  isplitr
  · ipureintro; exact Hid
  iexists n₀
  iframe Hn
  isplitr
  · ipureintro; exact Nat.le_refl _
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    isplitl [Hc]
    · -- no keys: the check's binding is the principal (`requireAuthInfo`'s condition)
      unfold leaseCheckV leaseCheckD
      icases Hc with (H | ⟨%info, #Hb, -⟩)
      · ileft; iexact H
      · iright
        iexists info
        ihave %Hp := principal_of_bindV Γ.cl P om ho _ info.Username' $$ [Ha Hb]
        · iframe Ha Hb
        isplitr
        · ipureintro; exact Hp
        iright; ipureintro; exact Hp
    · itrivial
  · simp only [↓reduceIte]
    isplitl [Hc]
    · iapply (leaseCheckD_of_V (Γ.au mid) Γ.cl P om ho _ n₀ _)
      iframe Ha Hc
    · iapply (leaseCheckD_of_V (Γ.au mid) Γ.cl P om ho _ n₀ _)
      iframe Ha Hkv

end client

end authon
end etcd_dist
end EtcdGrove
end Perennial
