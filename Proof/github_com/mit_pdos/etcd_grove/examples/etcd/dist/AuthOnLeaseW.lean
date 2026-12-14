/- Lean-first (no Rocq counterpart).

**The auth-on view's lease writes, `Lease/LeaseGrant` and `Lease/LeaseRevoke`** (#84 part 2, AO2 group 4b,
`notes/p2-AO.md` "AO2 group 4b"), as `Put`'s (`AuthOnKVW.lean`):

- **The member's specs**, `client.etcdLeaseGrantSpecOnW`/`client.etcdLeaseRevokeSpecOnW`, whose permits'
  grant `writeGrantG` has C2's bound (since 2026-12-07); `Serve_dist.leaseWriteC2_law_holds`
  (`AuthOnKVLawsLinked.lean`) gives the member's handlers at them, as `kvWriteC2_law_holds` the KV writes'.
- **The entries**, at the view's names (the auth mode `.on (Γ.au mid)`, the lessor `Γ.ls mid`): the update told C2's
  grant at `hdrBindV`, the reply the caller's result (`∃ σ, Q σ`: the member's `leaseGrantResT`/`leaseRevokeResT`
  give it at the model's state after the write), the lease facts (`LeaseGrant`), and the lease check `leaseCheckV`.
- **Both directions**: `_M` (server) under `memberWV`, the member's ties (`hM`, `hk`, `hh`, `hr`) and the lessor tie
  `γl = Γ.ls mid`; `_D` (client) from `Lease_{GrantOn,RevokeOn}_dist`'s premises and an attempt's token fact to the
  axioms' posts at the reply's model (`grantPostD`, `revokePostD`); `LeaseRevoke`'s `writeCheckedD` from the grant
  its update stashes (`kvAu1G_of_D`, `writeCheckedD_of_GL`).
-/
module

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

section leaseW
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-! ## The entries -/

-- (moved to `SvcOnDefs.lean`, #84 part 2 AO3: the table's entries, heap-free)

/-! ## Server side -/

/-- **Server side of `LeaseGrant`**: a caller of the entry meets the member's `client.etcdLeaseGrantSpecOnW`, at a member
whose names are tied to the view and whose lessor is `Γ.ls mid`. -/
theorem etcdLeaseGrantSpecVOn_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames) (γl : GName)
    (Γ : DistView) (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv)
    (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog) (hl : γl = Γ.ls mid) :
    ∀ md req Φ Ψe, memberWV T Γ mid ∗ etcdLeaseGrantSpecVOn Γ mid md req Φ Ψe ⊢
      client.etcdLeaseGrantSpecOnW T E ρ γl md req Φ Ψe := by
  intro md req Φ Ψe
  subst hl
  have hon : E.authOn = true := by unfold apply.AEnv.authOn; rw [hM]; rfl
  unfold etcdLeaseGrantSpecVOn client.etcdLeaseGrantSpecOnW
  have hlt : ρ.kv.lt = Γ.kv.lt := hk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hcs : ((leaseTTLCapNs / 10 ^ 9 : Nat) : Int) = 946080000 := by unfold leaseTTLCapNs; first | rfl | decide | simp
  iintro ⟨#HM, #HΨe, %Hz, %hcT, %n, #Hn, %Q, %L₀, #HL0, Hau, Hk⟩
  isplitr
  · iexact HΨe
  isplitr
  · ipureintro; exact Hz
  iexists n
  isplitr
  · rw [hM]; iexact Hn
  iexists Q
  isplitl [Hau]
  · rw [hon]; simp only [leaseGrantPermitM]
    isplitr
    · ipureintro; intro h; rw [hlt] at h; rw [hcT h, hcs]
    iintro %id
    iexists L₀
    isplitr
    · unfold srvReqLogLb; rw [hr]; iexact HL0
    ispecialize Hau $$ %id
    iapply (kvAu1G_grant_M T E ρ Γ mid hM hk hh _ _ _ L₀ (Q id))
    iframe HM Hau
  iintro %m %Hid - Hlive Hres Hc
  ihave HQ : iprop(∃ σ : KVState, Q m.id σ) $$ [Hres]
  · unfold v3rpc.leaseGrantResT
    ihave Hr := Hres $$ %hon
    icases Hr with ⟨%hm, %L, -, -, HQ⟩
    iexists _
    iexact HQ
  ihave Hc' := leaseCheckV_M T E (Γ.au mid) hM Γ.kv.rlog _ n _ $$ [HM Hc]
  · iframe HM Hc
  iapply Hk $$ %m %Hid Hlive HQ Hc'

/-- **Server side of `LeaseRevoke`** (as `etcdLeaseGrantSpecVOn_M`). -/
theorem etcdLeaseRevokeSpecVOn_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (Γ : DistView) (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv)
    (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog) :
    ∀ md id Φ Ψe, memberWV T Γ mid ∗ etcdLeaseRevokeSpecVOn Γ mid md id Φ Ψe ⊢
      client.etcdLeaseRevokeSpecOnW T E ρ md id Φ Ψe := by
  intro md id Φ Ψe
  have hon : E.authOn = true := by unfold apply.AEnv.authOn; rw [hM]; rfl
  unfold etcdLeaseRevokeSpecVOn client.etcdLeaseRevokeSpecOnW
  iintro ⟨#HM, #HΨe, %n, #Hn, %Q, %L₀, #HL0, Hau, Hk⟩
  isplitr
  · iexact HΨe
  iexists n
  isplitr
  · rw [hM]; iexact Hn
  iexists Q
  isplitl [Hau]
  · rw [hon]; simp only [leaseRevokePermitM]
    iexists L₀
    isplitr
    · unfold srvReqLogLb; rw [hr]; iexact HL0
    iapply (kvAu1G_grant_M T E ρ Γ mid hM hk hh _ _ _ L₀ Q)
    iframe HM Hau
  iintro %m - Hres Hc
  ihave HQ : iprop(∃ σ : KVState, Q σ) $$ [Hres]
  · ihave Hr := (v3rpc.leaseRevokeResT_on _ hon _ _ _ _ _ _).mp $$ Hres
    icases Hr with ⟨%hm, %L, -, -, -, HQ⟩
    iexists _
    iexact HQ
  ihave Hc' := leaseCheckV_M T E (Γ.au mid) hM Γ.kv.rlog _ n _ $$ [HM Hc]
  · iframe HM Hc
  iapply Hk $$ HQ Hc'

/-! ## Client side -/

/-- **The `authd` grant post at member `mid`** (`Lease_GrantOn_dist`'s, at the reply's model). -/
def grantPostD (Γ : DistView) (mid : w64) (P : Option GoString) (n₀ : Nat) (ttl : w64)
    (Q : w64 → KVState → IProp GF) (m : LeaseGrantRespM) : IProp GF :=
  iprop(⌜m.id ≠ W64 0⌝ ∗
    (∃ (i : Nat) (l : Loc), lease.leaseLiveFrom (Γ.ls mid) i m.id l ∗ lease.leaseReqIs (Γ.ls mid) m.id ttl) ∗
    (∃ σ : KVState, Q m.id σ) ∗
    ∃ n : Nat, ⌜n₀ ≤ n⌝ ∗ auth.authPubLbM (.on (Γ.au mid)) n ∗
      leaseCheckD (Γ.au mid) P n (fun _ => iprop(True)))

/-- **Client side of `LeaseGrant`**: `Lease_GrantOn_dist`'s premises (the request `(ttl, 0)`) and an attempt's token
fact give the entry's precondition at member `mid`; its reply gives the axiom's post there. -/
theorem etcdLeaseGrantSpecVOn_D (Γ : DistView) (mid : w64) (γR : ServerRaftNames) (hr : γR.raft.log = Γ.kv.rlog)
    (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (md : GrpcMd) (ttl : w64) (L₀ : List EntryModel)
    (n₀ : Nat) (Q : w64 → KVState → IProp GF) (Ψe : GoString → IProp GF)
    (hcapD : Γ.kv.lt.cap = true → sint.Z ttl = (leaseTTLCapNs / 10 ^ 9 : Nat)) :
    (□ ∀ d, Ψe d) ∗ tokAttV Γ.kv.rlog P om (auth.mdTokenOf md) ∗ srvReqLogLb γR L₀ ∗
        auth.authPubLbM (.on (Γ.au mid)) n₀ ∗ □ (∀ id : w64, writeAuD Γ.kv P (.leaseGrant id ttl) L₀ (Q id)) ⊢
      etcdLeaseGrantSpecVOn Γ mid md (ttl, W64 0) (grantPostD Γ mid P n₀ ttl Q) Ψe := by
  unfold etcdLeaseGrantSpecVOn
  iintro ⟨#HΨe, #Ha, #HL0, #Hn, #Hau⟩
  isplitr
  · iexact HΨe
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; exact hcapD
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
    iapply (kvAu1G_of_D Γ P om ho _ _ _ L₀ (Q id))
    iframe Ha
    simp only [opGrantD]
    iexact Hau'
  iintro %m %Hid Hlive ⟨%σ, HQ, -⟩ Hc
  unfold grantPostD
  iframe Hlive
  isplitr
  · ipureintro; exact Hid
  isplitl [HQ]
  · iexists σ; iexact HQ
  iexists n₀
  iframe Hn
  isplitr
  · ipureintro; exact Nat.le_refl _
  iapply (leaseCheckD_of_V (Γ.au mid) Γ.kv.rlog P om ho _ n₀ _)
  iframe Ha Hc

/-- **The `authd` revocation post at member `mid`** (`Lease_RevokeOn_dist`'s, at the reply's model; the write check
at the member the client's endpoints `eps` reach). -/
def revokePostD [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames) (mid : w64)
    (P : Option GoString) (n₀ : Nat) (id : w64) (L₀ : List EntryModel) (Q : KVState → IProp GF)
    (_m : LeaseRevokeRespM) : IProp GF :=
  iprop(servedBy eps Γ mid -∗ (∃ σ : KVState, Q σ) ∗ writeCheckedD eps Γ γR P (irrLeaseRevoke id) L₀ ∗
    ∃ n : Nat, ⌜n₀ ≤ n⌝ ∗ auth.authPubLbM (.on (Γ.au mid)) n ∗
      leaseCheckD (Γ.au mid) P n (fun _ => iprop(True)))

/-- **Client side of `LeaseRevoke`**: `Lease_RevokeOn_dist`'s premises and an attempt's token fact give the entry's
precondition at member `mid`; its reply gives the axiom's post there. -/
theorem etcdLeaseRevokeSpecVOn_D [NetProtoGS] (eps : List GoString) (Γ : DistView) (mid : w64)
    (γR : ServerRaftNames) (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om)
    (md : GrpcMd) (id : w64) (L₀ : List EntryModel) (n₀ : Nat) (Q : KVState → IProp GF)
    (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ tokAttV Γ.kv.rlog P om (auth.mdTokenOf md) ∗ srvReqLogLb γR L₀ ∗
        auth.authPubLbM (.on (Γ.au mid)) n₀ ∗ writeAuD Γ.kv P (.leaseRevoke id) L₀ Q ⊢
      etcdLeaseRevokeSpecVOn Γ mid md id (revokePostD eps Γ γR mid P n₀ id L₀ Q) Ψe := by
  unfold etcdLeaseRevokeSpecVOn writeAuD
  iintro ⟨#HΨe, #Ha, #HL0, #Hn, #Hau⟩
  isplitr
  · iexact HΨe
  iexists n₀
  iframe Hn
  iexists (fun σ => iprop(Q σ ∗
    writeGrantG Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrLeaseRevoke id) L₀ σ)), L₀
  isplitr
  · rw [← hr]; iunfold srvReqLogLb at HL0; iexact HL0
  isplitl []
  · iapply (kvAu1G_of_D Γ P om ho _ _ _ L₀ Q)
    iframe Ha
    simp only [opGrantD]
    iexact Hau
  iintro %m ⟨%σ, HQ, #Hg⟩ Hc
  unfold revokePostD
  iintro Hs
  isplitl [HQ]
  · iexists σ; iexact HQ
  isplitl [Hs]
  · iapply (writeCheckedD_of_GL eps Γ γR hr P _ L₀ σ mid)
    iframe Hs Hg
  iexists n₀
  iframe Hn
  isplitr
  · ipureintro; exact Nat.le_refl _
  iapply (leaseCheckD_of_V (Γ.au mid) Γ.kv.rlog P om ho _ n₀ _)
  iframe Ha Hc

end leaseW

end authon
end etcd_dist
end EtcdGrove
end Perennial
