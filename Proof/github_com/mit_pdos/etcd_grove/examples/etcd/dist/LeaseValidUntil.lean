/-
**Lease promises in real time** (#90 S5, 2026-12-07; coordinator-E #90 7468010031): `validUntil Γ L g X`, the
keys of lease `L` stay until real time `X` unless a client revokes it. Since 2026-12-08 (ledger, "the client's
promise vocabulary is the KV level's, per id"; review 7503765041, item 3) it is **defined** as the KV level's
`validUntilK Γ.kv L X` (`InvRequest.lean`), the promises the server's expiry evidence `expiryEvK` speaks of: at the
revocable mode (every law here takes `Γ.kv.lm = .revocable`) a lease id is granted at most once in the cluster's
whole history (`kvGrantIds`: the log's grant ids are distinct, generated ids of distinct prefixes, `kvPfxOk`, never a
client's, `EtcdServer.LeaseGrant.spec`'s `id0 = 0`), so a grant is its id and `g` (the grant's ordinal among the
grants of `L`, always `0` there) does not index the promise. `g` stays in the vocabulary for the revoke right
(`revokeTok Γ L g`), which indexes nothing either since D3 (2026-12-11): it is the KV level's `revokeTokK Γ.kv L`.
Persistent.
`promiseUntil τ0 t`: the promise of a grant or renewal answering TTL `t` (seconds) to a request sent at real time
`τ0` or later, `τ0 + t·10⁹/(1+ρ)` (nanoseconds). Defs tier; Lean-first.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DistViewDef
public import Perennial.GooseLang.Ext.Clock.Specs
public import GooseLang.Ext.Clock.RealTime
public import Perennial.Ghost.Token

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Clock

/-- A grant's or renewal's promise: a request sent at `τ0` or later, answered with TTL `t` seconds. -/
def promiseUntil (τ0 : Rat) (t : w64) : Rat := τ0 + (sint.Z t : Rat) * 1000000000 / (1 + rho)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The keys of lease `L` stay until real time `X`** (see the file header): the KV level's `validUntilK`, by
definition (`g` does not index it: at `.revocable` an id is granted once). -/
def validUntil (Γ : DistView) (L : w64) (_g : Nat) (X : Rat) : IProp GF := validUntilK Γ.kv L X

instance validUntil_persistent (Γ : DistView) (L : w64) (g : Nat) (X : Rat) :
    Persistent (validUntil (GF := GF) Γ L g X) := by
  unfold validUntil; infer_instance

end defs

section tok
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The revoke right of lease `L`'s grant `g`** (coordinator-E #90 7469419173; per grant, phase-2 decision 1):
exclusive (`revokeTok_exclusive`), minted by that grant's success, consumed by `Revoke`'s spec; while a client holds
it, no client has revoked grant `g`, so its keys go only by expiry: `KeepAliveOnce`'s not-found arm and the `own/k`
law hold under `revokeTok Γ L g -∗ …`. (#90 D3, coordinator-E #84 7637848599) **By definition the KV level's
`revokeTokK Γ.kv L`**, which the server mints at the grant's commit (`grantOutK`, `gsInvK`'s `rt` authority): until
then it was `token (Γ.rt L g)`, and every start sets `Γ.rt` to a constant, so two grants' rights were one token and
`grantPromise.law`'s post was unsatisfiable after a second grant (`notes/lease-stage-b.md`, "D3"). `g` indexes nothing:
at `.revocable` an id is granted once (`kvGrantIds_nodup`). -/
def revokeTok (Γ : DistView) (L : w64) (_g : Nat) : IProp GF := revokeTokK Γ.kv L

open Iris.ProofMode in
/-- (`revokeTokK_exclusive`'s proof: that theorem takes raft's `Assumptions`, which this section does not have.) -/
theorem revokeTok_exclusive (Γ : DistView) (L : w64) (g : Nat) :
    ⊢ revokeTok (GF := GF) Γ L g -∗ revokeTok Γ L g -∗ False := by
  unfold revokeTok revokeTokK
  iintro H1 H2
  ihave %Hne := ghostMapElem_ne Γ.kv.rt L L (DFrac.own 1) _ _ $$ H1 H2
  exact absurd rfl Hne

/-- **Lease `L` was granted, once** (coordinator-E #84 7550084672; ledger 2026-12-09, "lease-timing's
`grantPromise.law` mints `grantedOnce`"): `grantPromise.law`'s success mints it at `.revocable`, where an id is
granted once (`kvGrantIds`); no law consumes it, so a holder that keeps it knows that no later grant returns `L`
again. (#90 D3) By definition the KV level's `grantedOnceK Γ.kv L` (the token named at `γk.lt.go`, minted at the
grant's commit, S8), no longer at `Γ.kv.lp`, which nothing minted: written out here (`grantedOnce_eq_K`), since
`grantedOnceK` is stated over the heap's instance. -/
def grantedOnce (Γ : DistView) (L : w64) : IProp GF :=
  iprop(∃ γt : GName, L ↪[Γ.kv.lt.go]□ γt ∗ token γt)

open Iris.ProofMode in
theorem grantedOnce_excl (Γ : DistView) (L : w64) :
    grantedOnce (GF := GF) Γ L ∗ grantedOnce Γ L ⊢ False := by
  unfold grantedOnce
  iintro ⟨⟨%γ1, H1, T1⟩, ⟨%γ2, H2, T2⟩⟩
  ihave %h := ghostMapElem_agree L Γ.kv.lt.go DFrac.discard DFrac.discard γ1 γ2 $$ H1 H2
  subst h
  iapply token_exclusive γ1 $$ T1 T2

instance grantedOnce_timeless (Γ : DistView) (L : w64) : Timeless (grantedOnce (GF := GF) Γ L) := by
  unfold grantedOnce; infer_instance

end tok

section tokK
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- (#90 D3) `grantedOnce` is the KV level's `grantedOnceK` (`EtcdServer.LeaseGrant.spec`'s). -/
theorem grantedOnce_eq_K (Γ : DistView) (L : w64) : grantedOnce (GF := GF) Γ L = grantedOnceK Γ.kv L := rfl

/-- (#90 D3) `revokeTok` is the KV level's `revokeTokK`. -/
theorem revokeTok_eq_K (Γ : DistView) (L : w64) (g : Nat) : revokeTok (GF := GF) Γ L g = revokeTokK Γ.kv L := rfl

end tokK

/-- (#90 D3) The client's promise bound is the KV level's. -/
theorem promiseUntil_eq_K (τ0 : Rat) (t : w64) : promiseUntil τ0 t = promiseUntilK τ0 t := by
  unfold promiseUntil promiseUntilK; push_cast; try rfl

end etcd_dist
end EtcdGrove
end Perennial
