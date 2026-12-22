/- Lean-first (no Rocq counterpart).

# `etcd/dist/client`: the auth workload's shares (#50 F7 S12, `notes/etcd-dist-f7.md`, "Handoff W-6")

The shares the auth class's start hands its machines, at the global ghost state (`[Gg : GooseGlobalGS]`):
`wlShare`'s and `wlNodeShare`'s kind-5 arms (`client/Shares.lean`; F7 S13 and S14), given by `dist/StartAuth.lean`'s
`etcd_startAuth`:
- `authShare eps ns`: the orchestrator's, `RunAuth.spec`'s precondition but its machine-local parts (an auth-on view
  `Γ` with distinct auth names, the raft names `γR` tied to `Γ`'s requested log, a start state `σ₀` with no change;
  every member's `leaseMember`, the KV invariant `kvInv`, the empty log's lower bound, the client halves `etcdKV`
  and `authHistView`, and `principalsShare` at the members' client addresses `eps` and the principal machines `ns`);
- `authLeaseShare eps`: the authLease orchestrator's, `RunAuthLease.spec`'s precondition but its machine-local
  parts (`wlShare`'s kind-6 arm, given by `etcd_startAuthLease`);
- `authAdminShare eps`: the authAdmin orchestrator's (`wlShare`'s kind-12 arm; #101 item 6), `RunAuthAdmin.spec`'s
  precondition but its machine-local parts: `authShare`'s without the principals' share (authAdmin has no client
  machine);
- `authNodePre addr eps`: principal machine `addr`'s, `nodeAuthPre` without its level token and pure machine facts
  (`nodeAuthPre_of`), at the members' client addresses **not rotated** (`NodeMain`'s auth arm hands its `eps` to
  `principalOp` unrotated, where `NodeMain.spec` gives the share at `rotateL eps c`: W-6's rotation item).
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthLeaseCellBoot

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.PrincipalWire
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.LeaseDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
open etcd_dist etcd_dist.authd
open github_com.mit_pdos.etcd_grove.examples.lib.remote

section shares
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext] [GoLocalContext] [go.Semantics]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

/-- **The auth workload's orchestrator share** (see the file header). -/
def authShare (eps ns : List GoString) : IProp GF :=
  iprop(∃ (Γ : DistView) (γR : ServerRaftNames) (σ₀ : KVState),
    ⌜Γ.auth = true ∧ γR.raft.log = Γ.kv.rlog ∧ (∀ a b : w64, Γ.au a = Γ.au b → a = b) ∧
      (∀ cs ∈ σ₀.changes, cs = [])⌝ ∗
    ([∗list] a ∈ eps, leaseMember (Gg := Gg) Γ a) ∗ kvInv γR Γ.kv ∗ srvReqLogLb γR [] ∗
    etcdKV Γ.kv σ₀ ∗ authHistView Γ.kv [srvAuthSt0] ∗ principalsShare (Gg := Gg) Γ γR eps ns)

/-- **The authLease workload's orchestrator share** (`wlShare`'s kind-6 arm, given by `dist/StartAuth.lean`'s
`etcd_startAuthLease`): `RunAuthLease.spec`'s precondition but its machine-local parts (an auth-on view `Γ` at the
revocable lease mode with distinct auth and lessor names, the raft names `γR` tied to `Γ`'s requested log, a start
state `σ₀` without `a/x`; every member's `leaseMember`, the KV invariant `kvInv`, the empty log's lower bound and
the initial cell resources and `authHistView`). No principal machines: authLease has none. -/
def authLeaseShare (eps : List GoString) : IProp GF :=
  iprop(∃ (Γ : DistView) (γR : ServerRaftNames) (σ₀ : KVState),
    ⌜Γ.auth = true ∧ Γ.kv.lm = .revocable ∧ γR.raft.log = Γ.kv.rlog ∧ (∀ a b : w64, Γ.au a = Γ.au b → a = b) ∧
      (∀ a b : w64, Γ.ls a = Γ.ls b → a = b) ∧ mvcc.findKey go!"a/x" σ₀.kvs = none⌝ ∗
    ([∗list] a ∈ eps, leaseMember (Gg := Gg) Γ a) ∗ kvInv γR Γ.kv ∗ srvReqLogLb γR [] ∗
    etcd_authlease.cellStart Γ.kv σ₀ ∗ authHistView Γ.kv [srvAuthSt0])

/-- **The authAdmin workload's orchestrator share** (see the file header): `authShare`'s, without
`principalsShare`. -/
def authAdminShare (eps : List GoString) : IProp GF :=
  iprop(∃ (Γ : DistView) (γR : ServerRaftNames) (σ₀ : KVState),
    ⌜Γ.auth = true ∧ γR.raft.log = Γ.kv.rlog ∧ (∀ a b : w64, Γ.au a = Γ.au b → a = b) ∧
      (∀ cs ∈ σ₀.changes, cs = [])⌝ ∗
    ([∗list] a ∈ eps, leaseMember (Gg := Gg) Γ a) ∗ kvInv γR Γ.kv ∗ srvReqLogLb γR [] ∗
    etcdKV Γ.kv σ₀ ∗ authHistView Γ.kv [srvAuthSt0])

/-- **A principal machine's share** (see the file header). -/
def authNodePre (addr : GoString) (eps : List GoString) : IProp GF :=
  iprop(∃ (Γ : DistView) (γR : ServerRaftNames),
    ⌜Γ.auth = true ∧ ∀ a b : w64, Γ.au a = Γ.au b → a = b⌝ ∗
    membersAt (Gg := Gg) eps Γ ∗ svcAddr (Gg := Gg) (principalSvcG (Gg := Gg) Γ γR eps) addr)

end shares

section onMachine
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [go_etcd_io.raft.v3.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

/-- **`nodeAuthPre` from the principal machine's share** and the machine's level token, at the boot's pure facts
(as `nodeWatchPre_of`). -/
theorem nodeAuthPre_of (addr : GoString) (eps : List GoString) (hV : Nonempty (WEnv GF))
    (htb : threadBound GF ≤ 2 ^ 30) (hpl : plainEndpoints eps)
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) :
    levelTok 0 ∗ authNodePre (Gg := hG.goose_globalGS) addr eps ⊢ nodeAuthPre addr eps := by
  iintro ⟨Hlt, Hw⟩
  iunfold authNodePre at Hw
  icases Hw with ⟨%Γ, %γR, %Hp, #Hm, #Ha⟩
  iunfold nodeAuthPre
  iframe Hlt
  iexists Γ, γR
  isplitr
  · ipureintro; exact ⟨Hp.1, Hp.2, hV, htb, hpl, hAs⟩
  isplitl []
  · iexact Hm
  · iexact Ha

end onMachine

end etcd_dist_client
end EtcdGrove
end Perennial

end
