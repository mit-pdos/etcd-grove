/- Lean-first (no Rocq counterpart).

**C2's laws, proved** (#84 part 2 C2, 2026-12-07; `AuthOnKVLaws.lean`'s header): since `writeGrantG` gives the
requested log's lower bound at the grant's prefix (C2 option (i)), the auth-on write entries' member specs are the
member's own (`client.etcd{Put,Delete,Txn}SpecOn`, `client.etcdLease{Grant,Revoke}SpecOn`), and the two laws are the
member's run contracts at auth on:

* `Serve_dist.kvWriteC2_law_holds`: `client.etcd_kvRunOksM` with no watch list (`wl := none`), the store's mode the
  member's (`isServerReqM_au`: `ρ.kv.au = E.authOn = true`), each spec weakened to its auth-on text
  (`etcd…SpecM_true`, `etcd…SpecMWl_none`).
* `Serve_dist.leaseWriteC2_law_holds`: `client.etcd_leaseRunOks_on` (the run-contract part of
  `etcd_lease_auth_served_on`), its two methods.
* `Serve_dist.authnPos_law_holds` (#84 part 2 authnPos, 2026-12-08): `client.etcd_authenticateHandlerOkMdP`, the
  member's `Authenticate` handler at the positive-index spec, `authon.etcdAuthenticateSpecLMd`'s text.

A linking module (it applies linked results): CLAUDE.md "Import tiers".
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnKVLaws
public import Proof.go_etcd_io.etcd.client.v3.Results
public import Proof.go_etcd_io.etcd.client.v3.AuthnServedOn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt] [HasExt idIssueExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **C2's law holds** (see the file header): `client.etcd_kvRunOksM` at an auth-on member. -/
theorem Serve_dist.kvWriteC2_law_holds : Serve_dist.kvWriteC2.law (GF := GF) := by
  intro p q s E ρ γr cid mid n il im iu hon HL
  rw [hon]
  iintro ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hq, #Hil, #Him, #Hiu, #Hb, #Hrp⟩
  ihave %hau := isServerReqM_au true s E ρ $$ Hsrv
  have K := client.etcd_kvRunOksM (GF := GF) p q s E ρ γr none cid mid n il im iu
    (fun h => by rw [hau] at h; cases h) HL (fun h => by rw [hau] at h; cases h)
  rw [hau] at K
  ihave #Hwl := kvWlIsM_on_none (GF := GF) hau ρ.kv
  rw [hau]
  ihave ⟨#H1, -, #H3, #H4, -⟩ := K $$ []
  · iframe #
    ipureintro; exact Hany
  ihave #H1' := grpcRunOkMd_mono _ _ _ _ _ (fun md o Φ Ψe =>
    (client.etcdPutSpecM_true (srvTLSId s) E ρ cid mid md o Φ Ψe).trans
      (client.etcdPutSpecMWl_none true (srvTLSId s) E ρ cid mid md o Φ Ψe)) $$ H1
  ihave #H3' := grpcRunOkMd_mono _ _ _ _ _ (fun md o Φ Ψe =>
    (client.etcdDeleteSpecM_true (srvTLSId s) E ρ cid mid md o Φ Ψe).trans
      (client.etcdDeleteSpecMWl_none true (srvTLSId s) E ρ cid mid md o Φ Ψe)) $$ H3
  ihave #H4' := grpcRunOkMd_mono _ _ _ _ _ (fun md t Φ Ψe =>
    (client.etcdTxnSpecM_true (srvTLSId s) E ρ γr cid mid md t Φ Ψe).trans
      (client.etcdTxnSpecMWl_none true (srvTLSId s) E ρ γr cid mid md t Φ Ψe)) $$ H4
  iintro !>
  iframe H1' H3' H4'

/-- **C2's law for the lease writes holds** (see the file header): `client.etcd_leaseRunOks_on`'s two methods. -/
theorem Serve_dist.leaseWriteC2_law_holds : Serve_dist.leaseWriteC2.law (GF := GF) := by
  intro ql pl s A lcid lmid E ρ γr il im iu γa hγa hlm hρ HL
  iintro ⟨#Pv, #Ps, #Hsrv, #Hsrd, #HNR, #Hq, #Hat, #Hil, #Him, #Hiu, #Hb, #Hrp⟩
  ihave #Hks := client.etcd_leaseRunOks_on ql pl s A lcid lmid E ρ γr il im iu γa hγa hlm hρ HL $$ []
  · iframe #
  simp only [client.etcdLeaseMethodsOn, client.etcdLeaseMethodsOnAt, pbLeaseGrantRequestT, pbLeaseGrantResponseT,
    pbLeaseRevokeRequestT, pbLeaseRevokeResponseT]
  ihave ⟨#H1, #Hks'⟩ := BigSepL.bigSepL_cons.1 $$ Hks
  ihave ⟨#H2, -⟩ := BigSepL.bigSepL_cons.1 $$ Hks'
  iintro !>
  isplitl []
  · iexact H1
  iexact H2

/-- **The `Authenticate` law holds** (#84 part 2 authnPos, 2026-12-08): `client.etcd_authenticateHandlerOkMdP`, the
member's handler at the spec whose continuation is told the reply's token is at a positive index
(`client.etcdAuthenticateSpecPMd`, the text of `authon.etcdAuthenticateSpecLMd`). The index is the consistent index
the entry's apply reads, its entry's index - 1 ≥ 1 (P1, P2: `EtcdServer.applyEntryNormal.spec`'s v3 arm), carried
to the reply by the token provider's `assign` contract (A′: `auth.authnCtx`, `auth.tokenProviderOkA`). -/
theorem Serve_dist.authnPos_law_holds :
    Serve_dist.authnPos.law (GF := GF) := by
  intro p s E ρ γr γa ast hγa
  have h := client.etcd_authenticateHandlerOkMdP (GF := GF) p s E ρ γr γa hγa ast
  unfold client.authnSlot at h
  refine h.trans (v3rpc.grpcHandlerOwnOkMd_spec_mono _ _ _ _ (fun md m Φ Ψe => ?_))
  unfold authon.etcdAuthenticateSpecLMd authon.etcdAuthenticateSpecWLMd client.etcdAuthenticateSpecPMd
    client.etcdAuthenticateSpecWPMd
  iintro H
  iexact H

end laws

end etcd_dist
end EtcdGrove
end Perennial
