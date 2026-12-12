/-
**The server's request-id machinery, sealed** (the one-`NewServer`-spec plan's M1, `notes/etcd-one-spec-plan.md`
§2.3 and "M1 decisions 2", 2026-12-06). Lean-first.

`srvReqIds ρ E₀ id` (sealed): the member's share of the cluster's claims, idutil's `idutil.idMember` at the member's
key `E₀.γs.slog`, its prefix `idPfxOf id` and the server's claimers' facts `srvFloorFacts`, with the request path's
rows (`srvPropMint`, `srvRdCtxInv`). `NewServer`'s request-id conjunct. Intro and elimination laws
(`srvReqIds_intro`, `srvReqIds_intro_nr`, `srvReqIds_elim`). (#90, the promise ghost's S6, ruling S6-b (i)) In a revocable
deployment it also holds the member's registration right as the claims' spender (`spRight`).
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.idutil.IdMember
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseTimeInv

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The member `id`'s request-id machinery** (sealed; §2.3): its share of the cluster's claims at its prefix, its
key's facts at the store's committed log `E₀.γs.slog` and the server's claimers' facts (`idutil.idMember`), and the
request path's proposal mint and read contexts, and (#90, S6-b (i)) in a revocable deployment its right to register as
the spender of the claims that name it (`spRight`, `notes/lease-promise-ghost-s6.md` §1.3). -/
@[no_expose] def srvReqIds (ρ : ReqNames) (E₀ : apply.AEnv GF) (id : w64) : IProp GF :=
  iprop(idutil.idMember ρ.ids E₀.γs.slog (idPfxOf (W16 (uint.Z id))) srvFloorFacts ∗
    srvPropMint ρ.rd.raft ρ.ids ∗ srvRdCtxInv ρ.rd.raft ρ.ids.issued ∗
    (⌜ρ.rd.kv.lm = .revocable⌝ -∗ spRight ρ.rd.kv id))

/-- **`srvReqIds`'s introduction** from today's pieces (the producers' rows) and the registration right, which a
revocable deployment's producer takes from the allocation (`spRight`). -/
theorem srvReqIds_intro (ρ : ReqNames) (E₀ : apply.AEnv GF) (id : w64)
    (hp : ρ.ids.pfx = idPfxOf (W16 (uint.Z id))) :
    idClusterInv ρ.ids.issued ρ.ids.cnt ρ.ids.wn ρ.ids.fs ρ.ids.gen srvFloorFacts ∗
      idPfxInv ρ.ids.gen ρ.ids.pfx ∗ idKeyFactAt ρ.ids.fs ρ.ids.key E₀.γs.slog ∗ idNoZero ρ.ids ∗
      idShare ρ.ids ∗ idWaitTok ρ.ids ∗ srvPropMint ρ.rd.raft ρ.ids ∗ srvRdCtxInv ρ.rd.raft ρ.ids.issued ∗
      (⌜ρ.rd.kv.lm = .revocable⌝ -∗ spRight ρ.rd.kv id) ⊢
    srvReqIds ρ E₀ id := by
  unfold srvReqIds
  iintro ⟨Hc, Hpf, Hk, Hz, Hs, Hw, Hm, Hr, Hsp⟩
  iframe Hm Hr Hsp
  iapply (idutil.idMember_intro ρ.ids E₀.γs.slog (idPfxOf (W16 (uint.Z id))) srvFloorFacts hp)
  iframe

/-- **`srvReqIds`'s introduction outside a revocable deployment** (#90, S6): the registration right is vacuous there
(every producer today: the crash deployments' members run at lease mode `.none`, `memberClOk`). -/
theorem srvReqIds_intro_nr (ρ : ReqNames) (E₀ : apply.AEnv GF) (id : w64)
    (hp : ρ.ids.pfx = idPfxOf (W16 (uint.Z id))) (hlm : ρ.rd.kv.lm ≠ .revocable) :
    idClusterInv ρ.ids.issued ρ.ids.cnt ρ.ids.wn ρ.ids.fs ρ.ids.gen srvFloorFacts ∗
      idPfxInv ρ.ids.gen ρ.ids.pfx ∗ idKeyFactAt ρ.ids.fs ρ.ids.key E₀.γs.slog ∗ idNoZero ρ.ids ∗
      idShare ρ.ids ∗ idWaitTok ρ.ids ∗ srvPropMint ρ.rd.raft ρ.ids ∗ srvRdCtxInv ρ.rd.raft ρ.ids.issued ⊢
    srvReqIds ρ E₀ id := by
  iintro ⟨Hc, Hpf, Hk, Hz, Hs, Hw, Hm, Hr⟩
  iapply (srvReqIds_intro ρ E₀ id hp)
  iframe
  iintro %h
  exact absurd h hlm

/-- **`srvReqIds`'s elimination** (with the registration right, pg14: the `NewServer` forms take it, `"Hsp"`) to today's pieces (`NewServer`'s `Hidc`, `Hpfxi`, `Hidk`, `HNZ0`, `Hids`, `Hwtok`,
`Hpmint`, `Hrdctx` and the premise on `ρ.ids.pfx`). -/
theorem srvReqIds_elim (ρ : ReqNames) (E₀ : apply.AEnv GF) (id : w64) :
    srvReqIds ρ E₀ id ⊢
      ⌜ρ.ids.pfx = idPfxOf (W16 (uint.Z id))⌝ ∗
      idClusterInv ρ.ids.issued ρ.ids.cnt ρ.ids.wn ρ.ids.fs ρ.ids.gen srvFloorFacts ∗
      idPfxInv ρ.ids.gen ρ.ids.pfx ∗ idKeyFactAt ρ.ids.fs ρ.ids.key E₀.γs.slog ∗ idNoZero ρ.ids ∗
      idShare ρ.ids ∗ idWaitTok ρ.ids ∗ srvPropMint ρ.rd.raft ρ.ids ∗ srvRdCtxInv ρ.rd.raft ρ.ids.issued ∗
      (⌜ρ.rd.kv.lm = .revocable⌝ -∗ spRight ρ.rd.kv id) := by
  unfold srvReqIds
  iintro ⟨Hm, Hp, Hr, Hsp⟩
  iframe Hp Hr Hsp
  iapply (idutil.idMember_elim ρ.ids E₀.γs.slog _ srvFloorFacts)
  iexact Hm

end defs

end EtcdGrove
end Perennial

end
