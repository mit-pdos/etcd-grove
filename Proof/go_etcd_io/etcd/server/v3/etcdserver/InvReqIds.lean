/-
**The server's request-id machinery, sealed** (the one-`NewServer`-spec plan's M1, `notes/etcd-one-spec-plan.md`
§2.3 and "M1 decisions 2", 2026-12-06). Lean-first.

`srvReqIds ρ E₀ id` (sealed): the member's share of the cluster's claims, idutil's `idutil.idMember` at the member's
key `E₀.γs.slog`, its prefix `idPfxOf id` and the server's claimers' facts `srvFloorFacts`, with the request path's
rows (`srvPropMint`, `srvRdCtxInv`). `NewServer`'s request-id conjunct. Intro and elimination laws
(`srvReqIds_intro`, `srvReqIds_elim`).
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.idutil.IdMember
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer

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
request path's proposal mint and read contexts. -/
@[no_expose] def srvReqIds (ρ : ReqNames) (E₀ : apply.AEnv GF) (id : w64) : IProp GF :=
  iprop(idutil.idMember ρ.ids E₀.γs.slog (idPfxOf (W16 (uint.Z id))) srvFloorFacts ∗
    srvPropMint ρ.rd.raft ρ.ids ∗ srvRdCtxInv ρ.rd.raft ρ.ids.issued)

/-- **`srvReqIds`'s introduction** from today's pieces (the producers' rows). -/
theorem srvReqIds_intro (ρ : ReqNames) (E₀ : apply.AEnv GF) (id : w64)
    (hp : ρ.ids.pfx = idPfxOf (W16 (uint.Z id))) :
    idClusterInv ρ.ids.issued ρ.ids.cnt ρ.ids.wn ρ.ids.fs ρ.ids.gen srvFloorFacts ∗
      idPfxInv ρ.ids.gen ρ.ids.pfx ∗ idKeyFactAt ρ.ids.fs ρ.ids.key E₀.γs.slog ∗ idNoZero ρ.ids ∗
      idShare ρ.ids ∗ idWaitTok ρ.ids ∗ srvPropMint ρ.rd.raft ρ.ids ∗ srvRdCtxInv ρ.rd.raft ρ.ids.issued ⊢
    srvReqIds ρ E₀ id := by
  unfold srvReqIds
  iintro ⟨Hc, Hpf, Hk, Hz, Hs, Hw, Hm, Hr⟩
  iframe Hm Hr
  iapply (idutil.idMember_intro ρ.ids E₀.γs.slog (idPfxOf (W16 (uint.Z id))) srvFloorFacts hp)
  iframe

/-- **`srvReqIds`'s elimination** to today's pieces (`NewServer`'s `Hidc`, `Hpfxi`, `Hidk`, `HNZ0`, `Hids`, `Hwtok`,
`Hpmint`, `Hrdctx` and the premise on `ρ.ids.pfx`). -/
theorem srvReqIds_elim (ρ : ReqNames) (E₀ : apply.AEnv GF) (id : w64) :
    srvReqIds ρ E₀ id ⊢
      ⌜ρ.ids.pfx = idPfxOf (W16 (uint.Z id))⌝ ∗
      idClusterInv ρ.ids.issued ρ.ids.cnt ρ.ids.wn ρ.ids.fs ρ.ids.gen srvFloorFacts ∗
      idPfxInv ρ.ids.gen ρ.ids.pfx ∗ idKeyFactAt ρ.ids.fs ρ.ids.key E₀.γs.slog ∗ idNoZero ρ.ids ∗
      idShare ρ.ids ∗ idWaitTok ρ.ids ∗ srvPropMint ρ.rd.raft ρ.ids ∗ srvRdCtxInv ρ.rd.raft ρ.ids.issued := by
  unfold srvReqIds
  iintro ⟨Hm, Hp, Hr⟩
  iframe Hp Hr
  iapply (idutil.idMember_elim ρ.ids E₀.γs.slog _ srvFloorFacts)
  iexact Hm

end defs

end EtcdGrove
end Perennial

end
