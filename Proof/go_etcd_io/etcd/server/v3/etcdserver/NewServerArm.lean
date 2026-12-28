/- Lean-first (no Rocq counterpart).

**The one `NewServer` triple's proved cases and its gated law** (the one-spec plan's M2, step 1,
`notes/etcd-one-spec-plan.md` §1.4): `dsProved κ ds`, the cases `NewServer.wp_proof` proves from the cores
(`(solo, fresh)`: `wp_proofGAtA`; `(solo, stopped)`: `wp_proofRG`), and `NewServer.arm.law κ ds`, the
case itself, which the proof takes for the other cases (`(solo, crashed)`, `(gen, _)`) as the hypothesis `hU`. A
solo caller discharges `hU` vacuously (`dsProved_solo_fresh`, `dsProved_solo_stopped`); the case `(gen, stopped)`
is proved (`NewServer.arm_law_gen_stopped`: its directory is `False`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServer

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section law
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The cases the cores prove** (§1.4): a solo caller's first start and graceful restart. -/
def dsProved : SrvCustody GF → DirState → Prop
  | .solo, .fresh _ => True
  | .solo, .stopped _ => True
  | _, _ => False

theorem dsProved_solo_fresh (ctxs : List (List w8)) :
    dsProved (GF := GF) .solo (.fresh ctxs) := trivial

theorem dsProved_solo_stopped (w : DirImage) :
    dsProved (GF := GF) .solo (.stopped w) := trivial


/-- **The gated law** (§1.4): the case `(κ, ds)` of the one triple, which `NewServer.wp_proof` takes where
`dsProved κ ds` fails (today `wp_proofC`'s window and theorem A's `hNS`). -/
abbrev NewServer.arm.law (κ : SrvCustody GF) (ds : DirState)
    (Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → Prop := bootCfgFresh) : Prop :=
  NewServer.specCase (GF := GF) (hG := hG) κ ds Fr

/-- A stopped image is never in the generation's keep slot: the directory predicate is `False`. -/
theorem srvMemberDir_gen_stopped (X : SrvKeepCtx) (L : GooseLocalGS GF) (γph γt : GName) (kr : SrvKeepKey GF)
    (KbL KbcL : GooseLocalGS GF → SrvKN GF → IProp GF) (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString)
    (w : DirImage) :
    srvMemberDir (GF := GF) (.gen X L γph γt kr KbL KbcL) γ ρ id dd (.stopped w) ⊢ False := by
  unfold srvMemberDir; exact .rfl

/-- **The gated law at `(gen, stopped)`** (hNS H1, 2026-12-07): no run keeps a stopped image, the directory is `False`;
so theorem A's `hNS` is its two other `gen` cases, `hNSF` (`fresh`) and `hNSC` (`crashed`). -/
theorem NewServer.arm_law_gen_stopped (X : SrvKeepCtx) (L : GooseLocalGS GF) (γph γt : GName) (kr : SrvKeepKey GF)
    (KbL KbcL : GooseLocalGS GF → SrvKN GF → IProp GF) (w : DirImage)
    {Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → Prop} :
    NewServer.arm.law (GF := GF) (hG := hG) (.gen X L γph γt kr KbL KbcL) (.stopped w) Fr := by
  intro cfg U γ id ρ E₀ N γn dir m γl γa R _
  iintro %Φ ⟨-, -, -, -, Hdir, -⟩ _
  iexfalso
  iapply srvMemberDir_gen_stopped X L γph γt kr KbL KbcL γ ρ id cfg.DataDir' w
  iexact Hdir

end law

end EtcdGrove
end Perennial

end
