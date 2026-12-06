/- Lean-first (no Rocq counterpart).

**The one `NewServer` triple's proof** (the one-spec plan's M2, step 2, `notes/etcd-one-spec-plan.md` §1.4):
`NewServer.wp_proof … κ ds on cmp hU : NewServer.specCase κ ds on cmp`, by cases on the custody and the data
directory's state (Go's `haveWAL` branches):
- `(solo, fresh ctxs)`: the first start's core `NewServer.specGAtA` (the hypothesis `hF`, `NewServer.wp_proofGAtA`'s),
  behind the bundles' elim laws;
- `(solo, stopped w)`: the graceful restart's core `NewServer.specRAt` (the hypothesis `hR`, `NewServer.wp_proofRG`'s),
  with `MemberDir.restartKV_nil` at an empty applied log;
- `(gen, stopped _)`: the directory predicate is `False`;
- `(solo, crashed _)`, `(gen, fresh _)`, `(gen, crashed _)`: the gated law `hU` (`NewServer.arm.law`, `dsProved` fails).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerArm
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerRAt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthCompRows

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- A stopped image is never in the generation's keep slot: the directory predicate is `False`. -/
theorem srvMemberDir_gen_stopped (X : SrvKeepCtx) (L : GooseLocalGS GF) (γph γt : GName) (kr : SrvKeepKey GF)
    (KbL KbcL : GooseLocalGS GF → SrvKN GF → IProp GF) (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString)
    (w : DirImage) :
    srvMemberDir (GF := GF) (.gen X L γph γt kr KbL KbcL) γ ρ id dd (.stopped w) ⊢ False := by
  unfold srvMemberDir; exact .rfl

/-- **The cases outside `dsProved`**: the gated law, but at `(gen, stopped)`, where the directory is `False`. -/
theorem NewServer.wp_proof_gated (κ : SrvCustody GF) (ds : DirState) (on cmp : Bool)
    (hn : ¬ dsProved κ ds) (hU : ¬ dsProved κ ds → NewServer.arm.law (GF := GF) (hG := hG) κ ds on cmp) :
    NewServer.specCase (GF := GF) (hG := hG) κ ds on cmp := by
  cases κ with
  | solo =>
    cases ds with
    | fresh ctxs => exact absurd (dsProved_solo_fresh ctxs) hn
    | stopped w => exact absurd (dsProved_solo_stopped w) hn
    | crashed w => exact hU hn
  | gen X L γph γt kr KbL KbcL =>
    cases ds with
    | fresh ctxs => exact hU hn
    | crashed w => exact hU hn
    | stopped w =>
      intro cfg U γ id ρ E₀ N γn dir m γl γa R _
      iintro %Φ Hpre _
      iNamed Hpre
      iexfalso
      iapply srvMemberDir_gen_stopped X L γph γt kr KbL KbcL γ ρ id cfg.DataDir' w
      iexact Hdir

end proof

end EtcdGrove
end Perennial

end
