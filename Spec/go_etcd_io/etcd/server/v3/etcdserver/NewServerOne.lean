/- Lean-first (no Rocq counterpart).

**DRAFT (the one-spec plan's M0, `notes/etcd-one-spec-plan.md` §1.2 with the "M0 decisions"; agent OS-M0b,
2026-12-05): the one `NewServer` triple**, `NewServer.specOne`, over `MemberDir.lean`'s state, custody and bundles.
A definition only: no axiom asserts it, no proof proves it yet, nothing uses it (M2 makes it `NewServer.spec` and
proves it by cases). Beside `NewServer.lean`, not in it, so that `NewServer.lean`'s importers do not rebuild.

Against §1.2's text: `ds`'s first start carries the boot contexts (`fresh ctxs`, decision 4); `MemberDir.cfgOk` takes
`ρ` (decision 5); `bootstrap`'s contract stays a conjunct (`MemberDir.bootContract … ds`) until M2 (decision 5); the
frame `R` stays explicit (§1.5.2).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MemberDir

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`NewServer(cfg)`, one triple** (DRAFT): for the custody `κ` and the data directory's state `ds` (§1.1), in the
auth mode `on` and the compaction mode `cmp` that `srvModeOk` admits. The precondition: the environment, the
configuration, the bootstrap contract (until M2), the thread token, the data directory, raft's log invariant, the
request ids, the KV state, the lessor's and the auth names, the network and its lent frame `R`. On success: the built
part at the start point `dsStart ds A' D'` with the loop in `κ`'s keep mode, the served rows, the network, the lease
subsystem, the stop's keep and the directory's keep row `srvDirRun κ`; on error, `srvDirErr κ`. -/
abbrev NewServer.specOne : Prop :=
  ∀ (κ : SrvCustody GF) (ds : DirState) (on cmp : Bool)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64) (ρ : ReqNames)
    (E₀ : apply.AEnv GF) (N : Nat) (γn : NetNames GF) (dir : w64 → List GoString) (m : lease.Mode) (γl : GName)
    (γa : auth.AuthNames) (R : IProp GF),
  srvModeOk ds on cmp →
  {{ "#Henv" ∷ MemberDir.envOk ∗
     "#Hcfg" ∷ MemberDir.cfgOk cfg U γ id dir ρ on cmp m N ∗
     "#Hboot" ∷ MemberDir.bootContract R cfg U γ id N dir ds ∗
     "Htok" ∷ threadTok ∗
     "Hdir" ∷ srvMemberDir κ γ ρ id cfg.DataDir' ds ∗
     "#Hsrl" ∷ srvRaftLogInv ρ.rd.raft ∗
     "Hids" ∷ MemberDir.reqIds ρ E₀ id ∗
     "Hkv" ∷ MemberDir.kvMember on ρ E₀ ∗
     "Hlease" ∷ MemberDir.lessorFresh γl ∗
     "Hauth" ∷ MemberDir.authNamesFresh on γa ∗
     "Hnet" ∷ MemberDir.memberNet γn γ id dir ∗ "HR" ∷ R }}
    (App (Val (@! NewServer)) (Val #cfg))
  {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err); R ∗ (
      (⌜srv = null ∧ err ≠ GoInterface.nil⌝ ∗ threadTok ∗ srvDirErr κ) ∨
      ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
        ∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (γrn : RNNames GF)
          (b : GoInterface) (γk : GName) (τ : SrvTr GF) (at₀ : w64) (A' : List EntryModel) (D' : backend.Data),
          ⌜envAgree E E₀ ∧ E.authOn = on ∧ (on = true → E.authMode = .on γa) ∧
            mvcc.api.mvccLeases E.γ = γl ∧ dsStart ds A' D'⌝ ∗
          MemberDir.srvBuiltS on γa srv γA ci TM E ρ E₀ id γn γk γrn b at₀ A' N
            (rnWalTokLM κ.keeps γrn (srvRAddr srv)) ∗
          MemberDir.srvServed srv E cfg on ∗
          MemberDir.memberNetUp γn srv id τ ∗
          MemberDir.srvLeaseRun on srv E m γ.vs D' ∗
          srvStop.keep srv cfg E γrn γk ∗
          srvDirRun κ γ id cfg.DataDir' γrn) }}

end spec

end EtcdGrove
end Perennial

end
