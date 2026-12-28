/-
**`wal.Exist(cfg.WALDir())` before `NewServer`, on each start path** (#99 boot2, 2026-12-19). Lean-first (no Rocq
counterpart). A defs module: two laws, hypotheses of the dist member's boot until proved (a new helper proves them,
"a proof takes a linked lemma as a law", CLAUDE.md).

The approved program change f8b106da6e0 (`examples/etcd/dist/server/server.go`, `MainLogger`) reads
`restart := wal.Exist(cfg.WALDir())` between `serverConfig` and `etcdserver.NewServer(cfg)`, to run
`InitialCheck` at a restart (as etcd's embed does, `memberInitialized`). The member's configuration has a dedicated
WAL directory (`cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'`, `wal.bootRes`'s and `MemberDir.cfgOk`'s tie), so
`cfg.WALDir()` is it. Each law says that this extra call, with what the start hands `NewServer` for its data
directory, leaves that resource as it was: true of Go because `Exist` (`server/storage/wal/util.go:36-42`) only
reads: `fileutil.ReadDir(dir, WithExt(".wal"))` opens the directory, reads its names and closes it (or fails), and
changes no file, no name and no lock. `NewServer` itself makes the same call on the same resources
(`bootstrap.go:77`, after the two `TouchDirAll`s and `bootstrapSnapshot`, none of which touches the WAL's own
root), so the call the law adds is one `bootstrap` already proves over a part of the same resource
(`bootFs.walExist.law`, proved: `bootFs.walExist_law_holds`).

* `existBefore.fresh.law`: a first start outside the keep slot (`MainLogger.wp_proof`'s, `NewServer.specG_dist`'s
  `Hwdf`): the start's `wal.bootRes cfg`. `Exist` answers `false` (no WAL in the fresh area), as
  `bootFs.walExist.law` does of its part `bootFs.walPart`.
* `existBefore.dir.law`: a start through the one triple `NewServer.specCase κ ds` outside a crash image (the solo
  cases, the crash boot's `hNSF`): the data directory `srvMemberDir κ γ ρ id dd ds`, at its WAL directory
  `srvWalDirOf dd`, the custody's generation the caller's. The answer is not constrained.
* `NewServer.armE.law κ ds`: `specCase κ ds` with the Exist step before `NewServer`; the crash boot's crashed arm
  (`hNSC`) takes it in place of `NewServer.arm.law` (a crash image holds no share of the WAL area, walx 2026-12-19).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MemberDir
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootParts
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServer

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section law
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`wal.Exist(cfg.WALDir())` on a first start's areas, before `NewServer`** (see the file header): it answers
`false` and leaves `wal.bootRes cfg` as it was. -/
abbrev existBefore.fresh.law : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ wal.bootRes cfg }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #cfg.DedicatedWALDir'))
  {{ RET #false; wal.bootRes cfg }}

/-- **The custody's generation is the caller's** (#99 boot2, 2026-12-19): a `gen` custody's slot `srvKeepInv … L`
opens with `notCrashed` of `L`, so the Exist step at the generation needs the caller's local state to be `L`'s, up to
the go-local context (the dist instantiation `hG := ⟨G, atCtx L⟩`, `MemberCrashBoot.lean`). `solo`: nothing. -/
def SrvCustody.atHeap (κ : SrvCustody GF) : Prop :=
  match κ with
  | .solo => True
  | .gen _ L _ _ _ _ _ =>
      hG.goose_localGS = { L with goose_go_local_context := hG.goose_localGS.goose_go_local_context }

/-- **`wal.Exist(cfg.WALDir())` on the member's data directory, before `NewServer`, outside a crash image** (see
the file header; #99 boot2, 2026-12-19: restricted by walx's finding, `c99-walx.md`): with the directory
`NewServer.specCase κ ds` takes (`srvMemberDir`) in a state that is not a crash image, at a custody whose generation
is the caller's (`SrvCustody.atHeap`), at its WAL directory, it answers some `b` and leaves the directory as it was.
A crash image (`ds = .crashed w`) carries no share of the WAL area (`walAreaHeld`, which `wal.Exist.spec` takes;
`NewServerRAt.lean`'s `srvCrashImageAt_disk` takes it from the caller), so its Exist step is folded into the open
crashed arm instead (`NewServer.armE.law`). -/
abbrev existBefore.dir.law : Prop :=
  ∀ (κ : SrvCustody GF) (ds : DirState) (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString),
  (∀ w, ds ≠ .crashed w) → κ.atHeap (hG := hG) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ srvMemberDir κ γ ρ id dd ds }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #(srvWalDirOf dd)))
  {{ (b : Bool), RET #b; srvMemberDir κ γ ρ id dd ds }}

/-- **`NewServer.specCase κ ds` with the dist member's Exist step before it** (#99 boot2, 2026-12-19):
`restart := wal.Exist(cfg.WALDir())` (`examples/etcd/dist/server/server.go`, `MainLogger`), then `NewServer(cfg)`,
from `specCase`'s precondition to its postcondition (texts copied from `Spec/.../etcdserver/NewServer.lean`; the
Exist answer is any `b`). The crash boot's crashed arm (`hNSC`, open like `NewServer.arm.law` at `(gen, crashed)`,
which it replaces there) is this law: true of Go because `Exist` only reads (see the file header), and the arm's
proof has the WAL area share where `bootstrap`'s own `Exist` call (`bootstrap.go:77`) does. At the cases
`existBefore.dir.law` covers it follows from `NewServer.arm.law` (`specCase`) and that law (the rest of the
precondition untouched by `Exist`). -/
abbrev NewServer.armE.law (κ : SrvCustody GF) (ds : DirState)
    (Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → Prop := bootCfgFresh) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64) (ρ : ReqNames)
    (E₀ : apply.AEnv GF) (N : Nat) (γn : NetNames GF) (dir : w64 → List GoString) (m : lease.Mode) (γl : GName)
    (γa : auth.AuthNames) (R : IProp GF),
  srvModeOk ds ρ.rd.kv →
  ∀ Φ : val → IProp GF,
  (MemberDir.envOk ∗
     MemberDir.cfgOk cfg U γ id dir ρ m N Fr ∗
     MemberDir.bootContract κ R cfg U γ id N dir ds Fr ∗
     threadTok ∗
     srvMemberDir κ γ ρ id cfg.DataDir' ds ∗
     srvRaftLogInv ρ.rd.raft ∗
     srvReqIds ρ E₀ id ∗
     MemberDir.kvMember ρ E₀ ∗
     lease.lessorFresh γl ∗
     auth.namesFresh γa ∗
     rafthttp.memberNet γn (srvNet γ) γ.vs id dir ∗ R) -∗
  (∀ rb : Bool, WP (App (Val (@! NewServer)) (Val #cfg)) {{ v, ∃ (srv : Loc) (err : GoInterface),
      ⌜v = PairV #srv #err⌝ ∗ R ∗ (
      (⌜srv = null ∧ err ≠ GoInterface.nil⌝ ∗ threadTok ∗ srvDirErr κ) ∨
      ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
        ∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (γrn : RNNames GF)
          (b : GoInterface) (γk : GName) (τ : SrvTr GF) (at₀ : w64) (A' : List EntryModel) (D' : backend.Data)
          (k0 : Nat),
          ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧ mvcc.api.mvccLeases E.γ = γl ∧ dsStart ds A' D'⌝ ∗
          MemberDir.srvBuiltS γa srv γA ci TM E ρ k0 E₀ id γn γk γrn b at₀ A' N
            (rnWalTokLM κ.keeps γrn (srvRAddr srv)) ∗
          MemberDir.srvServed srv E cfg dir ∗
          MemberDir.netUp γn srv id τ ∗
          MemberDir.srvLeaseRun srv E m γ.vs ds D' ∗
          srvStop.keep srv cfg E γrn γk ∗
          srvDirRun κ ds γ id cfg.DataDir' γrn) }} -∗ Φ #rb) -∗
  WP (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #cfg.DedicatedWALDir')) {{ Φ }}

end law

end EtcdGrove
end Perennial

end
