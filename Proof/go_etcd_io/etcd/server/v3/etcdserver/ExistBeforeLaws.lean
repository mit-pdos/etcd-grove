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
* `existBefore.dir.law`: every start through the one triple `NewServer.specCase κ ds` (the crash boot's `hNSF` and
  `hNSC`, `MemberCrashBoot.lean`, and the solo cases): the data directory `srvMemberDir κ γ ρ id dd ds` (any custody,
  any state; `(gen, stopped)` is `False`), at its WAL directory `srvWalDirOf dd`. The answer is not constrained.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MemberDir
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootParts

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

/-- **`wal.Exist(cfg.WALDir())` on the member's data directory, before `NewServer`** (see the file header): with
the directory `NewServer.specCase κ ds` takes (`srvMemberDir`), at its WAL directory, it answers some `b` and leaves
the directory as it was. -/
abbrev existBefore.dir.law : Prop :=
  ∀ (κ : SrvCustody GF) (ds : DirState) (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ srvMemberDir κ γ ρ id dd ds }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #(srvWalDirOf dd)))
  {{ (b : Bool), RET #b; srvMemberDir κ γ ρ id dd ds }}

end law

end EtcdGrove
end Perennial

end
