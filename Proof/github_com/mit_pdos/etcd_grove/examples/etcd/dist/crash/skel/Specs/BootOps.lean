/- Lean-first (no Rocq counterpart).

**The fresh path's operations, as hypotheses** (skeleton K2-boot, etcd-grove-d4 hSC, 2026-12-11; design
`notes/crash-dev/design.md` §3, §7 Tasks 1-2, with Task 1's findings F1-F5 (`m1-walu-handoff.md`) and Task 2's drafts
(`m1-datau-handoff.md`), shape S2). Each Go call of `bootstrap`'s fresh branches (fork `ffcd2bf6`, `bootstrap.go:52-158`)
that moves the member's abstract state is an `abbrev … .spec : Prop` over the components' interfaces, which are opaque
records here (`WalUI`, `DataUI`: Tasks 1 and 2 realize them). Where a call moves an abstract state it takes the
client's update in `osAUncX`'s shape (opened with `notCrashed`, committed without it; `Proof/os/SharedAuX.lean`) at the
component's client mask `M`, which holds the member invariant's namespace; `skel/MemberU.lean`'s accessors serve them.

Deployment premise (F3, `BootFirstComp`'s): the file system does not fail on the member's directories, carried by
the components' handles (`isWalStoreU`, `isDataStoreU`), so the calls below have no error arm.

Defs tier: hypotheses (`abbrev … : Prop`), no proof. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.MemberU
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrap

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section ifaces
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **The unborn WAL component's interface** (I-W, I-F; design §3 "the unborn representation", Task 1; `wal.go`,
`unsaved.go` at the fork). Opaque here; Task 1's `isWalStoreU` realizes it.
* `isWalStoreU γw`: the store at `γw`, exclusive: the invariant `inv ((∃ w, walAbsU γw ½ w ∗ walRepU w) ∨ crashed ∗ tok)`
  and the area's per-call resources (F2 (i): `osPathS`, `walAreaRes`, `osCallPerm`, `walUnlockedTok`);
* `walInvU γw`: its persistent part (the invariant), what the run keeps for a crash;
* `walSeenU γw`: `Exist`'s `true` answer (F1: a WAL directory is there, durably named or not), which `Unsaved` takes;
* `walHandleU γw h`: what `Create` gives at the handle `h` (the persistent `walHanded γw h` and the handle's volatile
  points-to, design §3);
* `M`: the mask the store serves its clients' updates at, holding `memberUN`. -/
structure WalUI (GF : BundledGFunctors) where
  isWalStoreU : GName → IProp GF
  walInvU : GName → IProp GF
  walSeenU : GName → IProp GF
  walHandleU : GName → Loc → IProp GF
  M : CoPset

/-- **The data component's interface at boot stages** (I-B, I-F; design §7 Task 2, shape S2; `bootstrap.go:302-345`,
`backend.go`). Opaque here; Task 2's `isDataStoreU` realizes it.
* `isDataStoreU γd`: the store at `γd`, exclusive (the invariant over `dataAbsU γd ½` with `□ ∀ D ∈ db ∪ pend,
  bootStage D`, and the directories' per-call claims);
* `dataInvU γd`: its persistent part, what the run keeps for a crash;
* `backendU γd bk`: the open backend's record `bk` (`isBackend` in crash mode at the payload `bootStage`), after
  `bootstrapBackend`;
* `snapU γd ss`: the snapshotter `ss` over the member's `snap` directory, after `bootstrapSnapshot`;
* `M`: the client mask, holding `memberUN`. -/
structure DataUI (GF : BundledGFunctors) where
  isDataStoreU : GName → IProp GF
  dataInvU : GName → IProp GF
  backendU : GName → Loc → IProp GF
  snapU : GName → Loc → IProp GF
  M : CoPset

end ifaces

/-- **What `bootstrapBackend` does to the data directory's abstract state** (I-B, S2; `bootstrap.go:322-345`): a missing
backend becomes the empty one, made durable by `syncBackendDir`'s fsync (`:333-337`); an existing one is opened and the
abstract state stays frozen at it (its later commits move only the payload). -/
def openStep [GooseExts] (d : DataAbs) : DataAbs :=
  match d.db with
  | .none => ⟨some ∅, .none⟩
  | .some _ => d

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`wal.Exist(cfg.WALDir())`** (I-F; `bootstrap.go:75`, `wal/util.go` Exist): a read; `true` gives `walSeenU`
(F1: at abstract `none` a named blank WAL may be there, so the answer says nothing of `w` the boot path needs). -/
abbrev walU.Exist.spec (W : WalUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ γw : GName,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ W.isWalStoreU γw }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #cfg.DedicatedWALDir'))
  {{ (b : Bool), RET #b; W.isWalStoreU γw ∗ (⌜b = false⌝ ∨ ⌜b = true⌝ ∗ W.walSeenU γw) }}

/-- **`wal.Unsaved(cfg.Logger, cfg.WALDir())`** (I-F; `bootstrap.go:89`, `unsaved.go`): after `Exist`'s `true`, in M1
(no `Save` ever runs, so every WAL is blank) and with no file-system error (F3), `(true, nil)`. A read. -/
abbrev walU.Unsaved.spec (W : WalUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ γw : GName,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
      W.isWalStoreU γw ∗ W.walSeenU γw }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Unsaved)) (Val #cfg.Logger'))
      (Val #cfg.DedicatedWALDir'))
  {{ (b : Bool) (err : GoInterface), RET (PairV #b #err);
      ⌜b = true ∧ err = GoInterface.nil⌝ ∗ W.isWalStoreU γw ∗ W.walSeenU γw }}

/-- **`wal.Discard(cfg.Logger, cfg.WALDir())`** (I-F; `bootstrap.go:96`, `unsaved.go:107-120`): the client's update
`w ↦ none` (from `made md [] 0`, or `none → none`, F1), committed at the first rename (`unsaved.go:114`); a crash
before `syncDir` (`:117`) may bring the named WAL back, which abstract `none` admits (F1). No error (F3). -/
abbrev walU.Discard.spec (W : WalUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ (γw : GName) (Q : WalAbs → Unit → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
      W.isWalStoreU γw ∗ W.walSeenU γw ∗
      Fs.osAUncX (L := hG.goose_localGS) (fun w => walAbsU (GF := GF) γw (1 : Qp).half w)
        (fun _ _ => walAbsU (GF := GF) γw (1 : Qp).half .none) Q W.M }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Discard)) (Val #cfg.Logger'))
      (Val #cfg.DedicatedWALDir'))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ W.isWalStoreU γw ∗ ∃ w, Q w () }}

/-- **`wal.Create(lg, cfg.WALDir(), md)`** (I-W, I-F; `bootstrap.go` `bootstrapNewWAL`, `wal.go:102-283`): the client's
update `w ↦ made md [] 0`, committed at `pdir.Close`'s success after the parent's fsync (`wal.go:269-283`; F5: a crash
before it leaves a durable named WAL at abstract `none`, which F1's `none` admits). The store's exclusive part goes
into the handle (`walHandleU γw h`, with `walHanded`); the store keeps `walAbsU ½ (made md [] 0)` and the durable
blank WAL's representation for the crash (M1: no live representation). No error (F3). -/
abbrev walU.Create.spec (W : WalUI GF) : Prop :=
  ∀ (lg : Loc) (dir : GoString) (mp : GoSlice) (id cid : w64) (γw : GName) (Q : WalAbs → Unit → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
      mp ↦*□ walMetaEnc id cid ∗ W.isWalStoreU γw ∗
      Fs.osAUncX (L := hG.goose_localGS) (fun w => walAbsU (GF := GF) γw (1 : Qp).half w)
        (fun _ _ => walAbsU (GF := GF) γw (1 : Qp).half (.made (walMetaEnc id cid) [] 0)) Q W.M }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Create)) (Val #lg)) (Val #dir)) (Val #mp))
  {{ (h : Loc) (err : GoInterface), RET (PairV #h #err);
      ⌜err = GoInterface.nil⌝ ∗ W.walHandleU γw h ∗ ∃ w, Q w () }}

/-- **`removeBackendDurably(cfg)`** (I-F, I-B; `bootstrap.go:302-320`): the client's update `d ↦ DataAbs.empty`,
committed at the directory's fsync (`:314`); before it the abstract state is unchanged (the unlink alone may not
survive a crash). No error (F3). -/
abbrev dataU.removeBackendDurably.spec (D : DataUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ (γd : GName) (Q : DataAbs → Unit → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      D.isDataStoreU γd ∗
      Fs.osAUncX (L := hG.goose_localGS) (fun d => dataAbsU (GF := GF) γd (1 : Qp).half d)
        (fun _ _ => dataAbsU (GF := GF) γd (1 : Qp).half DataAbs.empty) Q D.M }}
    (App (Val (@! removeBackendDurably)) (Val #cfg))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ D.isDataStoreU γd ∗ ∃ d, Q d () }}

/-- **`bootstrapBackend(cfg, false)`** (I-B, I-F, S2; `bootstrap.go:322-345`: `fileutil.Exist`, `OpenBackend`,
`syncBackendDir` when the file was missing, `CreateMetaBucket` batched): the client's update `d ↦ openStep d`, committed
at `syncBackendDir`'s fsync (missing backend) or at the open (existing one, no change); the open backend `backendU`
in crash mode at the payload `bootStage` (Task 2's Finding 1: the open's certificate law `kbIcLaw … ⌜bootStage S⌝`,
from the consistent index at 0, `bootstrap.go:323`, is its premise, carried by `isDataStoreU` here and listed in K3).
The defrag threshold is 0 (deployment premise), so `maybeDefragBackend` does not run. No error (F3). -/
abbrev dataU.bootstrapBackend.spec (D : DataUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ (γd : GName) (Q : DataAbs → Unit → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      D.isDataStoreU γd ∗
      Fs.osAUncX (L := hG.goose_localGS) (fun d => dataAbsU (GF := GF) γd (1 : Qp).half d)
        (fun d _ => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q D.M }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #false))
  {{ (bk : Loc) (err : GoInterface), RET (PairV #bk #err);
      ⌜err = GoInterface.nil⌝ ∗ D.backendU γd bk ∗ ∃ d, Q d () }}

/-- **`bootstrapSnapshot(cfg)`** (I-S; `bootstrap.go:69`, after the two `TouchDirAll`s, `:62-68`, which change no
abstract state): the snapshotter over the member's `snap` directory; no abstract change (M1: no `.snap.db` is
received, `snaps = ∅`). -/
abbrev dataU.bootstrapSnapshot.spec (D : DataUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ γd : GName,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      D.isDataStoreU γd }}
    (App (Val (@! bootstrapSnapshot)) (Val #cfg))
  {{ (ss : Loc), RET #ss; D.isDataStoreU γd ∗ D.snapU γd ss }}

end specs

/-! ## K1's pure fact for `bootstrapBackend` -/

/-- (K1) **Opening keeps I-F** (I-F, I-B; `bootstrap.go:322-345`): `IF w d → IF w (openStep d)` (the empty backend is
a `bootStage`, and an existing one is unchanged). -/
abbrev IF_open.law [GooseExts] (IF : WalAbs → DataAbs → Prop) : Prop :=
  ∀ w d, IF w d → IF w (openStep d)

end Skel
end etcd_dist
end EtcdGrove
end Perennial
