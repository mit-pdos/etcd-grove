/- Lean-first (no Rocq counterpart).

**The data side of the first start's composition** (H7-d11, 2026-12-09; #92, the H7 lead's plan of 2026-12-09): the
fields of `BtFData` (`BootFirstComp.lean`, proving-2's) that the data helper's laws mention, and the laws' proofs over
them, ahead of the full instance (the open's rows, `R`, stay a parameter until the first open lands):
* `memberInvX` (T1 (a)): the member's persistent fact at the WAL store's payload `X` (`S.Pm`);
* `btfFx` (`S.Fx`) and `btfD0` (`S.D0`): the open's input, with its pre-image tie;
* `btfFx_pre` (`hPre`): the pre-image at the open's input;
* `dataDiscardUpd` ((A)/(B)/(C), coordinator-approved 2026-12-09, the borrowed form, mask-parametric): `wal.Discard`'s
  payload update, from a blank WAL back to `.none`, after the removal (`d.db = none`, nothing pending).

Defs tier: definitions and lemmas, no proof of a Go function. Outside theorem A's cone (nothing in it imports this). -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompRealize
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeft
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BootFirstComp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalFreshOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestartOpen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeepDbOff
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.removeBackendDurably
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFWalOps
@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Iris.ProofMode
open Perennial.EtcdGrove.Robust

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- ((P), H7-d11 2026-12-09) **The backend file's side after the snapshot step** (`S.Fx0`): the store, code's side at
`first` at its row state `x` (`dataCodeFx`), nothing pending, the row past `member/snap`'s creation, and code's rows
`R0` at `x`. -/
def btfFx0 (R0 : DataN → Fs.Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF) (dc : DataN) (cl : DataCl GF)
    (g : DataG) (γt : GName) (d : DataAbs) : IProp GF :=
  iprop(isDataStore dc cl g γt ∗ ∃ x : Fs.Ino × DirCl × DataSub × backend.Data, dataCodeFx dc g d x ∗
    ⌜d.pend = none ∧ ∃ (jm : Fs.Ino) (cm : DirCl) (J : Fs.Ino) (h : Fs.NamesH), x.2.2.1 = some (jm, cm, some (J, h))⌝ ∗
    R0 dc x d)

/-- ((P), H7-d11 2026-12-09; scaffolding until hSS (`bootFirstG.snap.law`, the snapshot step) and `dataBootF` produce
it, SCAFFOLD.md) **Code's removal rows** (named hypothesis of `dataRemoveF_holds`): at the row state `x` naming
`member/snap` at `J` with history `h`, code's rows `R0` give exactly `removeBackendDurably.spec`'s pre (the invariants,
the snapshot directory's path and call permission, code's half of its claim on `db`), and, from what the call returns
with `db` gone, the open's rows `R` at the removal's outcome `{d with db := none}`. -/
abbrev btfRmRows.law (R0 : DataN → Fs.Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF)
    (R : DataN → DataAbs → IProp GF) : Prop :=
  ∀ (dc : DataN) (x : Fs.Ino × DirCl × DataSub × backend.Data) (d : DataAbs) (jm : Fs.Ino) (cm : DirCl) (J : Fs.Ino)
    (h : Fs.NamesH), x.2.2.1 = some (jm, cm, some (J, h)) →
    R0 dc x d ⊢ ∃ (dq : DFrac) (qc : Qp),
      -- (H7-data2 2026-12-09) the spec's pure premises: the data directory fits, `db` names nothing or a file
      ⌜Fs.DirFits dc.dd ∧ (h.cur !! go!"db" = none ∨ ∃ i, h.cur !! go!"db" = some (.file i))⌝ ∗
      Fs.osInv ∗ Fs.osSharedInv dc.R ∗
      Fs.osPathS dc.R (config.snapDirOf dc.dd) dq J ∗ Fs.osCallPerm (Fs.callKey dc.R (config.snapDirOf dc.dd)) qc ∗
      Fs.osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h ∗
      (∀ h' : Fs.NamesH, ⌜h'.cur !! go!"db" = none⌝ -∗ Fs.osPathS dc.R (config.snapDirOf dc.dd) dq J -∗
        Fs.osCallPerm (Fs.callKey dc.R (config.snapDirOf dc.dd)) qc -∗
        Fs.osNames J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h' -∗ R dc { d with db := none })

/-- (H7-d11 2026-12-09; scaffolding until hSS produces `R0` and the open defines `R`, SCAFFOLD.md) **Code's rows with no
removal** (named hypothesis of `hNoWal_none`): with no WAL (`wal.Exist`'s `false`) the backend file stays, and code's
rows after the snapshot step are the open's. -/
abbrev btfKeep.law (R0 : DataN → Fs.Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF)
    (R : DataN → DataAbs → IProp GF) : Prop :=
  ∀ (dc : DataN) (x : Fs.Ino × DirCl × DataSub × backend.Data) (d : DataAbs), R0 dc x d ⊢ R dc d

/-! ### `removeBackendDurably`'s unlink on the fresh data store (H7-data2, 2026-12-09; `dataRemoveF.law`'s step 1)

The removal's claim on `member/snap/db` at `.only [db]` (route (A)'s claim; the main tree's `rmOutH` is at `.except []`,
`SrvKeepDbOff.lean`), the body's half of it lent to the unlink (`dataFirst_rmLend`), and the `osAUnc` itself
(`dataRmAU`), the data store and the WAL store opened inside it. -/

/-! ### The removal's close, after the directory's sync (H7-data2, 2026-12-09; `dataRemoveF.law`'s step 2) -/

/-! ### The assembly (H7-data2, 2026-12-09; `dataRemoveF.law`'s step 3) -/

/-! ### The Torn steps' data frame (H7-data2, 2026-12-09; `walTornDataBridge.law`) -/

/-- (H7-data2 2026-12-09) **The data side's frame on the `haveWAL` paths** (`S.Fxh` and `S.Fxh2`, one frame: the
directory probe touches no data): `wp_proofTornLentG`'s backend part at the record `bkl` (`walTornBk`) and the leftovers
`L`. Both paths that use it (`walTornF.law`, `walHaveErrF.law`) end in `Fatal`, so nothing after the probe needs more
than `walTornBk`; the leftovers are dropped there. -/
def btfTornFx (L : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs →
    Loc → IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (dc : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (bkl : Loc) : IProp GF :=
  iprop(walTornBk cfg bkl ∗ L cfg dc cl g γt d bkl)

open Fs in
/-- (H7-data2 2026-12-09; H7's ruling, option (2); ledger "`walTornBk` shrunk to what precedes the Fatal") **The data
side's backend step on the torn `haveWAL` path** (OPEN named law: a hypothesis, never an axiom; **unproved, not known
false**). `walTornF.law`'s first conjunct (`hHB`) at the data side `Fx0 = btfFx0 R0`, `Fxh = btfTornFx L`, the WAL side
`Wh = Wh1 = walWh` passed through (the open's `ValidSnapshotEntries` and `recoverSnapshot` read the WAL files, lent and
returned): `bootstrapBackend(cfg, true)` errs, or gives the record and its snapshot (`walTornBk`) and the leftovers.
True in real runs: both success arms of `bootstrapBackend.specRestartAtM` (nt = false) give `bkl ↦ bk` and an
`ownSnapCC` of `bk.snapshot'` (at the files' base pair, or at a pair `s` above it for torn files), which is
`walTornBk`. It stands for: the `.first` open lend (a store arm lending the whole `db` claim to a crash-mode open, the
D7/D8-style gaps DataRestartOpen lists, scheduled with them); `specRestartAtM`'s other premises (`bootCfgOk` beyond
the flag, the write-back budget, `dbOpensOk`, `D ≠ ∅`, which a torn WAL's pending phase gives through `dbLive`,
`snapOpensOk`, the snap directory's torn input and revival take). (data2-torn × tornwin stage 2, (A); E #92 7590120115) `walWh` also
holds the unnamed WAL at tornwin's `(2, 0)` probe; the law stays satisfiable there: that WAL reads as nothing saved
(`walNoSaveD`), as area D's named blank does, and the backend step passes `walWh` through without reading its arm. -/
abbrev btfTornOpen.law [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
    (R0 : DataN → Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF)
    (L : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → Loc → IProp GF) :
    Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    [∀ w, Timeless (X w)] (γw γk γhw γnm γds γtw : GName) (dc : DataN) (cl : DataCl GF) (g : DataG) (γt : GName)
    (d : DataAbs),
    a.dir = srvWalDirOf cfg.DataDir' → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' → dc.dd = cfg.DataDir' →
    cfg.UnsafeNoFsync' = false →
    bootFirstG.haveBackend.law cfg iprop(walWh cfg a X γw γk γhw γnm γds γtw ∗ btfFx0 R0 dc cl g γt d)
      (fun bkl => iprop(walWh cfg a X γw γk γhw γnm γds γtw ∗ btfTornFx L cfg dc cl g γt d bkl))

end defs

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
