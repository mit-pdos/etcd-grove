/-
**`wal.Create(lg, dir, md)` in a member's fresh WAL area, in the server's vocabulary** (claim #34, stage
4, 2026-11-25): what `bootstrapNewWAL` (`bootstrap.go:724` at the etcd pin `edc800c6f`) needs of `Create`.
Lean-first.

From the WAL area `walAreaFresh dir` (`storage/WalAreaFresh.lean`, what `bootstrap`'s slot `wal.bootRes`
holds: the area's invariants, its program's part, the whole call permission of its root, the
generation's lock token and no WAL in `dir`) and the metadata `walMetaEnc id cid`, `Create` **succeeds**,
and the WAL is open in `dir` with the member's metadata and no records (`walOpenedH … walFresh []`, sized:
`Create` writes the metadata, the empty snapshot record and no entry), with the right to close it with
its files kept (`walPurgeRight`): what `wal.bootOk` holds. (P5, 2026-11-25, approved by coordinator-E on
#50, 07:04Z) The records' history is stated, and empty (`walRecsH … walFresh []`, where it said
`walRecs … walFresh`): layer 1's `Create` leaves the fresh durable state `walDurFresh`, whose history is
`[]`; the crash-aware durability invariant's allocation needs it (`rnDurK_alloc`). (T1, 2026-12-02, approved
by coordinator-E for Upamanyu on #50) The area's crash token (`walAreaFresh`'s `walCrashTok`) comes back at the
new WAL's generation, `walCrashTok (W := h.W)`: `Create` opens the WAL over the area, so `h.W` is the area's `a.W`
and the token is framed (what `wal.bootOk` hands on, for `srvWalKeep`).
((B'), 2026-12-02, approved provisionally by coordinator-E for Upamanyu on #50) The area is named outside the
triple (`walAreaFreshA a dir`) and the WAL is opened over it, `h.toWalA = a`: its instances, roots, area root and
crash generation are the area's (until then the area inside `walAreaFresh`'s `∃`, `h` tied to it only by
`h.dir = dir`, which left `srvKeepRow`'s root facts about `h` without a source). Stronger than the old form, which
follows (`wal.Create.specSrv_exists`). True of Go: `h` is a ghost choice, and #15's proof of `wal.Create` must
discharge the `h.toWalA = a` form (it picks `h := {a with w, γ, md, γh, inj}`).

**Not proved: a hypothesis** (`?` in the server's `Link.lean`) of `bootstrapNewWAL`'s linked result,
#15's to prove (the WAL plan's L5, `notes/wal-link-scope.md`: `bootstrap`'s WAL part). It holds of Go
on a disk that does not fail on the area's files and paths (`walAreaFresh`'s no-I/O-error instance
`a.sat`): `Create` fails only on an I/O error, or when a WAL is already in `dir`. Its proof needs, from
layer 1 and the slot (found 2026-11-25, `notes/STATUS.md`, "`bootstrapNewWAL` and `wal.Create`"):
1. **a no-error `Create`**: `Create.spec`'s two error arms carry no witness that the file system failed
   (`¬ FsNoErrOn …`), as `cut.spec`'s and `sync.specNoErr`'s do, so no spec of `Create` excludes its
   error today;
2. **`NoFileMax`'s step guarantee** (no longer a gap): `Create.spec` gives the handle as `walOpenWF`, and the
   shared handle under coverage (`walOpenWS_alloc` through `walHdl`, `walCov a.Sio`) needs it with
   `Nonempty (FsStepSat (NoFileMax a.Sio))`, which the area carries (`a.satM`); until 2026-12-06 it needed the
   fresh room `walOpenWFR … walFreshRoom` instead (`notes/wal-hdl-room.md`);
3. **`walAreaFresh` covering `Create`'s paths**: `Create.spec` takes `FsNoErrOn` of `dir`, `dir.tmp` and
   the area `r` (with `PathFits`), but the area covers by path only `dir` and the paths below it
   (`a.Sio.path a.dir`, `a.covP`), not `dir.tmp` (nor what `Create` makes below it) or `r`: the slot's
   body grows (the slot convention: this statement does not change);
4. the glue: `walAbsent` as `Create`'s view (`Pv o := o = none`), the history's authority allocated at
   `walDurFresh md`'s (`monoListAuthOwn`, `walRecs`' sealed body, an intro law beside it), and the
   handle shared (`walOpenWS_alloc`).

(AR-10 graceful rows, step 3, 2026-12-03) `walOpenedH`'s history (`walHistH`) now also says nothing is purged
(`d.cut = 0`): true of `Create`, which leaves `walDurFresh md` (`cut := 0`).
(hNS H7, N6, 2026-12-08; `notes/n3/h7-specs.md` §N6 layer 2, ledger "hNS H7 N6" rev. 2-5 and "hNS H7 N6/N8 rev. 7")
**Restated over two client updates**, as layer 1 (`wal.Create.spec`'s `walCreateU`/`walCreateEnd`): the pre holds the
area without its disk fragment and crash token (`walAreaFreshAK`, `walAreaFreshA_iffK`), the rename's update (plain:
`∃∃ i`, no WAL or `Exist`'s `false` view to the fresh WAL, clean, `COMM Q1 i`) and the end update, crash-aware, at
`pdir.Close`'s success, which turns the fresh WAL into the opened WAL's history handle `walHistH h [] true` at the
`h` the lift builds (`h.toWalA = a`, `h.γ.inc = i`, `COMM Q2 h`). The post names the open WAL's parts
(`storage.walOpen h 1`, `walMetaIs`, `walPurgeRight`) and `Q2 h` in place of `walOpenedH` and the crash token: a
client owning the directory (`bootstrapNewWAL`) takes `Q1 i := walDiskAtI ∗ walCleanI` and `Q2 h := walHistH h []
true ∗ walCrashTok`. Still an open hypothesis of the server's `Link` (`h_wal_Create_Srv`), the lift of layer 1 (L5,
#15). The corollary `wal.Create.specSrv_exists` (no user) is gone.
(#85 A6, 2026-12-10, coordinator-E #85 7591800106 (3a)) `wal.Create.specSrvF`, beside it: the pre's area has the name `wal` free (`walAreaFreshAKF`:
`walAreaFreshAK` with `walAreaResFree a.jr "wal"` for `walAreaRes a.jr`), from `bootstrap`'s own `wal.Exist(dir)`
answering `false` (`bootstrap.go:76`; `walAreaFreshAK_swapFree`), so that layer 1's `Create` runs at `free = true` and
every error it returns witnesses `¬ FsNoErr` or one of its two open laws (`wal.Create.rmTmpLaw`, `wal.Create.cdaLaw`,
`storage/wal/CreateOpen.lean`). Proved (`wal.Create.specSrvF_holds`, `Proof/go_etcd_io/etcd/server/v3/storage/wal/CreateSrv.lean`) from
`wal.Create.spec` and the two open laws; the area's coverage of every path (`walAreaCovAll`, the parked (3b)) is a
premise, for the client to discharge (true of every area the closed theorems build, `Sio := allIo`). `specSrv` stays,
unchanged, until `bootstrapNewWAL` and its callers move to `specSrvF`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalApi
public import Proof.go_etcd_io.etcd.server.v3.storage.WalAreaFreshFree
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateU
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Exist
public import Spec.go_uber_org.zap.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- See the file header. -/
abbrev wal.Create.specSrv : Prop :=
  ∀ (lg : Loc) (dir : GoString) (mp : GoSlice) (id cid : w64) (a : WalA GF)
    (Q1 : Nat → IProp GF) (Q2 : WalH GF → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
      mp ↦*□ walMetaEnc id cid ∗
      -- (hNS H7, N6) the area without its disk fragment and crash token (`walAreaFreshA`'s other rows)
      walAreaFreshAK a dir ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(
        -- the rename (`wal.go:227`; layer 1's `walCreateX`, (#92 R1 correction, prototype) in `osAUncX`'s shape,
        -- superseding ledger "hNS H7 N6/N8 rev. 7"'s plain update): no WAL, or `Exist`'s `false`, becomes the fresh
        -- WAL, clean
        walCreateX a.dir (walMetaEnc id cid) wal.ExistFalseOk Q1 ∗
        -- `pdir.Close`'s success (`wal.go:279-283`; layer 1's `walCreateEnd`, lifted): the fresh WAL becomes the
        -- opened WAL's history handle
        (∀ (i : Nat) (h : WalH GF), ⌜h.toWalA = a ∧ h.γ.inc = i ∧ h.md = walMetaEnc id cid⌝ -∗ Q1 i -∗
          notCrashed -∗ AU <{ WalFs.walDiskAtI a.dir i (walDurFresh (walMetaEnc id cid)) }> @ WalFs.walAuMask, ∅
            <{ walHistH h [] true, COMM notCrashed ∗ Q2 h }>))) }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Create)) (Val #lg)) (Val #dir)) (Val #mp))
  {{ (w : Loc) (err : GoInterface), RET (PairV #w #err); ⌜err = GoInterface.nil⌝ ∗
      ∃ h : WalH GF, ⌜h.w = w ∧ h.toWalA = a ∧ h.dir = dir⌝ ∗
        storage.walOpen h 1 ∗ walMetaIs h id cid ∗ walPurgeRight h ∗ Q2 h ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaRes a.jr ∗
           Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half)) }}

/-- **`wal.Create.specSrv` at a free name** (#85 A6, 2026-12-10, coordinator-E #85 7591800106 (3a)/(3b)):
`specSrv`'s triple with the area's name `wal` free (`walAreaFreshAKF` for `walAreaFreshAK`, from `bootstrap`'s own
`Exist(dir)` answering `false`, `walAreaFreshAK_swapFree`) and the area's coverage `walAreaCovAll a` a premise. Proved
(`wal.Create.specSrvF_holds`) from `wal.Create.spec` and the two open laws; `bootstrapNewWAL` moves to it when its
callers are (`specSrv` stays meanwhile, the server `Link`'s `h_wal_Create_Srv`). -/
abbrev wal.Create.specSrvF : Prop :=
  ∀ (lg : Loc) (dir : GoString) (mp : GoSlice) (id cid : w64) (a : WalA GF)
    (Q1 : Nat → IProp GF) (Q2 : WalH GF → IProp GF),
  -- (#85 A6, E 7591800106 (3b), parked) the area covers every path: with it the file system does not fail
  walAreaCovAll a →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
      mp ↦*□ walMetaEnc id cid ∗
      -- (hNS H7, N6) the area without its disk fragment and crash token (`walAreaFreshA`'s other rows); (#85 A6, E
      -- 7591800106 (3a)) the name `wal` free in it (`walAreaFreshAKF`: `bootstrap`'s own `Exist(dir)` answered `false`)
      walAreaFreshAKF a dir ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(
        -- the rename (`wal.go:227`; layer 1's `walCreateX`, (#92 R1 correction, prototype) in `osAUncX`'s shape,
        -- superseding ledger "hNS H7 N6/N8 rev. 7"'s plain update): no WAL, or `Exist`'s `false`, becomes the fresh
        -- WAL, clean
        walCreateX a.dir (walMetaEnc id cid) wal.ExistFalseOk Q1 ∗
        -- `pdir.Close`'s success (`wal.go:279-283`; layer 1's `walCreateEnd`, lifted): the fresh WAL becomes the
        -- opened WAL's history handle
        (∀ (i : Nat) (h : WalH GF), ⌜h.toWalA = a ∧ h.γ.inc = i ∧ h.md = walMetaEnc id cid⌝ -∗ Q1 i -∗
          notCrashed -∗ AU <{ WalFs.walDiskAtI a.dir i (walDurFresh (walMetaEnc id cid)) }> @ WalFs.walAuMask, ∅
            <{ walHistH h [] true, COMM notCrashed ∗ Q2 h }>))) }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Create)) (Val #lg)) (Val #dir)) (Val #mp))
  {{ (w : Loc) (err : GoInterface), RET (PairV #w #err); ⌜err = GoInterface.nil⌝ ∗
      ∃ h : WalH GF, ⌜h.w = w ∧ h.toWalA = a ∧ h.dir = dir⌝ ∗
        storage.walOpen h 1 ∗ walMetaIs h id cid ∗ walPurgeRight h ∗ Q2 h ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaRes a.jr ∗
           Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half)) }}

end spec

end EtcdGrove
end Perennial
