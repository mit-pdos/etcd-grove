/- Lean-first (no Rocq counterpart).

**The keep slot's rows at the server's level** (the one-spec plan, `notes/etcd-one-spec-plan.md` §4 M1's first step,
moved into M0 by the M0 decisions, item 3; agent OS-M0b, 2026-12-05): the rows a run over the member's keep slot
`srvKeepInv` (`SrvKeep.lean`) holds outside the slot, moved down from dist's `NewServerDistCanonical.lean` (names and
statements unchanged) so that etcdserver's `MemberDir.lean` can name them: the fresh WAL area and slot without the
area's crash token (`walAreaFreshK`, `wal.bootResK`; with a first start's leftovers, `wal.bootResLeftK`, merged from lean's B4 S3), a crash image without the slot's rows (`srvCrashImageRest`) and
the keep row's facts (`srvKeepRowF`). Definitions only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CIPair
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
public import Proof.go_etcd_io.etcd.server.v3.storage.WalAreaFresh
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftS

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
-- the file extension (as at the rows' former home, `NewServerDistCanonical.lean`)
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The fresh WAL area without its crash token and disk fragment** (`walAreaFresh`'s rows but `WalFs.walCrashTok`,
which a run over the keep slot finds in the slot's `srvWalKeep`, at the slot's `.first false false false`; B4 S4,
2026-12-04: and but `WalFs.walAbsent a.dir`, which the slot's `walNoSaveF` holds). -/
def walAreaFreshK (dir : GoString) : IProp GF :=
  iprop(∃ a : WalA GF, ⌜a.dir = dir ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable a.r ∗
      Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaRes a.jr ∗
      Fs.osCallPerm (Fs.callKey a.R a.r) 1 ∗ WalFs.walUnlockedTok)))

/-- `walAreaFreshK` is `walAreaFreshAK` at some area (hNS H7, N6; `storage/WalAreaFresh.lean`). -/
theorem walAreaFreshK_iffAK (dir : GoString) :
    walAreaFreshK (GF := GF) dir ⊣⊢ ∃ a : WalA GF, walAreaFreshAK a dir := by
  unfold walAreaFreshK walAreaFreshAK
  constructor <;> iintro H <;> iexact H

/-- **The WAL's fresh slot over the keep slot** (`wal.bootRes cfg`'s rows, `wal.bootRes_iff`, with the WAL area's
crash token in the keep slot: `walAreaFreshK`). -/
def wal.bootResK (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : IProp GF :=
  iprop(⌜cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗ walAreaFreshK (srvWalDirOf cfg.DataDir') ∗
    dataAreaFresh cfg.DataDir')

/-- **The WAL's slot over the keep slot, with a first start's leftovers, at the WAL area `a`** (hNS H7 (p),
2026-12-09, coordinator-E #84 7542353326: the area named, `bootstrapContractK`'s pre is at the witness's; B4 S3, 2026-12-04;
`notes/etcd-crash-b4-trusted.md` §2.2): `wal.bootResLeftD cfg`'s rows in the keep slot's form, as `wal.bootResK` is
`wal.bootRes`'s: (A) the WAL area fresh (`walAreaFreshK`) and the data directory with leftovers from before
`wal.Create`, or (B) the WAL area holding `Create`'s blank WAL (`walAreaBlankK`) and the data directory with any
first start's leftovers; the area's crash token in the keep slot. `wal.bootResK` is an instance
(`wal.bootResK_bootResLeftK`). (B4 S10, 2026-12-04, `notes/etcd-crash-b4.md` §10.1) The data directory with half of
each claim on its names (`dataAreaLeftK`; was `dataAreaLeft`, the whole claims): the other halves are in the keep slot's
`.first false` row (`dataKeepF`), in a shape every crash keeps as a first start's leftovers. (B4 S17, 2026-12-04, WN-1
Q4) Or (C) the WAL area holding a blank WAL whose name may not be durable (`walAreaUnnamedK`) and the data directory
with leftovers from before `wal.Create`. -/
def wal.bootResLeftKA (a : WalA GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : IProp GF :=
  iprop(⌜cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗
    ((walAreaFreshAK a (srvWalDirOf cfg.DataDir') ∗ dataAreaLeftK cfg.DataDir' false) ∨
     (walAreaBlankAK a (srvWalDirOf cfg.DataDir') ∗ dataAreaLeftK cfg.DataDir' true) ∨
     (walAreaUnnamedAK a (srvWalDirOf cfg.DataDir') ∗ dataAreaLeftK cfg.DataDir' false)))

/-- (hNS H7 (p)) **`wal.bootResLeftKA` at some WAL area**: the WAL's slot over the keep slot with a first start's
leftovers, its area unnamed. -/
def wal.bootResLeftK (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : IProp GF :=
  iprop(∃ a : WalA GF, wal.bootResLeftKA a cfg)

/-- **A crash image over the keep slot**: `srvCrashImageAt`'s rows but the exclusive durable ones the slot holds
at `.restart false false` in its own form (raft's durable state `raftState … S` and the vacancy's crash token, until
`newRaftNode` moves them into `srvDurKeep`'s crash-aware invariant; the snapshot directory's `snapDirKeep`,
`srvSnapKeepK`), at the removal counter `γm` of the restart's key. -/
def srvCrashImageRest (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) (S : RaftState)
    (σ : StorContents) (i : w64) (A : List EntryModel) (D : backend.Data) (m : Membership)
    (M : GMap Loc MemStorNamesRec) (γm : GName) : IProp GF :=
  iprop(⌜ρ.rd.raft.raft = γ ∧ ρ.rd.kv.c0 = W64 0⌝ ∗ srvRLogLb ρ.rd.raft A ∗
    ⌜uint.Z i = uint.Z ρ.rd.raft.ai0 + A.length ∧
      -- (D3, 2026-12-07, #84 7469099951) as `srvCrashImageAt`'s: at index 0 the db may lack the alarm bucket
      (imageRestAt ρ.rd.kv γ.boot i (ρ.rd.raft.pre ++ A) D ∨
        (i = W64 0 ∧ D.lookup go!"alarm" = none ∧
          imageRestAt ρ.rd.kv γ.boot i (ρ.rd.raft.pre ++ A) (D.insert go!"alarm" ∅))) ∧
      imageStOk (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) ∧
      -- (claim tie A3 G2(a), 2026-12-08) the stored claim is its log's, as `srvCrashImageAt`'s
      (claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρ.rd.kv (ρ.rd.raft.pre ++ A) ∧ mvcc.svKeyOk D)⌝ ∗
    (∃ u : Bool, mvcc.api.mvccImage D (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) u) ∗
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) ∗
    confAt γ.cl (uint.nat i) m ∗ confRowW γ.cl i D m ∗
    wal.crashImageR γ.cl S σ ∗
    (letI : MemStorReg GF := ⟨γ.reg⟩; memStorRegAuth M) ∗
    (∃ Hs : WalHist, srvFilesCH dd id σ Hs D ∗ walDanglingValid γ.cl (γ.snapLoc id) Hs) ∗
    (∃ (γd : GName) (c : Nat), ⌜γ.snapLoc id = some γd⌝ ∗ snapRowB2 γ dd σ i γd c ∗
      -- (F1 option 2, 2026-12-04) the restart prefix's handle (`srvCrashImageAt`'s row; not the slot's)
      (∃ C : IProp GF, snapDirPre (config.snapDirOf dd) γd (srvImageM γ) (fun j => monoNatLbOwn γm (uint.nat j + 1)) C) ∗
      monoNatAuthOwn γm 1 c))

/-- **The keep row's facts over the keep slot**: `srvKeepRow`'s pure facts tying the run's raft node names `γrn` to
the member, its pieces (`srvDurKeep`, `srvWalKeep`, the snapshot directory's keep, the spine) being in the slot. -/
def srvKeepRowF (γ : SrvRaft) (id : w64) (dd : GoString) (γrn : RNNames GF) : IProp GF :=
  iprop(∃ (cid : w64) (jd : Fs.Ino), ⌜γrn.node = γ ∧ γrn.id = id ∧
    γrn.wal.h.dir = srvWalDirOf dd ∧ γrn.wal.h.md = walMetaEnc id cid ∧ (dd, jd) ∈ γrn.wal.h.R ∧
    (γrn.wal.h.r, γrn.wal.h.jr) ∈ γrn.wal.h.R ∧ γrn.wal.h.r ≠ dd ∧ IsUnder γrn.wal.h.r γrn.wal.h.dir⌝)

end spec

end EtcdGrove
end Perennial

end
