/-
`bootstrapNewWAL(cfg, cl)` (`bootstrap.go:717-735` at the etcd pin `edc800c6f`), with its body since claim
#34's stage 4 (2026-11-25): `bootstrapStorage`'s first-start branch. Lean-first;
`notes/bootstrap-proof-plan.md` §7.4. Its vocabulary: `Proof/.../etcdserver/BootParts.lean`
(`bootFs.walPart`) and `WalApi.lean` (`wal.bootOk`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootWalK

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`bootstrapNewWAL(cfg, c)` at a first start**: on the WAL's part of the start (`bootFs.walPart`:
the dedicated WAL directory the member's, its area fresh), with a zap logger, `cfg.UnsafeNoFsync`
false, the cluster record `c` (its `nodeID`) and its cluster's `cid` field (`cid`), both read: a new
WAL record `bw` (the logger, the WAL, no WAL read: `haveWAL` false, no hard state, entries, snapshot
or metadata) and the WAL opened by `wal.Create` with the member's metadata (`wal.bootOk cfg
bc.nodeID cid bw.w`).

Why it is true of Go: `marshalWALMetadata(uint64(cl.nodeID), uint64(cl.cl.ID()))` (`:870`; `cl.cl.ID()`
reads `c.cid`; the etcd fork `d60ae0595`, `walmetadata.go`) writes protobuf's encoding of `Metadata`'s two
set fields (`walMetaEnc`), then `wal.Create(cfg.Logger, cfg.WALDir(), metadata)` (`:871`) in the dedicated WAL directory (`WALDir()`
is `DedicatedWALDir`, non-empty, `config.go:302-307`) of the fresh area, which succeeds there (its
failure is `lg.Panic`, excluded by the area's facts, `walAreaFresh`); `cfg.UnsafeNoFsync` false, so
no `SetUnsafeNoFsync`; then `&bootstrappedWAL{lg: cfg.Logger, w: w}` (`:878-881`).

(hNS H7, (d) + F1 (S1), 2026-12-09; ledger "hNS H7 (d) + F1", (S1); coordinator-E #84 7545876412) **Over
`wal.Create.specSrv`'s client**: the area `a` and `Create`'s client updates `Q1`, `Q2` are the caller's (`bootFs.walPartK`,
`wal.createUs`, `BootWalK.lean`), and the opened WAL comes back with `Q2 h` (`wal.bootOkQ`), so that the crash-mode first
start keeps the WAL's disk in its lend and gives the history handle to the keep slot. The plain start's form (the whole
fresh area, `wal.bootOk`) is the corollary `bootstrapNewWAL.spec_plain`. -/
abbrev bootstrapNewWAL.spec : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : Loc) (bc : bootstrappedCluster)
    (dq dqc : DFrac) (cid : w64),
  cfg.UnsafeNoFsync' = false →
  -- (hNS H7, S1) the area and `wal.Create.specSrv`'s client updates, the caller's
  ∀ (a : WalA GF) (Q1 : Nat → IProp GF) (Q2 : WalH GF → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗ bootFs.walPartK cfg a ∗ wal.createUs a bc.nodeID' cid Q1 Q2 ∗ c ↦{dq} bc ∗
      membership.rcCidAddr bc.cl' ↦{dqc} cid }}
    (App (App (Val (@! bootstrapNewWAL)) (Val #cfg)) (Val #c))
  {{ (w : Loc), RET #w;
      ∃ bw : bootstrappedWAL, w ↦ bw ∗
        ⌜bw.lg' = cfg.Logger' ∧ bw.haveWAL' = false ∧ bw.st' = null ∧
          bw.ents' = slice.nil ∧ bw.snapshot' = null ∧ bw.meta' = null⌝ ∗
        wal.bootOkQ cfg bc.nodeID' cid bw.w' a Q2 ∗
        c ↦{dq} bc ∗ membership.rcCidAddr bc.cl' ↦{dqc} cid }}

/-- (hNS H7, S1) **The plain start's form of `bootstrapNewWAL.spec`**: the whole fresh area (`bootFs.walPart`) and
`wal.bootOk`, at the plain client (`bootFs.walPart_split`, `wal.bootOkQ_plain`); the text of the spec until (S1).
(zp3-walcreate, 2026-12-28) Where the program's file system does not fail (`FsNoErrAll`), which `bootFs.walPart` does
not say. -/
theorem bootstrapNewWAL.spec_plain (h : bootstrapNewWAL.spec (GF := GF) (hG := hG))
    [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [backend.FsNoErrAll] :
    ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : Loc) (bc : bootstrappedCluster)
      (dq dqc : DFrac) (cid : w64),
    cfg.UnsafeNoFsync' = false →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        zapLoggerOk cfg.Logger' ∗ bootFs.walPart cfg ∗ c ↦{dq} bc ∗
        membership.rcCidAddr bc.cl' ↦{dqc} cid }}
      (App (App (Val (@! bootstrapNewWAL)) (Val #cfg)) (Val #c))
    {{ (w : Loc), RET #w;
        ∃ bw : bootstrappedWAL, w ↦ bw ∗
          ⌜bw.lg' = cfg.Logger' ∧ bw.haveWAL' = false ∧ bw.st' = null ∧
            bw.ents' = slice.nil ∧ bw.snapshot' = null ∧ bw.meta' = null⌝ ∗
          wal.bootOk cfg bc.nodeID' cid bw.w' ∗
          c ↦{dq} bc ∗ membership.rcCidAddr bc.cl' ↦{dqc} cid }} := by
  intro cfg c bc dq dqc cid Hnf
  iintro %Φ ⟨#Hpkg, #Hzlg, Hwp, Hc, Hcid⟩ HΦ
  iapply (wp_notCrashed_acc _ _ rfl)
  iintro Hnc
  imod bootFs.walPart_split cfg bc.nodeID' cid $$ Hwp Hnc with ⟨Hnc, %a, Hk, Hus⟩
  imodintro
  iframe Hnc
  iapply (h cfg c bc dq dqc cid Hnf a _ (wal.plainQ2 a)) $$ [Hk Hus Hc Hcid]
  · iframe Hpkg Hzlg Hk Hus Hc Hcid
  iintro !> %w ⟨%bw, Hw, %Hbw, Hq, Hc, Hcid⟩
  iapply HΦ
  iexists bw
  iframe Hw Hc Hcid
  isplitr
  · ipureintro; exact Hbw
  iapply wal.bootOkQ_plain
  iexact Hq

end spec

end EtcdGrove
end Perennial
