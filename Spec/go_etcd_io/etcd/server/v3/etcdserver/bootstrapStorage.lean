/-
`bootstrapStorage(cfg, be, wal, cl)` (`bootstrap.go:203-212` at the etcd pin `edc800c6f`, through
`bootstrapNewWAL`, `:717-735`; names-only, a callee of `bootstrap`'s proof, `?` in the server's link
until stage 4 proves it over `wal.Create`, with #15). Lean-first; claim #34, stage 3 (2026-11-23),
`notes/bootstrap-proof-plan.md` §7.3. Its vocabulary: `Proof/.../etcdserver/BootParts.lean`.
(Bootstrap restart S4-B, 2026-12-02: one spec for both of Go's cases, `wal == nil`, a first start, and
`wal != nil`, a restart's WAL record; `bootstrapStorage.spec_fresh` restates the first.)
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootParts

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

/-- **`bootstrapStorage(cfg, bkl, wl, c)`**, by Go's case on `wl`:

* **`wl == nil`, a first start**: on the WAL's part of the start (`bootFs.walPart`: the dedicated WAL
  directory the member's, its area fresh), with a zap logger, the cluster record `c` (its `nodeID` `id`)
  and its cluster's `cid` field (`cid`), both read: the record `sto` of the backend `bkl` and a new WAL
  record `bw` (`bootOk`'s `Hsto`, `Hbw`), the WAL opened by `wal.Create` with the member's metadata
  (`Hwal`: `wal.bootOk cfg id cid`), and `bw` as `bootstrapNewWAL` writes it: the logger, the WAL, no WAL
  read (`haveWAL` false, no hard state, entries, snapshot or metadata), which
  `bootstrappedWAL.MemoryStorage` and `Finalize` read.
* **`wl != nil`, a restart** (the WAL record `bootstrapWALFromSnapshot` read): nothing needed; a new
  record `s` holding `bkl` and `wl` (`bootOkR`'s `Hsto`).

Why it is true of Go: `&bootstrappedStorage{backend: be, wal: wal}` (`:208-211`), then if `wal == nil`
(`:204`), `bootstrapNewWAL(cfg, cl)` stores the new WAL record in the record's field:
`marshalWALMetadata(cl.nodeID, cl.cl.ID())` (`:870`, `walMetaEnc`; `ID()` reads `c.cid`), then
`wal.Create(cfg.Logger, cfg.WALDir(), metadata)` (`:871`) in the dedicated WAL directory (`WALDir()`
is `DedicatedWALDir`, non-empty, `config.go:302-307`) of the fresh area, which succeeds there (its
failure is `lg.Panic`, excluded by the area's facts, `walAreaFresh`), then `SetUnsafeNoFsync` if
configured; `&bootstrappedWAL{lg: cfg.Logger, w: w}` (`:878-881`). With `wal != nil`, neither `cfg` nor
`cl` is read.

(Claim #34 stage 4, 2026-11-25; ledger, "`bootstrapStorage.spec` without `UnsafeNoFsync = false`") **The
first start only with `cfg.UnsafeNoFsync` false**: otherwise `bootstrapNewWAL` calls
`w.SetUnsafeNoFsync()` (`:728-730`), which sets the WAL's `unsafeNoSync`, and the open WAL `wal.bootOk`
describes (its handle, `walOpenWS`, holds `unsafeNoSync ↦ false`: its `Sync`s fsync) is not the WAL Go
has. Through `bootstrapNewWAL` (`bootstrapNewWAL.spec`). -/
abbrev bootstrapStorage.spec : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bkl wl c : Loc) (bc : bootstrappedCluster)
    (dq dqc : DFrac) (cid : w64),
  (wl = null → cfg.UnsafeNoFsync' = false) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      (if wl = null then
        zapLoggerOk cfg.Logger' ∗ bootFs.walPart cfg ∗ c ↦{dq} bc ∗
          membership.rcCidAddr bc.cl' ↦{dqc} cid
      else True) }}
    (App (App (App (App (Val (@! bootstrapStorage)) (Val #cfg)) (Val #bkl)) (Val #wl)) (Val #c))
  {{ (s : Loc), RET #s;
      if wl = null then
        ∃ (sto : bootstrappedStorage) (bw : bootstrappedWAL), s ↦ sto ∗ sto.wal' ↦ bw ∗
          ⌜sto.backend' = bkl ∧ bw.lg' = cfg.Logger' ∧ bw.haveWAL' = false ∧ bw.st' = null ∧
            bw.ents' = slice.nil ∧ bw.snapshot' = null ∧ bw.meta' = null⌝ ∗
          wal.bootOk cfg bc.nodeID' cid bw.w' ∗
          c ↦{dq} bc ∗ membership.rcCidAddr bc.cl' ↦{dqc} cid
      else s ↦ bootstrappedStorage.mk bkl wl }}

/-- **The first start's case of `bootstrapStorage.spec`** (`wl = nil`), as `bootstrap`'s first start
uses it. -/
theorem bootstrapStorage.spec_fresh (h : bootstrapStorage.spec (GF := GF) (hG := hG)) :
    ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bkl c : Loc) (bc : bootstrappedCluster)
      (dq dqc : DFrac) (cid : w64),
    cfg.UnsafeNoFsync' = false →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        zapLoggerOk cfg.Logger' ∗ bootFs.walPart cfg ∗ c ↦{dq} bc ∗
        membership.rcCidAddr bc.cl' ↦{dqc} cid }}
      (App (App (App (App (Val (@! bootstrapStorage)) (Val #cfg)) (Val #bkl)) (Val #(null : Loc)))
        (Val #c))
    {{ (s : Loc), RET #s;
        ∃ (sto : bootstrappedStorage) (bw : bootstrappedWAL), s ↦ sto ∗ sto.wal' ↦ bw ∗
          ⌜sto.backend' = bkl ∧ bw.lg' = cfg.Logger' ∧ bw.haveWAL' = false ∧ bw.st' = null ∧
            bw.ents' = slice.nil ∧ bw.snapshot' = null ∧ bw.meta' = null⌝ ∗
          wal.bootOk cfg bc.nodeID' cid bw.w' ∗
          c ↦{dq} bc ∗ membership.rcCidAddr bc.cl' ↦{dqc} cid }} := by
  intro cfg bkl c bc dq dqc cid Hnf
  have h' := h cfg bkl null c bc dq dqc cid (fun _ => Hnf)
  simp only [↓reduceIte] at h'
  exact h'

end spec

end EtcdGrove
end Perennial
