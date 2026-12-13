/- Lean-first (no Rocq counterpart).

**The unborn WAL store's operations at the skeleton's statements** (milestone 1, rows C2-C5; d4 hSC, 2026-12-11): the
skeleton's `walU.Exist.spec`, `walU.Unsaved.spec`, `walU.Discard.spec` and `walU.Create.spec` (`skel/Specs/BootOps.lean`)
at the realization `FW ℓ L` (`WalU.lean`), in the generation `L` whose Go context is the deployment's
(`L.goose_go_local_context = lctx`, so `atCtx L` is `L`), for a configuration whose WAL directory is the store's
(`cfg.DedicatedWALDir' = ℓ.dir`; `bootstrap.go:75-96`, `bootstrapNewWAL` all call the WAL package at `cfg.WALDir()`,
I-F). The WAL package's specs are hypotheses (`wal.Exist.specFree`, `wal.Unsaved.spec`, `wal.Discard.spec`,
`wal.Create.specNE`); the linking module passes their proofs.

Defs tier: every callee spec is a hypothesis. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUCreate
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.BootOps

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalU

open Iris Iris.BI Iris.ProofMode Fs

section inst
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext] [inj : go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
include sem wal_sem inj

/-- C2 at the skeleton's statement. -/
theorem walU_exist_spec
    (hEx : ∀ (L0 : GooseLocalGS GF), letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L0⟩;
      ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Exist.specFree (GF := GF) walCodec walSrvMr)
    (ℓ : WalLoc) (L : GooseLocalGS GF) (hL : L.goose_go_local_context = lctx)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdir : cfg.DedicatedWALDir' = ℓ.dir) :
    walU.Exist.spec (hG := ⟨G, atCtx L⟩) (FW ℓ L) cfg := by
  obtain ⟨L1, rfl⟩ : ∃ L1, L = atCtx L1 := ⟨L, by cases L; subst hL; rfl⟩
  intro γw
  exact walU_exist (hG := ⟨G, atCtx L1⟩) (hEx L1) ℓ cfg.DedicatedWALDir' hdir γw

/-- C3 at the skeleton's statement. -/
theorem walU_unsaved_spec
    (hUn : ∀ (L0 : GooseLocalGS GF), letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L0⟩;
      ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    (ℓ : WalLoc) (L : GooseLocalGS GF) (hL : L.goose_go_local_context = lctx)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdir : cfg.DedicatedWALDir' = ℓ.dir) :
    walU.Unsaved.spec (hG := ⟨G, atCtx L⟩) (FW ℓ L) cfg := by
  obtain ⟨L1, rfl⟩ : ∃ L1, L = atCtx L1 := ⟨L, by cases L; subst hL; rfl⟩
  intro γw
  simp only [FW]
  iintro %Φ Hpre HΦ
  iapply (walU_unsaved (hG := ⟨G, atCtx L1⟩) (hUn L1) ℓ cfg.DedicatedWALDir' hdir cfg.Logger' γw) $$ %Φ Hpre
  inext
  iintro %b %err H
  iapply HΦ
  ileft; iexact H

/-- (ledger 2026-12-11) The `haveWAL` path at a torn first `Save`: vacuous in M1 (`walHardU := False`). -/
theorem walU_backendHard_spec (ℓ : WalLoc) (L : GooseLocalGS GF) (D : DataUI GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    walU.backendHard.spec (hG := ⟨G, atCtx L⟩) (FW ℓ L) D cfg := by
  intro _ _ γw γd ss Lk Ir
  simp only [FW]
  iintro %Φ ⟨-, -, -, -, -, -, -, Hf, -⟩ -
  iexfalso; iexact Hf

/-- (ledger 2026-12-11) Vacuous in M1 (`walHardBU := False`). -/
theorem walU_dirWHard_spec (ℓ : WalLoc) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    walU.dirWHard.spec (hG := ⟨G, atCtx L⟩) (FW ℓ L) cfg := by
  intro γw bkl
  simp only [FW]
  iintro %Φ ⟨-, Hf⟩ -
  iexfalso; iexact Hf

/-- (ledger 2026-12-11) Vacuous in M1 (`walHardBU := False`). -/
theorem walU_openHard_spec (ℓ : WalLoc) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    walU.openHard.spec (hG := ⟨G, atCtx L⟩) (FW ℓ L) cfg := by
  intro γw bkl
  simp only [FW]
  iintro %Φ ⟨-, -, Hf⟩ -
  iexfalso; iexact Hf

/-- C4 at the skeleton's statement. -/
theorem walU_discard_spec
    (hDis : ∀ (L0 : GooseLocalGS GF), letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L0⟩;
      ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Discard.spec (GF := GF) walSrvMr)
    (ℓ : WalLoc) (L : GooseLocalGS GF) (hL : L.goose_go_local_context = lctx)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdir : cfg.DedicatedWALDir' = ℓ.dir) :
    walU.Discard.spec (hG := ⟨G, atCtx L⟩) (FW ℓ L) cfg := by
  obtain ⟨L1, rfl⟩ : ∃ L1, L = atCtx L1 := ⟨L, by cases L; subst hL; rfl⟩
  intro γw Q
  exact walU_discard (hG := ⟨G, atCtx L1⟩) (hDis L1) ℓ cfg.DedicatedWALDir' hdir cfg.Logger' γw Q

/-- C5 at the skeleton's statement. -/
theorem walU_create_spec
    (hCr : ∀ (L0 : GooseLocalGS GF), letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L0⟩;
      ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Create.specNE (GF := GF) walSrvP walSrvMr)
    (ℓ : WalLoc) (L : GooseLocalGS GF) (hL : L.goose_go_local_context = lctx)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdir : cfg.DedicatedWALDir' = ℓ.dir) :
    walU.Create.spec (hG := ⟨G, atCtx L⟩) (FW ℓ L) cfg := by
  obtain ⟨L1, rfl⟩ : ∃ L1, L = atCtx L1 := ⟨L, by cases L; subst hL; rfl⟩
  intro lg mp id cid γw Q
  exact walU_create (hG := ⟨G, atCtx L1⟩) (hCr L1) ℓ cfg.DedicatedWALDir' hdir lg mp id cid γw Q

end inst

end WalU
end Skel
end etcd_dist
end EtcdGrove
end Perennial
