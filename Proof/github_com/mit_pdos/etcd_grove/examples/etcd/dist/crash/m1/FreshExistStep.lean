/-
**The dist member's `wal.Exist(cfg.WALDir())` before `NewServer` on a first start's WAL store** (#99 boot6, 2026-12-19).
Lean-first. A defs module.

`MainLogger` (`examples/etcd/dist/server/server.go`, f8b106da6e0) reads `restart := wal.Exist(cfg.WALDir())` before
`etcdserver.NewServer(cfg)`. On the crash boot's first start (`X04.newServerFresh_law_guarded_lx`), the WAL store is
the unexamined probe `walProbeU` (`WalU.lean`), which `NewServer`'s `bootstrap` examines itself. `walU_exist` takes the
probe to `isWalStoreU` (`false`) or `walSeenU` (`true`); both give the probe back (`walProbeU_of_exist`), since the
probe holds the store at any pin: `Exist` only reads (`server/storage/wal/util.go:36-42`), so `bootstrap`'s own
`Exist` (`bootstrap.go:77`) sees the same store.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUOps

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalU

open Iris Iris.BI Iris.ProofMode Fs

section probe
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The examined store is a probe again** (see the file header): the free name forgotten
(`walAreaResFree_res`). -/
theorem walProbeU_of_isWalStoreU (ℓ : WalLoc) (γw : GName) : isWalStoreU (GF := GF) ℓ γw ⊢ walProbeU ℓ γw := by
  iintro H
  iunfold isWalStoreU at H
  icases H with ⟨%i, %p, %x, H, Hh⟩
  iunfold walStoreAtF at H
  icases H with ⟨%a, %ha, Hsi, Hai, Hak, Hv⟩
  iunfold walProbeU
  iexists (i, p, false, x)
  iframe Hh
  iunfold walStoreAt
  iexists a
  iframe Hsi Hai Hv
  isplitr
  · ipureintro; exact ha
  iunfold walAreaFreshAKF at Hak
  iunfold walAreaFreshAK
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  icases Hak with ⟨%hp, Hok, Hdd, Hpath, Hres, Hcp, Htok⟩
  iframe Hok Hdd Hpath Hcp Htok
  isplitr
  · ipureintro; exact hp
  icases Hres with (Hres | ⟨-, Hres⟩)
  · iapply WalFs.walAreaResFree_res $$ Hres
  · iexact Hres

/-- **The store seen with a WAL is a probe again** (see the file header). -/
theorem walProbeU_of_walSeenU (ℓ : WalLoc) (γw : GName) : walSeenU (GF := GF) ℓ γw ⊢ walProbeU ℓ γw := by
  iintro H
  iunfold walSeenU at H
  icases H with ⟨%i, %m, %x, H, Hh⟩
  iunfold walProbeU
  iexists (i, true, m, x)
  iframe H Hh

/-- **`Exist`'s two answers give the probe back**. -/
theorem walProbeU_of_exist (ℓ : WalLoc) (γw : GName) (b : Bool) :
    (⌜b = false⌝ ∗ isWalStoreU (GF := GF) ℓ γw) ∨ (⌜b = true⌝ ∗ walSeenU ℓ γw) ⊢ walProbeU ℓ γw := by
  iintro (⟨-, H⟩ | ⟨-, H⟩)
  · iapply walProbeU_of_isWalStoreU $$ H
  · iapply walProbeU_of_walSeenU $$ H

end probe

end WalU
end Skel
end etcd_dist
end EtcdGrove
end Perennial

end
