/-
`(*fifo).Pending` (`schedule.go`): `len(f.pendings)` under `f.mu`, unlocked by a deferred
`Unlock`. Lean-first; pr-nocrash etcd#22496 (2026-11-27).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.schedule.fifo__Pending

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3 schedule

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.schedule.Assumptions]

theorem schedule.fifo.Pending.wp_proof : schedule.fifo.Pending.spec (GF := GF) (hG := hG) := by
  intro l γ F
  wp_start as #Hf
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold fifoIs at Hf
  iNamed Hf
  -- the named result is allocated before the defer frame
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  (try wp_auto)
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlk, HI⟩
  iunfold fifoLockInv at HI
  iNamed HI
  (try wp_auto)
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlk Hpend Hsl Hcap Hsch Hfin Hcf Hrs Hq Hitems Hbaton Hst]
  · inext
    iunfold fifoLockInv
    iexists sl, js, items, rs, L, b, cf, sc, fn
    simp only [named]
    iframe
    ipureintro; exact Hjs
  (try wp_auto)
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
