/-
**`existBefore.dir.law`'s case `(gen, fresh)`** (#99 boot8, 2026-12-19; the lead's ruling: proved, not a hypothesis of
theorems A/C). Lean-first. A defs module: the theorem takes `wal.Exist.spec` (at the WAL area's instances) as `hE`, as
`ExistBeforeProofs.lean`'s cases do; `ExistBeforeGenFreshLinked.lean` passes the WAL Link's `walfs.wal.wp_Exist`.

`bootFirstK_step5`'s argument, once per arm of the fresh data directory's WAL area (`walAreaFreshAK`,
`walAreaBlankAK`, `walAreaUnnamedAK`): the WAL directory's state read from the keep slot (`bootFirstK_existAU`, at
code's half of the row's state ghost `γw`), the call's resources from the area (the area's call permission, whole in
the fresh arm; in the blank and unnamed arms its half on the area's root and `walFilesRK`'s half on the WAL directory,
the same key, `walArea_callKey_dir`), the slot's generation the caller's (`SrvCustody.atHeap`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ExistBeforeProofs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.E.BootFirstKRm

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`existBefore.dir.law`'s case `(gen, fresh ctxs)`** (see the file header). -/
theorem existBefore.dir_gen_fresh_of
    (hE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (X : SrvKeepCtx) (L : GooseLocalGS GF) (γph γt : GName) (kr : SrvKeepKey GF)
    (KbL KbcL : GooseLocalGS GF → SrvKN GF → IProp GF) (ctxs : List (List w8)) (γ : SrvRaft) (ρ : ReqNames)
    (id : w64) (dd : GoString) (hat : (SrvCustody.gen X L γph γt kr KbL KbcL).atHeap (hG := hG)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
        srvMemberDir (.gen X L γph γt kr KbL KbcL) γ ρ id dd (.fresh ctxs) }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #(srvWalDirOf dd)))
    {{ (b : Bool), RET #b; srvMemberDir (.gen X L γph γt kr KbL KbcL) γ ρ id dd (.fresh ctxs) }} := by
  sorry

end proofs

end EtcdGrove
end Perennial

end
