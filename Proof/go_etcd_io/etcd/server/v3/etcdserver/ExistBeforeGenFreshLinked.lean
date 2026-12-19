/-
**`existBefore.dir.law`'s case `(gen, fresh)`, linked** (#99 boot8, 2026-12-19). Lean-first. A linking module
(`*Linked`): `ExistBeforeGenFresh.lean`'s `existBefore.dir_gen_fresh_of` at the WAL Link's `walfs.wal.wp_Exist`, as
`ExistBeforeLinked.lean` does for `existBefore.fresh.law`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ExistBeforeGenFresh
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`existBefore.dir.law` at `(gen, fresh ctxs)`**, at the WAL Link's `Exist`. -/
theorem existBefore.dir_gen_fresh_holds [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (X : SrvKeepCtx) (L : GooseLocalGS GF) (γph γt : GName) (kr : SrvKeepKey GF)
    (KbL KbcL : GooseLocalGS GF → SrvKN GF → IProp GF) (ctxs : List (List w8)) (γ : SrvRaft) (ρ : ReqNames)
    (id : w64) (dd : GoString) (hat : (SrvCustody.gen X L γph γt kr KbL KbcL).atHeap (hG := hG)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
        srvMemberDir (.gen X L γph γt kr KbL KbcL) γ ρ id dd (.fresh ctxs) }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #(srvWalDirOf dd)))
    {{ (b : Bool), RET #b; srvMemberDir (.gen X L γph γt kr KbL KbcL) γ ρ id dd (.fresh ctxs) }} :=
  existBefore.dir_gen_fresh_of (_root_.Perennial.EtcdGrove.walfs.wal.wp_Exist walCodec walSrvMr) X L γph γt kr KbL KbcL
    ctxs γ ρ id dd hat

end linked

end EtcdGrove
end Perennial

end
