/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootFsTouchMember.lean` (#85 route A, step A7, 2026-12-10):
`TouchDirAll(lg, cfg.MemberDir())` on the start: `bootFs.touchMember_law_holds` (`BootFsMemberLaws.lean`) over
`TouchDirAll.spec` (`.absent`) at every file-extension instance (the WAL Link's `fileutil.wp_TouchDirAll`), given the
program's file-extension instances (`bootFs.fsCtx.law`, an environment premise: the law's post is at them, its pre at
the WAL area's). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootFsTouchMember
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFsMemberLaws

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem bootFsTouchMember.wp_proof
    (hT : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (hC : bootFs.fsCtx.law (GF := GF)) :
    bootFsTouchMember.spec (GF := GF) (hG := hG) :=
  bootFs.touchMember_law_holds hT hC

end proof

end EtcdGrove
end Perennial
