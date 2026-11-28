/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__GetHealthNotifier.lean` (pr-nocrash
etcd#22675). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__GetHealthNotifier
public import Perennial.Proof.sync.atomic.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem EtcdServer.GetHealthNotifier.wp_proof :
    EtcdServer.GetHealthNotifier.spec (GF := GF) (hG := hG) := by
  intro s
  wp_start as #Hreg
  iunfold srvHealthReg at Hreg
  try wp_auto
  wp_apply_core (sync.atomic.Pointer.wp_Load (T' := GoSlice) (go.GoType.SliceType HealthNotifier.ty)
    (srvHealthRegAddr s) (DFrac.own 1)) $$ [] [-]
  · iPkgInit
  iinv Hreg with >Hi Hclose
  iunfold srvHealthRegBody at Hi
  icases Hi with ⟨%p0, Hp, #Hor⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  simp only [sync.atomic.ownPointer_unseal, sync.atomic.ownPointerDef]
  iexists p0
  iframe Hp
  iintro Hp
  imod Hmask with -
  imod Hclose $$ [Hp] with -
  · inext; iunfold srvHealthRegBody; iexists p0; iframe Hp; iexact Hor
  imodintro
  try wp_auto
  wp_if_destruct
  · try wp_auto
    iapply HΦ
    ipureintro; left; rfl
  · try wp_func_lits
    try wp_auto
    wp_alloc pr as Hpr
    try wp_auto
    iapply HΦ
    ipureintro; right; exact ⟨_, rfl⟩

end proof

end EtcdGrove
end Perennial
