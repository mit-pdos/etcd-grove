/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__AddHealthNotifier.lean` (pr-nocrash
etcd#22675): the `CompareAndSwap` loop, over the registry's invariant (`srvHealthReg`). Lean-first (no
Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__AddHealthNotifier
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

theorem EtcdServer.AddHealthNotifier.wp_proof :
    EtcdServer.AddHealthNotifier.spec (GF := GF) (hG := hG) := by
  intro s n
  wp_start as ⟨#Hreg, %Hn⟩
  iunfold srvHealthReg at Hreg
  try wp_auto
  rcases Hn with rfl | ⟨t, p, rfl⟩
  · try wp_auto
    iapply HΦ; itrivial
  try wp_auto
  ipersist s
  ipersist n
  wp_for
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
  -- `next = append(next, (*old)...)` when `old` is set: `next` some slice with its capacity
  ihave Hnx : (∃ (sl1 : GoSlice) (l1 : List GoInterface), next_ptr ↦ sl1 ∗ sl1 ↦* l1 ∗
      ownSliceCap GoInterface sl1 (DFrac.own 1)) $$ [next]
  · iexists slice.nil, []
    iframe next
    isplitl
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_if_destruct
  · icases Hnx with ⟨%sl1, %l1, next, Hs1, Hc1⟩
    try wp_auto
    wp_apply wp_slice_literal (V := GoInterface) (l := [interface.mkOk (go.GoType.PointerType t) #p])
    isplitr
    · ipureintro; rfl
    iintro %sn ⟨Sn, -⟩
    wp_apply (wp_slice_append (V := GoInterface) sl1 _ _ _ (DFrac.own 1)) $$ [$Hs1 $Hc1 $Sn]
      as %sl3 ⟨Hs3, Hc3, -⟩
    try wp_auto
    ipersist Hs3
    ipersist next
    wp_apply_core (sync.atomic.Pointer.wp_CompareAndSwap (T' := GoSlice) (go.GoType.SliceType HealthNotifier.ty)
      (srvHealthRegAddr s) _ next_ptr) $$ [] [-]
    · iPkgInit
    iinv Hreg with >Hi Hclose
    iunfold srvHealthRegBody at Hi
    icases Hi with ⟨%v, Hp, #Hor2⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    inext
    simp only [sync.atomic.ownPointer_unseal, sync.atomic.ownPointerDef]
    iexists v, (DFrac.own 1)
    iframe Hp
    isplitr
    · ipureintro; split <;> rfl
    iintro Hp
    imod Hmask with -
    imod Hclose $$ [Hp] with -
    · inext; iunfold srvHealthRegBody; iexists _; iframe Hp
      by_cases hv : v = null
      · simp only [hv, ↓reduceIte]
        iright; iexists sl3, _; iframe Hs3 next
      · simp only [hv, ↓reduceIte]
        iexact Hor2
    imodintro
    try wp_auto
    wp_if_destruct
    · wp_for_post
      iapply HΦ
      try itrivial
    · wp_for_post
      iframe
  · icases Hor with (%Hnil | ⟨%sl, %l, #Hpsl, #Hsl⟩)
    · contradiction
    icases Hnx with ⟨%sl1, %l1, next, Hs1, Hc1⟩
    try wp_auto
    wp_apply (wp_slice_append (V := GoInterface) sl1 l1 sl l DFrac.discard) $$ [$Hs1 $Hc1 $Hsl]
      as %sl2 ⟨Hs2, Hc2, -⟩
    try wp_auto
    wp_apply wp_slice_literal (V := GoInterface) (l := [interface.mkOk (go.GoType.PointerType t) #p])
    isplitr
    · ipureintro; rfl
    iintro %sn ⟨Sn, -⟩
    wp_apply (wp_slice_append (V := GoInterface) sl2 _ _ _ (DFrac.own 1)) $$ [$Hs2 $Hc2 $Sn]
      as %sl3 ⟨Hs3, Hc3, -⟩
    try wp_auto
    ipersist Hs3
    ipersist next
    wp_apply_core (sync.atomic.Pointer.wp_CompareAndSwap (T' := GoSlice) (go.GoType.SliceType HealthNotifier.ty)
      (srvHealthRegAddr s) _ next_ptr) $$ [] [-]
    · iPkgInit
    iinv Hreg with >Hi Hclose
    iunfold srvHealthRegBody at Hi
    icases Hi with ⟨%v, Hp, #Hor2⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    inext
    simp only [sync.atomic.ownPointer_unseal, sync.atomic.ownPointerDef]
    iexists v, (DFrac.own 1)
    iframe Hp
    isplitr
    · ipureintro; split <;> rfl
    iintro Hp
    imod Hmask with -
    imod Hclose $$ [Hp] with -
    · inext; iunfold srvHealthRegBody; iexists _; iframe Hp
      by_cases hv : v = p0
      · simp only [hv, ↓reduceIte]
        iright; iexists sl3, _; iframe Hs3 next
      · simp only [hv, ↓reduceIte]
        iexact Hor2
    imodintro
    try wp_auto
    wp_if_destruct
    · wp_for_post
      iapply HΦ
      try itrivial
    · wp_for_post
      iframe

end proof

end EtcdGrove
end Perennial
