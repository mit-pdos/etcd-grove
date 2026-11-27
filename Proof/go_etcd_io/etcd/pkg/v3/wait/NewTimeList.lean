/-
Proof of `Spec/go_etcd_io/etcd/pkg/v3/wait/NewTimeList.lean`. Lean-first (no Rocq counterpart); the
request path's unit 4b.
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.wait.NewTimeList

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.wait.Assumptions]

theorem wait.NewTimeList.wp_proof : wait.NewTimeList.spec (GF := GF) (hG := hG) := by
  intro hRB P
  wp_start as ⟨#HP0, #Hmono⟩
  ihave #Hcl := waitClosecInit_of_pkg $$ Hpkg
  iapply wp_fupd
  (try wp_auto)
  wp_apply (wp_map_make1 (K := w64) (V := Loc)) as %mref Hm
  irename «$r0» => Htl
  generalize «$r0_ptr» = tl at *
  iStructNamed Htl
  ipersist m
  imod (receipt_zero (GF := GF)) with Hr0
  ihave Hsl0 : (slice.nil ↦* ([] : List w64) : IProp GF) $$ []
  · iapply ownSlice_nil
  ihave Hcap0 : (ownSliceCap w64 slice.nil (DFrac.own 1) : IProp GF) $$ []
  · iapply ownSliceCap_nil
  imod sync.init_Mutex (timeListR tl mref P) ⊤ (tlLockAddr tl) $$ l [lastTriggerDeadline Hm h Hr0 Hsl0 Hcap0] with #Hmu
  · inext
    iunfold timeListR
    iexists (0 : w64), ∅, slice.nil, []
    iframe lastTriggerDeadline Hm
    isplitr
    · rw [show (0 : w64) = W64 0 from rfl]; iexact HP0
    isplitl [h]
    · iexact h
    isplitl [Hsl0 Hcap0]
    · iunfold dheapOwn; iframe Hsl0 Hcap0
    isplitl [Hr0]
    · iexact Hr0
    isplitr
    · ipureintro; simp
    iapply BigSepM.bigSepM_empty.2
    itrivial
  imodintro
  iapply HΦ
  iunfold isTimeList
  iexists mref
  iframe #
  ipureintro; exact ReceiptBoundLe.le _

end proof

end EtcdGrove
end Perennial
