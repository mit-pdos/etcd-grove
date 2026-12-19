/- The maintenance counters record successful checks for the result note. Their values never
decide whether the workload panics, so the mutex protects three arbitrary Go integers. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section counts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

def maintCountInv (cnt : Loc) : IProp GF :=
  iprop(∃ d h a : w64,
    structFieldRef client.maintCount go!"defrags" cnt ↦ d ∗
    structFieldRef client.maintCount go!"compared" cnt ↦ h ∗
    structFieldRef client.maintCount go!"alarmList" cnt ↦ a)

/-- Reassemble the invariant after any increment or the final read in `RunMaint`. -/
theorem maintCountInv_close (cnt : Loc) (d h a : w64) :
    structFieldRef client.maintCount go!"defrags" cnt ↦ d ∗
    structFieldRef client.maintCount go!"compared" cnt ↦ h ∗
    structFieldRef client.maintCount go!"alarmList" cnt ↦ a ⊢ maintCountInv (GF := GF) cnt := by
  iintro H
  iunfold maintCountInv
  iexists d, h, a
  iexact H

variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- The persistent handle shared by all rounds and by the final alarm check. -/
def isMaintCount (cnt : Loc) : IProp GF :=
  iprop(∃ γ, sync.isMutex γ (structFieldRef client.maintCount go!"mu" cnt) (maintCountInv cnt))

instance isMaintCount_persistent (cnt : Loc) : Persistent (isMaintCount (GF := GF) cnt) := by
  unfold isMaintCount
  infer_instance

theorem isMaintCount_alloc (cnt : Loc) (E : CoPset) :
    cnt ↦ zero_val client.maintCount ⊢ |={E}=> isMaintCount (GF := GF) cnt := by
  iintro H
  iStructNamed H
  iunfold isMaintCount
  iapply sync.init_Mutex (maintCountInv cnt) E _ $$ mu
  inext
  let z := zero_val client.maintCount
  iapply maintCountInv_close cnt z.defrags' z.compared' z.alarmList'
  iframe defrags compared alarmList

-- A lock, increment and unlock as in defragOne, after resolving the field references.
example (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) (cnt : Loc) :
    let m := structFieldRef client.maintCount go!"mu" cnt
    let f := structFieldRef client.maintCount go!"defrags" cnt
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ isMaintCount cnt }}
      (Seq (App (Val (m @!! go.GoType.PointerType sync.Mutex.ty @!! go!"Lock")) (Val #()))
        (Seq (App (Val (GoInstruction (GoStore go.int)))
          (Pair (Val #f) (App (Val (GoInstruction (GoOp GoPlus go.int)))
            (Pair (App (Val (GoInstruction (GoLoad go.int))) (Val #f)) (Val #(W64 1))))))
          (App (Val (m @!! go.GoType.PointerType sync.Mutex.ty @!! go!"Unlock")) (Val #()))))
    {{ RET #(); True }} := by
  intro m f
  iintro %Φ ⟨#Hpkg, #Hcnt⟩ HΦ
  iunfold isMaintCount at Hcnt
  icases Hcnt with ⟨%γ, #Hmu⟩
  wp_apply wp_Lock γ m (maintCountInv cnt) $$ [] as ⟨Hown, Hinv⟩
  · iframe #
  iunfold maintCountInv at Hinv
  icases Hinv with ⟨%d, %h, %a, Hd, Hh, Ha⟩
  wp_auto
  wp_apply wp_Unlock γ m (maintCountInv cnt) $$ [Hown Hd Hh Ha]
  · iframe Hmu Hown
    inext
    iapply maintCountInv_close cnt (d + W64 1) h a
    iframe Hd Hh Ha
  iapply HΦ
  itrivial

end counts

end etcd_dist_client
end EtcdGrove
end Perennial
