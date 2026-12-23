module

public import Spec.k8s_io.utils.lru.New
public import Spec.k8s_io.utils.internal.third_party.forked.golang.golang_lru.New
public import Proof.k8s_io.utils.internal.third_party.forked.golang.golang_lru.Fraction
public import Perennial.IrisLib.BI

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.lru
open Iris Iris.BI Iris.ProofMode k8s_io.utils.lru

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [k8s_io.utils.lru.Assumptions]

instance lockInv_fractional (ptr : Loc) (max : w64) :
    Fractional (lockInv (GF := GF) ptr max) := by
  unfold lockInv
  exact fractional_exists_agree (innerLru.ownCache ptr max)
    (fun _ => inferInstance) (innerLru.ownCache_agree ptr max)

theorem New.wp_proof (innerNew : innerLru.New.spec (GF := GF) (hG := hG)) :
    New.spec (GF := GF) (hG := hG) := by
  intro max
  wp_start
  iapply wp_fupd
  wp_auto
  wp_apply +noauto innerNew as %ptr ⟨%s, %_, HinnerCache⟩
  wp_pures
  wp_alloc c as Hc
  wp_auto
  iStructNamed Hc
  imod (update_into_persistently (P := structFieldRef Cache go!"cache" c ↦ ptr))
    $$ cache with #Hptr
  imod sync.init_RWMutex (lockInv ptr max) (structFieldRef Cache go!"lock" c)
    $$ [HinnerCache] lock with Hslots
  · inext
    iunfold lockInv
    iexists s
    iexact HinnerCache
  icases sync.ownRWMutex_slots_guard _ _ $$ Hslots with ⟨Hslots, #Hguard⟩
  imodintro
  iapply HΦ
  isplitr
  · iunfold isCache
    iexists ptr
    iframe #
  iapply BigSepL.bigSepL_impl $$ Hslots
  iintro !> %_ %_ %_ Hslot
  iunfold reader
  iexists ptr
  iframe Hptr Hslot

end Perennial.EtcdGrove.lru
