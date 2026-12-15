/- Lean-first (no Rocq counterpart). I-L, I-B.
Proof of `Spec/.../consistentIndex__SetBackendNC.lean` via Perennial's public `wp_atomic_nc` +
`wp_swap_bytes_typed` (zero changes to `perennial`, zero new axioms). Proof tier. -/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetBackendNC
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetConsistentIndex

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex
  go_etcd_io.etcd.server.v3.storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `sync.atomic.StoreUint64` exposing `notCrashed` before the atomic step (`wp_atomic_nc`). -/
theorem sync.atomic.wp_StoreUint64_nc [sync.atomic.Assumptions] (addr : Loc) (v : w64) :
    ⊢ ∀ Φ : val → IProp GF, isPkgInit (PROP := IProp GF) pkg_id.sync.atomic -∗
      (|NC={⊤, ∅}=> ▷ ∃ oldv : w64, addr ↦ oldv ∗ (addr ↦ v ={∅, ⊤}=∗ Φ #())) -∗
      WP (App (App (Val (@! sync.atomic.StoreUint64)) (Val #addr)) (Val #v)) {{ Φ }} := by
  wp_start as _
  wp_bind (SwapBytes _ _ _)
  iapply wp_atomic_nc (SwapBytes 8 (Val #addr) (Val #v)) _ rfl
  iintro Hnc
  imod HΦ $$ Hnc with ⟨Hnc, HΦ⟩
  imodintro
  iframe Hnc
  icases HΦ with ⟨%oldv, Haddr, HΦ⟩
  wp_apply_core wp_swap_bytes_typed _ _ addr oldv v $$ Haddr
  iintro Haddr
  imod HΦ $$ Haddr with HΦ
  imodintro
  wp_pures
  iexact HΦ

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions]

/-- `consistentIndex.SetConsistentIndex` exposing `notCrashed` inside its AU (`⊤ \ ↑ciN`). -/
theorem consistentIndex.SetConsistentIndex.wp_proofNC (ci : Loc) (γ : CINames)
    (P : w64 → w64 → w64 → IProp GF) (v term rt : w64) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
        isCI ci γ P ∗ ciRaftTerm γ rt ∗ (⌜v = W64 0⌝ ∨ □ P v term rt)) -∗
      (|NC={⊤ \ ↑ciN, ∅}=> ∃ k : w64, ciIdx γ k ∗ (ciIdx γ v ={∅, ⊤ \ ↑ciN}=∗ (ciRaftTerm γ rt -∗ Φ #()))) -∗
      WP (App (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"SetConsistentIndex"))
        (Val #v)) (Val #term)) {{ Φ }} := by
  wp_start as ⟨#Hci, Hrt, #HP⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hatomic : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  wp_apply wp_with_defer as %defer defer
  unfold isCI
  icases Hci with ⟨#Hinv, -, #Hpmu⟩
  (try wp_auto)
  icases Hpmu with ⟨%γHpmu, #Hpmu⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Hpmu] as ⟨Hlocked, HL⟩
  iunfold ciPairInv at HL
  icases HL with ⟨%kl, %tl, %rtl, Hpk, Hterm, Hrtf, Hrtg, -, #HrsP⟩
  iunfold ciRaftTerm at Hrt
  icases Hrt with ⟨Hrt, Hrs⟩
  icombine Hrt Hrtg gives %Heqr
  obtain ⟨_, rfl⟩ := Heqr
  (try wp_auto)
  wp_apply_core sync.atomic.wp_StoreUint64_nc $$ [] [HΦ Hpk Hterm Hrt Hrs Hrtf Hrtg Hlocked defer ci term]
  · iPkgInit
  iintro Hnc
  iinv Hinv with Hi Hclose
  imod HΦ $$ Hnc with ⟨Hnc, %k, Hk, HΦ⟩
  imodintro
  iframe Hnc
  inext
  unfold ciInv
  icases Hi with ⟨%k0, Hidx, Hg, Hpk0⟩
  iexists k0
  iframe Hidx
  iintro Hidx
  unfold ciIdx
  imod ghostVar_update_halves v $$ Hk Hg with ⟨Hk, Hg⟩
  imod ghostVar_update_halves v $$ Hpk Hpk0 with ⟨Hpk, Hpk0⟩
  imod HΦ $$ Hk with HΦ
  imod Hclose $$ [Hidx Hg Hpk0] with -
  · inext; iexists v; iframe
  imodintro
  (try wp_auto)
  wp_apply_core sync.atomic.wp_StoreUint64 $$ [] [HΦ Hpk Hterm Hrt Hrs Hrtf Hrtg Hlocked defer]
  · iPkgInit
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists tl
  iframe Hterm
  iintro Hterm
  imod Hmask with -
  imodintro
  (try wp_auto)
  wp_apply sync.Mutex.wp_Unlock $$ [$Hpmu $Hlocked Hpk Hterm Hrtf Hrtg]
  · inext; iunfold ciPairInv; iexists v, term, rt; iframe Hpk Hterm Hrtf Hrtg HP HrsP
  iapply HΦ
  iunfold ciRaftTerm
  iframe Hrt Hrs

/-- `consistentIndex.SetBackend.wp_proofNC`: proves `consistentIndex.SetBackend.specNC` with standard axioms only. -/
theorem consistentIndex.SetBackend.wp_proofNC :
    consistentIndex.SetBackend.specNC (GF := GF) (hG := hG) := by
  intro ci γ P b0 be rt
  wp_start as ⟨#Hci, Hown, Hrt⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_apply wp_with_defer as %defer defer
  unfold isCI
  icases Hci with ⟨#Hinv, #Hmu, #Hpmu⟩
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, HL⟩
  iunfold ciLockInv at HL
  iunfold ciOwner at Hown
  icases HL with ⟨%b1, Hb1⟩
  icombine Hown Hb1 gives %Heq
  subst Heq
  ihave Hb := (ciBe_halves ci b0).1 $$ [Hown Hb1]
  · iframe
  wp_auto
  ihave ⟨Hb, Hb'⟩ := (ciBe_halves ci be).2 $$ Hb
  wp_apply_core (consistentIndex.SetConsistentIndex.wp_proofNC ci γ P (W64 0) (W64 0) rt)
      $$ [Hrt] [HΦ Hb Hb' Hlocked defer]
  · iframe Hpkg Hrt; unfold isCI; iframe Hinv Hmu Hpmu; ileft; ipureintro; rfl
  iintro Hnc
  imod HΦ $$ Hnc with ⟨Hnc, %k, Hk, HΦ⟩
  imodintro
  iframe Hnc
  iexists k
  iframe Hk
  iintro Hk
  imod HΦ $$ Hk with HΦ
  imodintro
  iintro Hrt
  wp_auto
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hb']
  · inext; iunfold ciLockInv; iexists be; iexact Hb'
  iapply HΦ $$ [Hb] Hrt
  iunfold ciOwner
  iexact Hb

end proof

end EtcdGrove
end Perennial
