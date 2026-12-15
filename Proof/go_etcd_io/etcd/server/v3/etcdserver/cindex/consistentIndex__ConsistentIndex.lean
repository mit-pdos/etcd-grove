/-
Proof of `Spec/consistentIndex__ConsistentIndex.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__ConsistentIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetConsistentIndex
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.ReadConsistentIndex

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
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions]

theorem consistentIndex.ConsistentIndex.wp_proof
    (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (hR : schema.ReadConsistentIndex.spec (GF := GF) (hG := hG)) :
    consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG) := by
  intro ci γ P b rtm E View RT BL
  wp_start as ⟨#Hci, Hown, Hrtm, #Hbe, HRT⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hatomic : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  ihave #Hsch : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_with_defer as %defer defer
  iunfold isCI at Hci
  icases Hci with ⟨#Hinv, #Hmu, #Hpmu⟩
  (try wp_auto)
  -- the fast read: the first linearization point
  wp_apply_core sync.atomic.wp_LoadUint64 $$ [] [HΦ Hown Hrtm HRT ci defer «$res0»]
  · iPkgInit
  iinv Hinv with Hi Hclose
  imod HΦ with ⟨%k, Hk, HΦ⟩
  imodintro
  inext
  iunfold ciInv at Hi
  icases Hi with ⟨%k0, Hidx, Hg, Hpk⟩
  iexists k0
  iframe Hidx
  iintro Hidx
  ihave %Heq := ciIdx_agree $$ Hk Hg
  subst Heq
  imod HΦ $$ Hk with HΦ
  imod Hclose $$ [Hidx Hg Hpk] with -
  · inext; iunfold ciInv; iexists k; iframe
  imodintro
  (try wp_auto)
  wp_if_destruct
  · -- k ≠ 0: return it
    have hk : k ≠ W64 0 := by intro h; subst h; simp at Hif
    simp only [hk, ↓reduceIte]
    (try wp_auto)
    iapply HΦ $$ Hown Hrtm HRT
  -- k = 0: load the index from the backend, under the mutex
  have hk : k = W64 0 := by word
  subst hk
  simp only [↓reduceIte]
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, HL⟩
  iunfold ciLockInv at HL
  icases HL with ⟨%b1, Hb1⟩
  iunfold ciOwner at Hown
  icombine Hown Hb1 gives %Heq
  subst Heq
  (try wp_auto)
  iunfold isMetaBackend at Hbe
  icases Hbe with ⟨%bi, %Hbi, #HReadTx⟩
  subst Hbi
  dsimp only
  wp_apply HReadTx as %rt ⟨#Hrt, -⟩
  (try wp_auto)
  wp_apply_core (hR rt E View RT) $$ [HRT] [HΦ Hown Hrtm Hb1 Hlocked defer ci «$res0»]
  · iframe Hsch Hrt HRT
  iapply readCIAU_wand $$ HΦ
  iintro %m Hm HRT
  icases Hm with ⟨#HPm, Hm⟩
  (try wp_auto)
  -- the store: the second linearization point
  wp_apply_core (hS ci γ P m.1 m.2 rtm) $$ [Hrtm] [Hm Hown HRT Hb1 Hlocked defer v «$res0»]
  · iframe Hpkg Hrtm; iunfold isCI; iframe Hinv Hmu Hpmu HPm
  imod Hm with ⟨%k', Hk', Hm⟩
  imodintro
  iexists k'
  iframe Hk'
  iintro Hk'
  imod Hm $$ Hk' with Hm
  imodintro
  iintro Hrtm
  (try wp_auto)
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hb1]
  · inext; iunfold ciLockInv; iexists (GoInterface.ok bi); iexact Hb1
  iapply Hm $$ [Hown] Hrtm HRT
  iunfold ciOwner
  iexact Hown

end proof

end EtcdGrove
end Perennial
