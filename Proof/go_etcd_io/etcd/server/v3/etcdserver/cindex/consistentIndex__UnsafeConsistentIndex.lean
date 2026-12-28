/-
Proof of `Spec/consistentIndex__UnsafeConsistentIndex.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__UnsafeConsistentIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetConsistentIndex
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeReadConsistentIndex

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

theorem consistentIndex.UnsafeConsistentIndex.wp_proof
    (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (hR : schema.UnsafeReadConsistentIndex.spec (GF := GF) (hG := hG)) :
    consistentIndex.UnsafeConsistentIndex.spec (GF := GF) (hG := hG) := by
  intro ci γ P b rtm E View RT BL
  wp_start as ⟨#Hci, Hown, Hrtm⟩
  ihave #Hatomic : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  ihave #Hsch : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  iunfold isCI at Hci
  icases Hci with ⟨#Hinv, #Hmu, #Hpmu⟩
  (try wp_auto)
  -- the fast read: the first linearization point
  wp_apply_core sync.atomic.wp_LoadUint64 $$ [] [HΦ Hown Hrtm ci «$res0»]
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
    iapply HΦ $$ Hown Hrtm
  -- k = 0: load the index from the backend, reading `be` with the owner's half
  have hk : k = W64 0 := by word
  subst hk
  simp only [↓reduceIte]
  icases HΦ with ⟨#Hbe, HBL, HΦ⟩
  iunfold ciOwner at Hown
  (try wp_auto)
  iunfold isMetaBackend at Hbe
  icases Hbe with ⟨%bi, %Hbi, #HReadTx⟩
  subst Hbi
  dsimp only
  wp_apply HReadTx as %rt ⟨-, #Hrd, -⟩
  (try wp_auto)
  wp_apply_core (hR rt E View (fun _ => iprop(True)) BL) $$ [HBL] [HΦ Hown Hrtm ci «$res0»]
  · iframe Hsch Hrd HBL
  iapply readCIAU_A
  iapply readCIAU_wand $$ HΦ
  iintro %m Hm HBL
  icases Hm with ⟨#HPm, Hm⟩
  (try wp_auto)
  -- the store: the second linearization point
  wp_apply_core (hS ci γ P m.1 m.2 rtm) $$ [Hrtm] [Hm Hown HBL v «$res0»]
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
  iapply Hm $$ [Hown] Hrtm HBL
  iunfold ciOwner
  iexact Hown

end proof

end EtcdGrove
end Perennial
