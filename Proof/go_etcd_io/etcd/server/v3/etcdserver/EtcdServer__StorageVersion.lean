/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__StorageVersion.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__StorageVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__storageVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__attach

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

theorem EtcdServer.StorageVersion.wp_proof
    (hA : EtcdServer.attach.spec (GF := GF) (hG := hG))
    (hSV : EtcdServer.storageVersion.spec (GF := GF) (hG := hG)) :
    EtcdServer.StorageVersion.spec (GF := GF) (hG := hG) := by
  intro s lg γg γbe γ γlv nv
  wp_start as ⟨#Hlga, #Hlgz, HA, Hbr, Htok0⟩
  iunfold srvAttachRes at HA
  icases HA with ⟨Hwr, Htk, Htok⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hwg : (sync.isWaitGroup (srvWgAddr s) γg.wg goAttachWGN ∗ inv goAttachN (goAttachInv γg) : IProp GF) $$ [Hwr]
  · iunfold srvWgReaderAt at Hwr
    icases Hwr with ⟨#Hok, -⟩
    iunfold srvGoAttachOk at Hok
    icases Hok with ⟨%ch, %c, -, -, #Hwg, #Hinv, -⟩
    iframe Hwg Hinv
  icases Hwg with ⟨#Hwg, #Hinv⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  have hA' := hA s γg true
  simp only [goEntryLevel, goEntry, ↓reduceIte] at hA'
  wp_apply hA' $$ [$Hwr $Htok] as %b ⟨Hwr, Hb⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hb with ⟨-, Htok⟩
    wp_auto
    iapply HΦ
    iframe Hbr Htok0
    isplitl [Hwr Htk Htok]
    · iunfold srvAttachRes; iframe Hwr Htk Htok
    ileft; ipureintro; rfl
  · simp only [↓reduceIte]
    wp_auto_lc 1
    -- attached: a request reader borrowed for the read
    iapply fupd_wp
    imod srvStoreRight_take γg γ γlv nv $$ [$Htk $Hb] with ⟨HR, Hback⟩
    imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 HR with HR
    imodintro
    iunfold srvReqRd at HR
    icases HR with ⟨Hrd, Hlv⟩
    wp_apply +noauto hSV s lg γbe γlv lvPoolShare $$ [$Hlga $Hlgz $Hbr $Hlv $Htok0] as %v ⟨Hbr, Hlv, Htok0, #Hv⟩
    iapply fupd_wp
    imod Hback $$ [Hrd Hlv] with ⟨Htk, Hb⟩
    · inext; iunfold srvReqRd; iframe Hrd Hlv
    imodintro
    wp_auto
    wp_apply wp_goAttached_Done s γg $$ [$Hsync $Hwg $Hinv $Hb] as Htok
    (try wp_auto)
    iapply HΦ
    iframe Hbr Htok0 Hv
    iunfold srvAttachRes; iframe Hwr Htk Htok

end proof

end EtcdGrove
end Perennial
