/-
Proof of `Spec/go_etcd_io/etcd/client/v3/leasing/leasingKV__Put.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingKVLemmas
public import Spec.go_etcd_io.etcd.client.v3.leasing.leasingKV__Put
public import Spec.go_etcd_io.etcd.client.v3.leasing.leasingKV__put
public import Spec.go_etcd_io.etcd.client.v3.OpPut

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasing

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.leasing go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.leasing.Assumptions]

theorem leasingKV.Put.wp_proof
    (hPut : EtcdGrove.OpPut.spec (GF := GF) (hG := hG))
    (hput : leasingKV.put.spec (GF := GF) (hG := hG)) :
    leasingKV.Put.spec (GF := GF) (hG := hG) := by
  intro lkv γ pfx ctx cs key val sl gs top lo K F
  wp_start as ⟨#Hlkv, Htok, #Hctx, #HctxC, #Hcc, #Hopts, #Hlo, #Hsend, HT, %HK, %Hpre⟩
  iapply fupd_wp
  imod lkv_borrow lkv γ pfx $$ [Hlkv Htok] with ⟨Hrd, Hloan, Hlt, Hrest⟩
  · iframe #; iframe
  imodintro
  iapply wp_fupd
  obtain ⟨Hpan, Ht, Htop⟩ := Hpre
  ihave #Hcv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply hPut key val sl gs $$ [$Hcv $Hopts] as %opv #Hop
  · ipureintro; exact Hpan
  (try wp_auto)
  wp_apply (hput lkv γ pfx ctx cs opv (opPutModel key val gs) top lo K F)
    $$ [$Hlt $Hpkg $Hlkv $Hrd $Hctx $HctxC $Hcc $Hop $Hlo $Hsend $HT] as %pr %err ⟨Hlt, Hrd, Hres⟩
  · ipureintro; exact ⟨⟨Ht, Htop⟩, HK⟩
  imod lkv_giveBack lkv γ pfx $$ [Hlkv Hloan Hrd Hlt Hrest] with Htok
  · iframe #; iframe
  imodintro
  (try wp_auto)
  iapply HΦ
  iframe

end proof

end leasing
end EtcdGrove
end Perennial
