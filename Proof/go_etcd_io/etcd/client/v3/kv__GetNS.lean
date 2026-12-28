/-
`(*clientv3.kv).Get` at a `*kv` never answered "no space" (#89): `kv.Get.specNS` (`NoSpaceCalls.lean`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.NoSpaceCalls

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `kv.Get` never answered "no space": `kv.Get.specG` at the registered spec and the outcome "not that text". The
context's error, whose message `kv.Get.specG` does not keep, comes from `kv.Get.specGC`. -/
theorem kv.Get.wp_proofNS (wp_Get : kv.Get.specGC (GF := GF) (hG := hG)) :
    kv.Get.specNS (GF := GF) (hG := hG) := by
  intro api γ ci cd key sl gs R Q
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hctx, #Hce, #Hopts, HR, #Hsn, %Hnp, #Hrun, %Hsz⟩ HΦ
  iunfold isKvNS at Hkv
  icases Hkv with ⟨%addrs, #Hobj, #Hr, #Hd, #Hc, #Hnr, #Hcnr⟩
  icases (kvObjAt_conn api addrs).1 $$ Hobj with ⟨%conn, #Hobj⟩
  ihave #HctxO := ctxOk_outgoingC ci cd $$ Hctx
  iunfold metadata.outgoingCtxOkC at HctxO
  icases HctxO with ⟨%om, #Hom⟩
  iapply wp_fupd
  iapply (wp_Get api conn addrs ci om cd key sl gs R (neverNoSpace (etcdRangeSpecV γ))
    (rangeStOk γ (rangeWireOf (opGetModel key gs)) Q)
    (fun d => iprop(⌜d ≠ go_etcd_io.etcd.cache.v3.noSpaceDesc⌝))) $$ [Hlt HR]
  · iframe #
    iframe Hlt HR
    isplitl []
    · ipureintro; exact ⟨Hnp.1, Hnp.2.1⟩
    isplitl []; rotate_left
    · ipureintro; exact Hsz
    ihave #Hu := readAu_upd γ (rangeWireOf (opGetModel key gs)) Q $$ Hrun
    imodintro
    inext
    iapply (rangePre_NS conn om γ (rangeWireOf (opGetModel key gs)) Q) $$ Hu
  inext
  iintro %resp %err ⟨Hlt, Heo, HR, Hout⟩
  imod rangeCallOut_persist _ _ _ $$ Hout with Hout
  imodintro
  iapply HΦ
  iframe Hlt HR
  ihave Hout := rangeCallOut_st γ (rangeWireOf (opGetModel key gs)) Q resp err $$ Hout
  icases Hout with (Hout | ⟨%He, #Hk⟩)
  · ileft; iexact Hout
  iright
  iframe Hk
  isplitr
  · ipureintro; exact He
  ihave Heo := Heo $$ %(And.intro He.1 Hnp.2.2)
  iunfold kvErr at Hk
  icases Hk with ⟨%hc, -, -⟩
  iapply (notNoSpaceErr_of_ifc go!"/etcdserverpb.KV/Range" addrs err kvMethod_range hc) $$ [] Heo
  unfold noRefusalFor
  iunfold kvWriteNR at Hnr
  icases Hnr with ⟨-, -, -, #H⟩
  iexact H

end proof

end client
end EtcdGrove
end Perennial
