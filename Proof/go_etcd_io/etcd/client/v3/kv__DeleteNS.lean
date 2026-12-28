/-
`(*clientv3.kv).Delete` at a `*kv` never answered "no space" (#89): `kv.Delete.specNS` (`NoSpaceCalls.lean`). Lean-first.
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

/-- `kv.Delete` never answered "no space": `kv.Delete.specGE` at the registered spec and the outcome "not that
text". -/
theorem kv.Delete.wp_proofNS (wp_Delete : kv.Delete.specGE (GF := GF) (hG := hG)) :
    kv.Delete.specNS (GF := GF) (hG := hG) := by
  intro api γ ci cd key sl gs Q
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hctx, #Hce, #Hopts, %Hnp, Hau, %Hsz⟩ HΦ
  iunfold isKvNS at Hkv
  icases Hkv with ⟨%addrs, #Hobj, #Hr, #Hd, #Hc, #Hnr, #Hcnr⟩
  icases (kvObjAt_conn api addrs).1 $$ Hobj with ⟨%conn, #Hobj⟩
  ihave #HctxO := ctxOk_outgoingC ci cd $$ Hctx
  iunfold metadata.outgoingCtxOkC at HctxO
  icases HctxO with ⟨%om, #Hom⟩
  iapply (wp_Delete api conn addrs ci om cd key sl gs (neverNoSpace (etcdDeleteSpecV γ))
    (delStOk (deleteWireOf (opDeleteModel key gs)) Q)
    (fun d => iprop(⌜d ≠ go_etcd_io.etcd.cache.v3.noSpaceDesc⌝))) $$ [Hlt Hau]
  · iframe #
    iframe Hlt
    isplitl []
    · ipureintro; exact Hnp
    isplitl [Hau]; rotate_left
    · ipureintro; exact Hsz
    iapply (kvReqPre_of_upd api addrs false _ _
      (delPre_NS conn om γ (deleteWireOf (opDeleteModel key gs)) Q))
    isplitl []
    · unfold kvDupNR; iright; iexact Hnr
    iapply (writeAu_upd false γ (.deleteRange (deleteWireOf (opDeleteModel key gs))) Q)
    iexact Hau
  inext
  iintro %resp %err ⟨Hlt, Heo, Hout⟩
  iapply HΦ
  iframe Hlt
  ihave Hout := deleteCallOut_st (deleteWireOf (opDeleteModel key gs)) Q resp err $$ Hout
  icases Hout with (Hout | ⟨%He, #Hk⟩)
  · ileft; iexact Hout
  iright
  iframe Hk
  isplitr
  · ipureintro; exact He
  ihave Heo := Heo $$ %He.1
  iunfold kvErr at Hk
  icases Hk with ⟨%hc, -, -⟩
  iapply (notNoSpaceErr_of_ifc go!"/etcdserverpb.KV/DeleteRange" addrs err kvMethod_deleteRange hc) $$ [] Heo
  iapply (kvWriteNR_for addrs go!"/etcdserverpb.KV/DeleteRange" (.inr (.inl rfl))) $$ Hnr

end proof

end client
end EtcdGrove
end Perennial
