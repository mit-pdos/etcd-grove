/-
`(*clientv3.kv).Compact` at a `*kv` never answered "no space" (#89): `kv.Compact.specNS` (`NoSpaceCalls.lean`). Lean-first.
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

/-- `kv.Compact` never answered "no space": `kv.Compact.specGEFor` at the registered spec and the outcome "not that
text". -/
theorem kv.Compact.wp_proofNS (wp_Compact : kv.Compact.specGEFor (GF := GF) (hG := hG) false) :
    kv.Compact.specNS (GF := GF) (hG := hG) := by
  intro api γ ci cd rev Hr1
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hctx, #Hce, #Hrv⟩ HΦ
  iunfold isKvNS at Hkv
  icases Hkv with ⟨%addrs, #Hobj, #Hr, #Hd, #Hc, #Hnr, #Hcnr⟩
  icases (kvObjAt_conn api addrs).1 $$ Hobj with ⟨%conn, #Hobj⟩
  ihave #HctxO := ctxOk_outgoingC ci cd $$ Hctx
  iunfold metadata.outgoingCtxOkC at HctxO
  icases HctxO with ⟨%om, #Hom⟩
  iapply (wp_Compact api conn addrs ci om cd rev (neverNoSpace (etcdCompactSpecV γ)) (fun _ => iprop(True))
    (fun d => iprop(⌜d ≠ go_etcd_io.etcd.cache.v3.noSpaceDesc⌝))) $$ [Hlt]
  · iframe #
    iframe Hlt
    imodintro
    inext
    unfold attemptPre neverNoSpace etcdCompactSpecV
    iintro %md -
    isplitr
    · imodintro; iintro %_ %h; ipureintro; exact h
    isplitr
    · ipureintro; exact ⟨Hr1, rfl⟩
    isplitr
    · iexact Hrv
    iintro %m
    itrivial
  inext
  iintro %resp %err
  rw [show compactCallOutFor (GF := GF) false (fun _ => iprop(True)) resp err =
    compactCallOut (fun _ => iprop(True)) resp err from rfl]
  iintro ⟨Hlt, Heo, Hres⟩
  iapply HΦ
  iframe Hlt
  iunfold compactCallOut at Hres
  icases Hres with (⟨%Herr, %m, #Hm, -⟩ | ⟨%Herr, #Hse, #Hcl⟩)
  · ileft
    isplitl []
    · ipureintro; exact Herr
    iexists m
    iexact Hm
  · iright
    isplitl []
    · ipureintro; exact ⟨Herr.1, Herr.2.2⟩
    isplitl []
    · unfold kvErr
      iframe #
      ipureintro; exact Herr.2.1
    ihave Heo := Heo $$ %Herr.1
    iapply (notNoSpaceErr_of_ifc go!"/etcdserverpb.KV/Compact" addrs err kvMethod_compact Herr.2.1) $$ [] Heo
    unfold noRefusalFor
    iexact Hcnr

end proof

end client
end EtcdGrove
end Perennial
