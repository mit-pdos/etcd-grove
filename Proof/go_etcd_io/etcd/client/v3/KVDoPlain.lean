/-
**`kv.Do` of a range, a put or a delete** (#101 item 8, 2026-12-21): `kv.Do.spec` and `kv.Do.specG` as they were
before their transaction arm (`kv.Do.specP`, `kv.Do.specGP`: the premise `doRunOk`/`doRunGen`, which holds only of
an `Op` of type `tRange`, `tPut` or `tDeleteRange`, the post without the case split), and their derivations from
the specs (`kv.Do.specP_of`, `kv.Do.specGP_of`): what `kv.Get`, `kv.Put` and `kv.Delete` call. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.kv__Do
public import Proof.go_etcd_io.etcd.client.v3.KVMembers

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 client

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `kv.Do.spec` of a range, a put or a delete (`doRunOk`). -/
abbrev kv.Do.specP : Prop :=
  ∀ (kv : Loc) (γ : KVNames) (wl : Option KVWl) (dup : Bool) (ctx : GoInterfaceOk)
    (ctx_desc : context.ContextDesc (IProp GF)) (op : go_etcd_io.etcd.client.v3.Op) (op_m : OpFull)
    (Q : KVState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (isKvW kv γ wl dup ∗
      ctxOk ctx ctx_desc ∗ ctxErrClient ctx ctx_desc ∗ opFullAt op op_m ∗ doRunOk γ wl dup op_m Q ∗
      ⌜opSizeOk op_m⌝) }}
    (App (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!! go!"Do"))
      (Val #(GoInterface.ok ctx))) (Val #op))
  {{ (r : go_etcd_io.etcd.client.v3.OpResponse) (err : GoInterface), RET (PairV #r #err); levelTok 0 ∗ ((go_etcd_io.etcd.cache.v3.ctxErrIs err ∨
        (⌜op_m.t = W64 2 ∧ dup = false ∧ err ≠ GoInterface.nil⌝ -∗
          ∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗
            ⌜d ≠ go_etcd_io.etcd.cache.v3.dupKeyDesc ∧ d ≠ go_etcd_io.etcd.cache.v3.tooManyOpsDesc⌝ ∗
            (⌜d = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ -∗
              ∃ σ : KVState, Q σ ∗ ⌜putRefusedAt (putWireOf op_m) σ⌝))) ∗
      doOut op_m (putStOk γ (putWireOf op_m) Q) (rangeStOk γ (rangeWireOf op_m) Q)
        (delStOk (deleteWireOf op_m) Q) r err) }}

/-- `kv.Do.specG` of a range, a put or a delete (`doRunGen`). -/
abbrev kv.Do.specGP : Prop :=
    ∀ (api conn : Loc) (addr : List GoString) (ci : GoInterfaceOk)
      (om : GrpcMd) (cd : context.ContextDesc (IProp GF)) (opv : go_etcd_io.etcd.client.v3.Op) (o : OpFull)
      (Sp : GrpcSpecMd (GF := GF) pbPutRequestU pbPutResponse) (Qp : PutRespM → IProp GF)
      (Sr : GrpcSpecMd (GF := GF) pbRangeRequestU pbRangeResponse) (Qr : RangeRespM → IProp GF)
      (Sd : GrpcSpecMd (GF := GF) pbDeleteRangeRequestU pbDeleteRangeResponse)
      (Qd : DelRespM → IProp GF) (Ψr Ψp Ψd : GoString → IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (kvObjAtC api conn addr ∗
        metadata.outMD ci om ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗ opFullAt opv o ∗
        doRunGen api conn addr om o Sp Qp Sr Qr Sd Qd Ψr Ψp Ψd ∗
      ⌜opSizeOk o⌝) }}
      (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!! go!"Do"))
        (Val #(GoInterface.ok ci))) (Val #opv))
    {{ (r : go_etcd_io.etcd.client.v3.OpResponse) (err : GoInterface), RET (PairV #r #err); levelTok 0 ∗ ((go_etcd_io.etcd.cache.v3.ctxErrIs err ∨
          ((⌜o.t = W64 1 ∧ err ≠ GoInterface.nil ∧ sortValid o = true⌝ -∗
            ifcErrOutA go!"/etcdserverpb.KV/Range" addr Ψr err) ∗
          (⌜o.t = W64 2 ∧ err ≠ GoInterface.nil⌝ -∗ ifcErrOutA go!"/etcdserverpb.KV/Put" addr Ψp err) ∗
          (⌜o.t = W64 3 ∧ err ≠ GoInterface.nil⌝ -∗
            ifcErrOutA go!"/etcdserverpb.KV/DeleteRange" addr Ψd err))) ∗
        doOut o Qp Qr Qd r err) }}

/-- `kv.Do.spec` gives `kv.Do.specP`: `doRunOk`'s `Op` is no transaction. -/
theorem kv.Do.specP_of (h : kv.Do.spec (GF := GF) (hG := hG)) : kv.Do.specP (GF := GF) (hG := hG) := by
  intro kv γ wl dup ctx cd op o Q
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hctx, #Hce, Hat, Hrun, %Hsz⟩ HΦ
  by_cases h4 : o.t = W64 4
  · iunfold doRunOk at Hrun
    icases Hrun with (⟨%Ht, -⟩ | ⟨%Hp, -⟩ | ⟨%Hd, -⟩)
    · exact absurd (Ht.symm.trans h4) (by decide)
    · exact absurd (Hp.1.symm.trans h4) (by decide)
    · exact absurd (Hd.1.symm.trans h4) (by decide)
  iapply (h kv γ wl dup ctx cd op o TxnModel.empty Q) $$ [Hlt Hat Hrun]
  · simp only [h4, ↓reduceIte]
    iframe #
    iframe Hlt Hat
    isplitl [Hrun]
    · iexact Hrun
    ipureintro; exact Hsz
  inext
  simp only [h4, ↓reduceIte]
  iintro %r %err H
  iapply HΦ
  iexact H

/-- `kv.Do.specG` gives `kv.Do.specGP`: `doRunGen`'s `Op` is no transaction. -/
theorem kv.Do.specGP_of (h : kv.Do.specG (GF := GF) (hG := hG)) : kv.Do.specGP (GF := GF) (hG := hG) := by
  intro api conn addr ci om cd opv o Sp Qp Sr Qr Sd Qd Ψr Ψp Ψd
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hom, #Hctx, #Hce, #Hat, Hrun, %Hsz⟩ HΦ
  by_cases h4 : o.t = W64 4
  · iunfold doRunGen at Hrun
    icases Hrun with (⟨%Ht, -⟩ | ⟨%Hp, -⟩ | ⟨%Hd, -⟩)
    · exact absurd (Ht.symm.trans h4) (by decide)
    · exact absurd (Hp.symm.trans h4) (by decide)
    · exact absurd (Hd.symm.trans h4) (by decide)
  iapply (h api conn addr ci om cd opv o Sp Qp Sr Qr Sd Qd Ψr Ψp (fun _ _ _ _ => iprop(False))
    (fun _ => iprop(True)) (fun _ => iprop(True)) TxnModel.empty Ψd) $$ [Hlt Hrun]
  · simp only [h4, ↓reduceIte]
    iframe #
    iframe Hlt
    isplitl [Hrun]
    · iexact Hrun
    ipureintro; exact Hsz
  inext
  simp only [h4, ↓reduceIte]
  iintro %r %err H
  iapply HΦ
  iexact H

end spec

end EtcdGrove
end Perennial
