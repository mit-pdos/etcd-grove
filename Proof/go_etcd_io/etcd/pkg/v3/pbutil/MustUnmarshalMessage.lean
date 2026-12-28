/-
`pbutil.MustUnmarshalMessage`: a raft `ConfChange` (`specCC`) proved over `proto.Unmarshal` at
`ConfChange` (`proto.UnmarshalConfChange`, proved over raft's instance); an `InternalRaftRequest`
(`specIRR`) over `proto.Unmarshal` at `InternalRaftRequest` (`proto.UnmarshalIRR`, proved over etcd's instance,
its decoded message before the final freeze) and the bridge `apply.irrDecSt_is` (#37 IRR step 2a-ii, 2026-12-05:
until then the trust boundary, the axiom `wp_proofIRR`).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.pbutil.MustUnmarshalMessage
public import Spec.google_golang_org.protobuf.proto.UnmarshalConfChange
public import Spec.google_golang_org.protobuf.proto.UnmarshalIRR
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.IrrDecoded

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver _root_.Perennial.go_etcd_io.etcd.pkg.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.raftpb.Assumptions]
variable [package_sem' : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- **The `InternalRaftRequest` case**: `MustUnmarshalMessage`'s body over `proto.Unmarshal` at
`InternalRaftRequest`, which returns `nil` on bytes that decode (`irrDecode bs = some rq`: `irrDecodeC bs = some c`
with `irrRepr c` and `irrOfC c = rq`); the decoded message, before its final freeze, holds the request
(`apply.irrDecSt_is`, its unknown fields as the decoder leaves them: `irrDecodeC_valid`), and so do its unknown fields
at every level, with the transaction's nesting within the decoder's depth bound (`apply.irrUfIs`). -/
theorem pbutil.MustUnmarshalMessage.wp_proofIRR [go_etcd_io.etcd.pkg.v3.pbutil.Assumptions]
    (wp_Unmarshal : proto.UnmarshalIRR.spec (GF := GF) (hG := hG)) :
    pbutil.MustUnmarshalMessage.specIRR (GF := GF) (hG := hG) := by
  intro p x d bs dq rq
  wp_start as ⟨Hp, Hd, %hdecL⟩
  obtain ⟨hdec, hlen⟩ := hdecL
  obtain ⟨c, hc, hr, rfl⟩ := apply.irrDecode_eq_some hdec
  have hsz : irrSize c ≤ auth.reqFieldMax := by
    have := irrDecodeC_size hc; unfold auth.reqFieldMax; omega
  wp_auto
  wp_apply (wp_Unmarshal d bs dq p x) $$ [$Hd $Hp] as %err ⟨Hd, Hr⟩
  rw [hc]
  icases Hr with ⟨%Herr, Hst⟩
  haveI := fun q => optUfRo_pers (GF := GF) (fun q (x : irrWTxn.C) => txnReqRoC q x) (fun p x => txnReqRoC_persistent p x) q c.txn
  imod (apply.irrDecSt_is p c hr (irrDecodeC_valid hc).1 hsz ⊤) $$ Hst with ⟨#Hst, #Huf, #Htx⟩
  subst Herr
  wp_auto
  ihave #Hu : iprop(apply.irrUfIs (GF := GF) p (apply.irrOfC c)) $$ []
  · iunfold apply.irrUfIs
    iexists c
    iframe Huf Htx
    ipureintro
    have hs := (irrDecodeC_valid hc).2
    unfold irrStrOk at hs
    exact ⟨(irrDecodeC_valid hc).1, hs.2.2.2.1, rfl, hsz⟩
  iapply HΦ
  iframe
  iframe Hst Hu

/-- **The `ConfChange` case**: `MustUnmarshalMessage`'s body over `proto.Unmarshal` at `ConfChange`,
which returns `nil` on the bytes of a conf-change entry (`isConfChangeEncoding`). -/
theorem pbutil.MustUnmarshalMessage.wp_proofCC [go_etcd_io.raft.v3.Assumptions]
    [go_etcd_io.etcd.pkg.v3.pbutil.Assumptions]
    (wp_Unmarshal : proto.UnmarshalConfChange.spec (GF := GF) (hG := hG)) :
    pbutil.MustUnmarshalMessage.specCC (GF := GF) (hG := hG) := by
  intro cc v d bs dq hcc
  wp_start as ⟨Hcc, Hd⟩
  wp_auto
  wp_apply (wp_Unmarshal d bs dq cc v) $$ [$Hd $Hcc] as %err ⟨Hd, Hr⟩
  unfold isConfChangeEncoding at hcc
  cases hm : ccDecodeV1 bs with
  | none => rw [hm] at hcc; cases hcc
  | some m =>
    icases Hr with ⟨%he, Hown⟩
    subst he
    wp_auto
    iapply HΦ
    iframe Hd
    iexists m
    iframe Hown
    ipureintro; rfl

/-- **`MustUnmarshalMessage`**, both cases. -/
theorem pbutil.MustUnmarshalMessage.wp_proof [go_etcd_io.raft.v3.Assumptions]
    [go_etcd_io.etcd.pkg.v3.pbutil.Assumptions]
    (wp_Unmarshal : proto.UnmarshalConfChange.spec (GF := GF) (hG := hG))
    (wp_UnmarshalIRR : proto.UnmarshalIRR.spec (GF := GF) (hG := hG)) :
    pbutil.MustUnmarshalMessage.spec (GF := GF) (hG := hG) :=
  ⟨pbutil.MustUnmarshalMessage.wp_proofCC wp_Unmarshal, pbutil.MustUnmarshalMessage.wp_proofIRR wp_UnmarshalIRR⟩

end proof

end EtcdGrove
end Perennial
