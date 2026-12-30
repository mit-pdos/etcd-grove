/-
The proof of `Spec/google_golang_org/protobuf/proto/Unmarshal.lean`, over the protobuf model's code and
`mvccpb.KeyValue`'s generated codec (2026-12-28; until then the trust boundary, an axiom): the generic
`proto.Unmarshal` into an owned message (`proto.UnmarshalPbReuse.spec`); the bytes are the encoding of the key-value's
content, so the decoded content is that one, its unknown fields empty and so their slice nil (`kvDecSt`). The codec's
contracts (`PbCodecOk`, `PbOwnedOk`) are premises, closed in `mvccpb/PbKeyValueCodecOkLinked.lean`.
-/
module

public import Spec.google_golang_org.protobuf.proto.Unmarshal
public import Spec.google_golang_org.protobuf.proto.UnmarshalPbReuse
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbKeyValueC

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]

theorem proto.Unmarshal.wp_proof
    (wp_Unmarshal : proto.UnmarshalPbReuse.spec (GF := GF) (hG := hG))
    (hcodec : PbCodecOk (pbKvC (GF := GF)))
    (hown : PbOwnedOk (pbKvC (GF := GF)) pbKvO) :
    proto.Unmarshal.spec (GF := GF) (hG := hG) := by
  intro b kv p x dq
  have hu : (pbKvC (GF := GF)).data.ufValid (mvcc.kvWireC kv) := (pbKvC_ufValid _).2 ufWire.nil
  wp_start_folded as ⟨Hb, Hp⟩
  ihave Hp : (pbKvO (GF := GF)).anyC p $$ [Hp]
  · show _ ⊢ kvAny (GF := GF) p
    unfold kvAny
    iintro ⟨-, Hp⟩; iexists x; iexact Hp
  have hw := wp_Unmarshal _ hcodec _ hown b (mvcc.kvEncode kv) dq p
  simp only [pbKvC_ty] at hw
  iapply wp_fupd
  wp_apply hw $$ [$Hb $Hp] as %err ⟨Hb, %Herr, Hr, -⟩
  have he : err = GoInterface.nil := Herr ⟨mvcc.kvWireC kv, trivial, hu, rfl⟩
  subst he
  ihave ⟨%c, Hc, %H⟩ := Hr $$ []
  · ipureintro; rfl
  obtain ⟨-, -, -, H⟩ := H
  have hc := H (mvcc.kvWireC kv) trivial hu rfl
  subst hc
  ihave Hc : kvDecC (GF := GF) p (mvcc.kvWireC kv) $$ [Hc]
  · iexact Hc
  iunfold kvDecC at Hc
  iunfold kvDecSt at Hc
  icases Hc with ⟨⟨%v, Hp, Hk, Hv, %Hs, -, -, -⟩, -⟩
  rcases v with ⟨st, ks, a2, a3, a4, vs, a6, us, sc⟩
  obtain ⟨h2, h3, h4, h6, hn⟩ := Hs
  replace hn := hn rfl
  simp only at h2 h3 h4 h6 hn ⊢
  subst h2 h3 h4 h6 hn
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hv with #Hv
  imodintro
  iapply HΦ
  iframe Hb
  iexists ks, vs, st, sc
  dsimp only [mvcc.kvWireC]
  iframe Hp
  isplitr
  · iexact Hk
  · iexact Hv

end proof

end EtcdGrove
end Perennial
