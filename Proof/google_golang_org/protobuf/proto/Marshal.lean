/-
The proof of `Spec/google_golang_org/protobuf/proto/Marshal.lean`, over the protobuf model's code and
`mvccpb.KeyValue`'s generated codec (2026-12-28; until then the trust boundary, an axiom): the generic `proto.Marshal`
of an owned message (`proto.MarshalPbOwnedM.spec`) at the message's own slices (`pbKvOAt q`), so that the caller gets
them back. The codec's contracts (`PbCodecOk`, `PbOwnedMarshalOk`) are premises, closed in
`mvccpb/PbKeyValueCodecOkLinked.lean`.
-/
module

public import Spec.google_golang_org.protobuf.proto.Marshal
public import Spec.google_golang_org.protobuf.proto.MarshalPbOwnedM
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

theorem proto.Marshal.wp_proof
    (wp_Marshal : proto.MarshalPbOwnedM.spec (GF := GF) (hG := hG))
    (hcodec : PbCodecOk (pbKvC (GF := GF)))
    (hown : ∀ q : KvOwnSl, PbOwnedMarshalOk (pbKvC (GF := GF)) (pbKvOAt q)) :
    proto.Marshal.spec (GF := GF) (hG := hG) := by
  intro p x kv dqk dqv hsz
  have hsz' : kvSize (mvcc.kvWireC kv) < 2 ^ 48 := by
    rw [← kvEnc_length]; exact hsz
  have hle := mvcc.kvEncode_length_le kv
    (by have h : kv.key.length ≤ _ := kvSize_key_le (mvcc.kvWireC kv); omega)
    (by have h : kv.value.length ≤ _ := kvSize_value_le (mvcc.kvWireC kv); omega)
  wp_start_folded as ⟨Hp, Hk, Hv, %Hx⟩
  rcases x with ⟨st, ks, a2, a3, a4, vs, a6, us, sc⟩
  obtain ⟨h2, h3, h4, h6, hu⟩ := Hx
  simp only at h2 h3 h4 h6 hu ⊢
  subst h2 h3 h4 h6 hu
  have hw := wp_Marshal _ hcodec _ (hown (KvOwnSl.mk st ks vs slice.nil dqk dqv (DFrac.own 1))) p (mvcc.kvWireC kv)
    trivial hsz'
  simp only [pbKvC_ty] at hw
  have he : pbEncC (pbKvC (GF := GF)) (mvcc.kvWireC kv) = mvcc.kvEncode kv := rfl
  rw [he] at hw
  wp_apply hw $$ [Hp Hk Hv] as %d ⟨Hm, Hd, Hcap, -⟩
  · show _ ⊢ iprop(∃ sc : w32, kvOwnAt (GF := GF) p (KvOwnSl.mk st ks vs slice.nil dqk dqv (DFrac.own 1))
      (mvcc.kvWireC kv) sc)
    unfold kvOwnAt mvcc.kvWireC
    dsimp only
    iintro ⟨⟨⟨-, Hp⟩, Hk⟩, Hv⟩
    iexists sc
    iframe Hp Hk Hv
    isplitr
    · iapply ownSlice_nil
    ipureintro; exact ufWire.nil
  ihave Hm : kvOwnAt (GF := GF) p (KvOwnSl.mk st ks vs slice.nil dqk dqv (DFrac.own 1)) (mvcc.kvWireC kv)
      (cacheStore (kvSize (mvcc.kvWireC kv))) $$ [Hm]
  · iexact Hm
  iunfold kvOwnAt at Hm
  dsimp only [mvcc.kvWireC]
  icases Hm with ⟨Hp, Hk, Hv, -, -⟩
  iapply HΦ
  iframe Hk Hv Hd Hcap
  isplitl
  · iexists st, _; iexact Hp
  ipureintro; exact hle

end proof

end EtcdGrove
end Perennial
