/- Snapshot sends a fresh response per chunk, then hashes the same slice.
Freeze the bytes for both uses. The header has revision zero because the
current server revision need not be the revision of this image. -/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbSnapshotResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeaderIntro
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.header__fillWithoutRevision
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ReplySize

@[expose] public section
namespace Perennial.EtcdGrove.EtcdPb

open models_lab.pbcodec (utf8Valid)

/-- Size the protobuf in terms of the bytes actually sent. Neither the
image size nor the number of preceding responses enters the bound. -/
theorem snapshotChunk_wire (cid mid term leader rem : w64) (bs ver : List w8)
    (hb : bs.length ≤ 32 * 1024) (hv : utf8Valid ver = true)
    (hfit : 72 + bs.length + lenSize ver < 2 ^ 63) :
    let c : SnapshotRespC := ⟨some ⟨cid, mid, W64 0, term, leader, []⟩, rem, bs, ver, []⟩
    (snapshotRespEnc c).length ≤ 72 + bs.length + lenSize ver ∧
      snapshotRespDecodeC (snapshotRespEnc c) = some c := by
  intro c
  have hu : ∀ h, c.header = some h → h.uf = [] := by
    intro h e
    cases e
    rfl
  have hs : snapshotRespSize c ≤ 72 + bs.length + lenSize ver := by
    have hh := optHdrSize_le c.header hu
    have hr := varSize_le rem
    have hlen := lenSize_le bs
    have hvar : varintSize bs.length ≤ 2 + 1 := varintSize_le_of_lt128 2 _ (by omega)
    unfold hdrRecMax at hh
    simp only [snapshotRespSize, c, List.length_nil] at hh ⊢
    omega
  rw [snapshotRespEnc_length]
  exact ⟨hs, snapshotRespDecodeC_enc c ⟨ufWire_nil _, fun h he => by rw [hu h he]; exact ufWire_nil _⟩
    hv (Nat.lt_of_le_of_lt hs hfit)⟩

end Perennial.EtcdGrove.EtcdPb

noncomputable section
namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem v3rpc.wp_fillSnapshotChunk
    (hp s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (resp : Loc) (v : etcdserverpb.SnapshotResponse) (bs : List w8)
    (hu : v.unknownFields' = slice.nil) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      v3rpc.hdrIs hp s A cid mid ∗ resp ↦ v ∗ v.Blob' ↦* bs ∗
      v.Header' ↦ (zeroValDef : etcdserverpb.ResponseHeader) }}
    (App (Val (hp @!! go.GoType.PointerType v3rpc.header.ty @!! go!"fillWithoutRevision"))
      (Val #v.Header'))
  {{ RET #(); v.Blob' ↦*□ bs ∗ ∃ term leader : w64,
      snapshotRespOwnC resp ⟨some ⟨cid, mid, W64 0, term, leader, []⟩,
        v.RemainingBytes', bs, v.Version', []⟩ }} := by
  iintro %Φ ⟨#Hpkg, #Hhdr, Hr, Hb, Hh⟩ HΦ
  ihave %Hvn := typedPointsto_not_null _ _ _ $$ Hh
  iStructNamed Hh
  iapply wp_fupd
  ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod pbMsg_alloc etcdserverpb.ResponseHeader v.Header' _ _ slice.nil [] ⊤ (ufWire_nil _)
    $$ [state sizeCache unknownFields Hnil] with #Hpbh
  · iframe
  ihave Hwh : v3rpc.hdrW v.Header' $$ [ClusterId MemberId RaftTerm LeaderId]
  · iunfold v3rpc.hdrW
    isplitr
    · ipureintro; exact Hvn
    iexists _, _, _, _
    iframe
  wp_apply (v3rpc.header.fillWithoutRevision.wp_proof hp s A cid mid v.Header') $$ [$Hpkg $Hhdr $Hwh] as Hfl
  iunfold v3rpc.hdrFilled at Hfl
  icases Hfl with ⟨-, %ht, %hl, Hcid, Hmid, Hrft, Hldr⟩
  ipersist Hcid; ipersist Hmid; ipersist Hrft; ipersist Hldr; ipersist Revision
  ipersist Hb
  imodintro
  iapply HΦ
  isplitr
  · iexact Hb
  iexists ht, hl
  unfold snapshotRespOwnC snapshotRespOwnP
  iexists v.sizeCache', v.Header', v
  iframe Hr
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, ufWire_nil _⟩
  isplitr
  · simp only [optHdr]
    iapply (EtcdPb.hdrRoC_of_frozen _ _ rfl)
    isplitr
    · ipureintro; exact Hvn
    unfold EtcdPb.hdrFields
    iframe #
    rw [show (⟨cid, mid, W64 0, ht, hl, []⟩ : HdrC).revision = (zeroValDef : etcdserverpb.ResponseHeader).Revision' from rfl]
    iexact Revision
  isplitr
  · iexists DFrac.discard; iexact Hb
  iexists (DFrac.own 1)
  rw [hu]
  iapply ownSlice_nil

end Perennial.EtcdGrove
end
