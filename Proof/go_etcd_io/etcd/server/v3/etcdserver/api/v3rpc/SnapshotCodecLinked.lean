/- SnapshotResponse as a stream message with the full protobuf content.
The sender freezes each new response. The receiver owns a separate copy.
No registration is needed for the codec or its round trip. -/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbSnapshotResponseCodecOkLinked
public import Proof.google_golang_org.grpc.InvGrpcCodec
public import Proof.google_golang_org.protobuf.proto.PbMsgAllocFrac
public import Proof.google_golang_org.protobuf.proto.MarshalPb
public import Proof.google_golang_org.protobuf.proto.UnmarshalPb
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotChunkLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3

@[instance_reducible] def snapshotHeaderCountable : Pos.Countable HdrC :=
  .ofInjective (fun h => Pos.Countable.encode
    (h.clusterId, h.memberId, h.revision, h.raftTerm, h.leaderId, h.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

@[instance_reducible] def snapshotResponseCountable : Pos.Countable SnapshotRespC := by
  letI := snapshotHeaderCountable
  exact .ofInjective (fun c => Pos.Countable.encode
    (c.header, c.remainingBytes, c.blob, c.version, c.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

/-- Version is a proto3 string. Blob and the unknown fields are bytes. -/
def snapshotFrameOk (c : SnapshotRespC) : Prop :=
  models_lab.pbcodec.utf8Valid c.version = true ∧ snapshotRespSize c < grpcMsgMax

def snapshotRepEnc (c : SnapshotRespC) (bs : List w8) : Prop :=
  snapshotFrameOk c ∧ snapshotRespUfValid c ∧ bs = snapshotRespEnc c

theorem snapshotRepEnc_decoded {c : SnapshotRespC} {bs : List w8} (he : snapshotRepEnc c bs) :
    snapshotRespDecodeC bs = some c ∧ bs.length = snapshotRespSize c ∧ bs.length < grpcMsgMax := by
  obtain ⟨⟨hv, hl⟩, hu, rfl⟩ := he
  rw [snapshotRespEnc_length]
  exact ⟨snapshotRespDecodeC_enc c hu hv (Nat.lt_trans hl (by decide)), rfl, hl⟩

theorem snapshotRepEnc_unique {c d : SnapshotRespC} {bs : List w8}
    (hc : snapshotRepEnc c bs) (hd : snapshotRepEnc d bs) : c = d :=
  Option.some.inj ((snapshotRepEnc_decoded hc).1.symm.trans (snapshotRepEnc_decoded hd).1)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- Freeze an owned response with any fraction of its blob and unknown fields.
The optional header was frozen when the response was built or decoded. -/
theorem EtcdPb.snapshotRespOwnC_freeze (l : Loc) (c : SnapshotRespC) (E : CoPset) :
    snapshotRespOwnC (GF := GF) l c ⊢ |={E}=> snapshotRespRoC l c := by
  unfold snapshotRespOwnC snapshotRespOwnP snapshotRespRoC snapshotRespSubs
  iintro ⟨%sc, %ph, %v, Hl, %Hv, Hh, ⟨%db, Hb⟩, %du, Hu⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hnn⟩
  rcases v with ⟨st, ph', rem, bl, ver, us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, h3, h4, huf⟩ := Hv
  subst h1 h2 h3 h4
  iStructNamed Hl
  ipersist Header
  ipersist RemainingBytes
  ipersist Blob
  ipersist Version
  imod ownSlice_persist _ _ _ $$ Hb with #Hb
  imod pbMsg_alloc_frac etcdserverpb.SnapshotResponse l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.SnapshotResponse.ty) c.uf
        rw [pbSchemaOf_snapshotResp]; exact ufWire_nilSchema huf)
    $$ [state sizeCache unknownFields Hu] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hnn
  isplitl [Hh]
  · iexists ph', bl
    iframe Header RemainingBytes Blob Hb Version Hh
  iframe Hpb
  ipureintro; exact huf

def snapshotRespSend (l : Loc) (c : SnapshotRespC) : IProp GF :=
  iprop(snapshotRespRoC l c ∗ ⌜snapshotFrameOk c⌝)

instance snapshotRespSend_persistent (l : Loc) (c : SnapshotRespC) :
    Persistent (snapshotRespSend (GF := GF) l c) := by
  unfold snapshotRespSend; infer_instance

def snapshotRespRecv (l : Loc) (c : SnapshotRespC) : IProp GF :=
  iprop(snapshotRespOwnC l c ∗ ⌜snapshotFrameOk c⌝)

/-- The message is the entire wire content, including header presence and
the unknown fields at both levels. The wire length is exact. -/
abbrev pbSnapshotResponseS : StreamMsg GF where
  ty := etcdserverpb.SnapshotResponse.ty
  M := SnapshotRespC
  cnt := snapshotResponseCountable
  tree := snapshotRespTree
  send := snapshotRespSend
  wireLen := snapshotRespSize
  recv := snapshotRespRecv
  own := snapshotRespAny

theorem snapshotRespRecv_freeze (l : Loc) (c : SnapshotRespC) (E : CoPset) :
    snapshotRespRecv (GF := GF) l c ⊢ |={E}=> snapshotRespSend l c := by
  unfold snapshotRespRecv snapshotRespSend
  iintro ⟨Ho, %Hok⟩
  imod snapshotRespOwnC_freeze l c E $$ Ho with #H
  imodintro
  iframe H
  ipureintro; exact Hok

theorem snapshotRespSend_enc (l : Loc) (c : SnapshotRespC) :
    snapshotRespSend (GF := GF) l c ⊢ ⌜snapshotRepEnc c (snapshotRespEnc c)⌝ := by
  unfold snapshotRespSend
  iintro ⟨#Hr, %Hok⟩
  ihave %Hu := snapshotRespRoC_valid l c $$ Hr
  ipureintro; exact ⟨Hok, Hu, rfl⟩

theorem snapshotRespRecv_enc (l : Loc) (c : SnapshotRespC) :
    snapshotRespRecv (GF := GF) l c ⊢ ⌜snapshotRepEnc c (snapshotRespEnc c)⌝ := by
  unfold snapshotRespRecv snapshotRespOwnC
  iintro ⟨⟨%sc, %ph, Hp⟩, %Hok⟩
  ihave %Hu := snapshotRespOwnP_valid l c sc ph $$ Hp
  ipureintro; exact ⟨Hok, Hu, rfl⟩

theorem pbSnapshotResponseS_codecAt :
    (pbSnapshotResponseS (GF := GF)).CodecAtE snapshotRepEnc pbSnapshotRespC pbSnapshotRespO id := by
  refine ⟨rfl, ?_, ?_, fun _ => .rfl, ?_⟩
  · rintro c bs ⟨⟨hv, -⟩, hu, rfl⟩
    exact ⟨c, rfl, hv, (pbSnapshotRespC_ufValid c).2 hu, rfl⟩
  · intro l c
    change snapshotRespSend l c ⊢ _
    iintro #H
    ihave %He := snapshotRespSend_enc l c $$ H
    iexists PbHold.frozen, c
    simp only [pbHeld, pbSnapshotRespC_roC]
    isplitr
    · ipureintro; exact ⟨rfl, fun _ => He, fun _ => Nat.le_refl _⟩
    isplitr
    · iunfold snapshotRespSend at H
      icases H with ⟨#Hr, -⟩
      iexact Hr
    iintro -
    iexact H
  · intro l c _ _ he
    change snapshotRespOwnC l c ⊢ |={⊤}=> snapshotRespRecv l c
    iintro H
    imodintro
    unfold snapshotRespRecv
    iframe H
    ipureintro; exact he.1

section codec
variable [go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [go_etcd_io.etcd.api.v3.mvccpb.Assumptions] [models_lab.pbcodec.Assumptions]

theorem pbSnapshotResponseS_codecOkE :
    (pbSnapshotResponseS (GF := GF)).CodecOkE snapshotRepEnc :=
  StreamMsg.codecOkE_of pbSnapshotRespC_codecOk_linked pbSnapshotRespC_ownedOk_linked
    pbSnapshotResponseS_codecAt

open Iris.ProgramLogic Iris.Std in
/-- Decode into an existing response with the generated decoder. This
recovers all fields and the caller keeps its input bytes. -/
theorem wp_snapshotRespPbModelUnmarshal (l : Loc) (b : GoSlice) (dq : DFrac)
    (bs : List w8) (c : SnapshotRespC) (he : snapshotRepEnc c bs) :
  {{ snapshotRespAny (GF := GF) l ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.SnapshotResponse.ty @!! go!"PbModelUnmarshal"))
      (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗ ⌜err = GoInterface.nil⌝ ∗
      snapshotRespRecv l c }} := by
  wp_start_folded as ⟨Hl, Hb⟩
  wp_apply SnapshotResponse.wp_PbModelUnmarshal l b dq bs $$ [$Hl $Hb] as %err ⟨Hb, H⟩
  rw [(snapshotRepEnc_decoded he).1]
  simp only
  icases H with ⟨%herr, Ho⟩
  iapply HΦ
  unfold snapshotRespRecv
  iframe Hb Ho
  ipureintro; exact ⟨herr, he.1⟩

variable [google_golang_org.protobuf.proto.Assumptions]

open Iris.ProgramLogic Iris.Std in
theorem wp_proto_Marshal_snapshot (l : Loc) (c : SnapshotRespC) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ snapshotRespSend l c }}
    (App (Val (@! google_golang_org.protobuf.proto.Marshal))
      (Val #(interface.mkOk (go.GoType.PointerType etcdserverpb.SnapshotResponse.ty) #l)))
  {{ (d : GoSlice), RET (PairV #d #(GoInterface.nil));
      d ↦* snapshotRespEnc c ∗ ownSliceCap w8 d (DFrac.own 1) ∗
      ⌜d ≠ slice.nil ∧ snapshotRepEnc c (snapshotRespEnc c)⌝ }} := by
  wp_start_folded as #H
  ihave %He := snapshotRespSend_enc l c $$ H
  iunfold snapshotRespSend at H
  icases H with ⟨#Hr, %Hok⟩
  have wpM := proto.MarshalPb.wp_proof (GF := GF) pbSnapshotRespC pbSnapshotRespC_codecOk_linked
    l c Hok.1 (Nat.lt_trans Hok.2 (by decide))
  simp only [pbSnapshotRespC_ty, pbSnapshotRespC_roC, pbEncC_pbSnapshotRespC] at wpM
  wp_apply wpM $$ [$Hr] as %d ⟨Hd, Hcap, %Hnn⟩
  iunfold snapshotRespRoC at Hr
  icases Hr with ⟨%Hl, -⟩
  iapply HΦ
  iframe Hd Hcap
  ipureintro; exact ⟨Hnn Hl, He⟩

open Iris.ProgramLogic Iris.Std in
theorem wp_proto_Unmarshal_snapshot (l : Loc) (b : GoSlice) (dq : DFrac)
    (bs : List w8) (c : SnapshotRespC) (he : snapshotRepEnc c bs) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ b ↦*{dq} bs ∗
      l ↦ (zero_val etcdserverpb.SnapshotResponse) }}
    (App (App (Val (@! google_golang_org.protobuf.proto.Unmarshal)) (Val #b))
      (Val #(interface.mkOk (go.GoType.PointerType etcdserverpb.SnapshotResponse.ty) #l)))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗ ⌜err = GoInterface.nil⌝ ∗
      snapshotRespRecv l c }} := by
  have hv : (pbSnapshotRespC (GF := GF)).data.ufValid c :=
    (pbSnapshotRespC_ufValid c).2 he.2.1
  wp_start_folded as ⟨Hb, Hl⟩
  have wpU := proto.UnmarshalPb.wp_proof (GF := GF) pbSnapshotRespC pbSnapshotRespC_codecOk_linked
    b bs dq l
  simp only [pbSnapshotRespC_ty, pbSnapshotRespC_blank] at wpU
  wp_apply wpU $$ [$Hb $Hl] as %err ⟨Hb, %Herr, Hdec⟩
  have herr := Herr ⟨c, he.1.1, hv, he.2.2⟩
  ihave ⟨%d, Ho, %h⟩ := Hdec $$ %herr
  have heq : d = c := h.2.2.2 c he.1.1 hv he.2.2
  subst d
  iapply HΦ
  unfold snapshotRespRecv
  iframe Hb
  isplitr
  · ipureintro; exact herr
  isplitl
  · iexact Ho
  ipureintro; exact he.1

end codec

section stream

open go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver
open go_etcd_io.etcd.cache.v3 (statusErrOk)

/-- The server can keep reading the same blob for hashing after preparing
the stream message. The wire bound covers this frame only. -/
theorem v3rpc.wp_fillSnapshotSend [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (hp s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64)
    (resp : Loc) (v : etcdserverpb.SnapshotResponse) (bs : List w8)
    (hu : v.unknownFields' = slice.nil) (hb : bs.length ≤ 32 * 1024)
    (hv : models_lab.pbcodec.utf8Valid v.Version' = true)
    (hfit : 72 + bs.length + EtcdPb.lenSize v.Version' < grpcMsgMax) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      v3rpc.hdrIs hp s A cid mid ∗ resp ↦ v ∗ v.Blob' ↦* bs ∗
      v.Header' ↦ (zeroValDef : etcdserverpb.ResponseHeader) }}
    (App (Val (hp @!! go.GoType.PointerType v3rpc.header.ty @!! go!"fillWithoutRevision"))
      (Val #v.Header'))
  {{ RET #(); v.Blob' ↦*□ bs ∗ ∃ term leader : w64,
      snapshotRespSend resp ⟨some ⟨cid, mid, W64 0, term, leader, []⟩,
        v.RemainingBytes', bs, v.Version', []⟩ }} := by
  iintro %Φ Hpre HΦ
  iapply wp_fupd
  iapply v3rpc.wp_fillSnapshotChunk hp s A cid mid resp v bs hu $$ Hpre
  inext
  iintro ⟨#Hb, %term, %leader, Ho⟩
  let c : SnapshotRespC := ⟨some ⟨cid, mid, W64 0, term, leader, []⟩,
    v.RemainingBytes', bs, v.Version', []⟩
  have hl : (snapshotRespEnc c).length ≤ 72 + bs.length + EtcdPb.lenSize v.Version' :=
    (snapshotChunk_wire cid mid term leader v.RemainingBytes' bs v.Version' hb hv
      (Nat.lt_trans hfit (by decide))).1
  rw [snapshotRespEnc_length] at hl
  imod snapshotRespOwnC_freeze resp c ⊤ $$ Ho with #Hr
  imodintro
  iapply HΦ
  iframe Hb
  iexists term, leader
  unfold snapshotRespSend
  isplitr
  · iexact Hr
  ipureintro; exact ⟨hv, Nat.lt_of_le_of_lt hl hfit⟩

/-- A send on a snapshot stream appends precisely c on success. An error can
occur before or after the append. The frozen response remains available. -/
theorem wp_snapshot_Send {Req : StreamMsg GF}
    (si : GoInterfaceOk) (γ : StreamNames) (Up : Nat → Req.M → IProp GF)
    (Dn : Nat → SnapshotRespC → IProp GF) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (L : List SnapshotRespC) (l : Loc) (c : SnapshotRespC) :
  {{ srvStreamIs (GoInterface.ok si) γ Req pbSnapshotResponseS Up Dn ci cd ∗
      srvSendTok (Rep := pbSnapshotResponseS) γ L ∗ snapshotRespSend l c ∗ Dn L.length c }}
    (App (Val #(methods si.ty go!"Send" si.v)) (Val #l))
  {{ (err : GoInterface), RET #err; snapshotRespSend l c ∗
      ((⌜err = GoInterface.nil⌝ ∗ srvSendTok (Rep := pbSnapshotResponseS) γ (L ++ [c])) ∨
       (⌜srvSendErrTy err⌝ ∗ ⌜err ≠ GoInterface.nil⌝ ∗ streamErr err ∗ statusErrOk err ∗
        ∃ L' : List SnapshotRespC, ⌜L' = L ∨ L' = L ++ [c]⌝ ∗
          srvSendTok (Rep := pbSnapshotResponseS) γ L')) }} := by
  iintro %Φ ⟨#Hs, Htok, #Hc, HDn⟩ HΦ
  iunfold srvStreamIs at Hs
  icases Hs with ⟨%si', %heq, -, #Hsend, -⟩
  cases heq
  iapply Hsend $$ %L %l %c [Htok HDn]
  · iframe Htok HDn
    iexact Hc
  iintro !> %err Hres
  iapply HΦ
  iframe Hc
  iexact Hres

/-- RecvMsg returns the full response and its corresponding delivery fact.
EOF and error outcomes retain the destination with no inferred frame. -/
theorem wp_snapshot_RecvMsg {Req : StreamMsg GF}
    (ci : GoInterfaceOk) (γ : StreamNames) (Up : Nat → Req.M → IProp GF)
    (Md : GoString → GrpcMd → IProp GF)
    (Dn : GoString → GrpcMd → Nat → SnapshotRespC → IProp GF)
    (cd : context.ContextDesc (IProp GF)) (Ok : IProp GF → Prop)
    (E : GoInterface → IProp GF) (Cx : GoInterfaceOk → Prop)
    (L : List SnapshotRespC) (out : Loc) (R : IProp GF) (hok : Ok R) :
  {{ cliStreamIs (GoInterface.ok ci) γ Req pbSnapshotResponseS Up Md Dn cd Ok E Cx ∗
      R ∗ cliRecvTok (Rep := pbSnapshotResponseS) γ L ∗ snapshotRespAny out }}
    (App (Val #(methods ci.ty go!"RecvMsg" ci.v)) (Val #(msgAny etcdserverpb.SnapshotResponse.ty out)))
  {{ (err : GoInterface), RET #err; R ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (a : GoString) (md : GrpcMd) (c : SnapshotRespC),
        Md a md ∗ streamDispIs γ a md ∗ snapshotRespRecv out c ∗
        ⌜snapshotRepEnc c (snapshotRespEnc c)⌝ ∗ Dn a md L.length c ∗
        cliRecvTok (Rep := pbSnapshotResponseS) γ (L ++ [c])) ∨
       (eofIs err ∗ ⌜err ≠ GoInterface.nil⌝ ∗ cliRecvTok (Rep := pbSnapshotResponseS) γ L ∗
        downClosed (Rep := pbSnapshotResponseS) γ L ∗ snapshotRespAny out) ∨
       (cliStreamErr err E ∗ snapshotRespAny out)) }} := by
  iintro %Φ ⟨#Hs, HR, Htok, Ho⟩ HΦ
  iunfold cliStreamIs at Hs
  icases Hs with ⟨%ci', %heq, -, #Hrecv, -⟩
  cases heq
  iapply Hrecv $$ %L %out %R [HR Htok Ho]
  · isplitr
    · ipureintro; exact hok
    iframe HR Htok
    iexact Ho
  iintro !> %err ⟨HR, Hres⟩
  iapply HΦ
  iframe HR
  icases Hres with (⟨%he, %a, %md, %c, Hmd, Hd, Hc, HDn, Htok⟩ | Herr)
  · ileft
    isplitr
    · ipureintro; exact he
    iexists a, md, c
    iframe Hmd Hd HDn Htok
    iapply persistent_entails_left (snapshotRespRecv_enc out c) $$ Hc
  iright; iexact Herr

end stream
end Perennial.EtcdGrove
end
