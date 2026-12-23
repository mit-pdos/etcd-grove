/- Restore writes the protobuf form of the new cluster's two identifiers.
Both fields are present, even when an identifier is zero. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalMetaBytes
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Metadata__GetNodeID
public import Proof.google_golang_org.protobuf.proto.modelOfTyped
public import Proof.google_golang_org.protobuf.proto.growcap
public import Net.Proof.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.AppendVarint
public import Net.Proof.models_lab.pbcodec.AppendTag
public import Perennial.Proof.sync.atomic.Link

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3

set_option goose.wp.extras true

/-- Both tags are present and each of the two varints uses at most ten bytes. -/
theorem restore.walMetaEnc_bounds [GooseExts] (id cid : w64) :
    (walMetaEnc id cid).length ≤ 22 ∧ walMetaEnc id cid ≠ [] := by
  have hn := models_lab.pbcodec.varintSize_le (uint.nat id) id.isLt
  have hc := models_lab.pbcodec.varintSize_le (uint.nat cid) cid.isLt
  unfold varintSize at hn hc
  simp [walMetaEnc_bytes]
  omega

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions] [models_lab.pbcodec.Assumptions]

def restore.metaFields (p pn pc : Loc) (id cid : w64) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ p.[etcdserverpb.Metadata, go!"NodeID"] ↦ pn ∗ pn ↦ id ∗
    p.[etcdserverpb.Metadata, go!"ClusterID"] ↦ pc ∗ pc ↦ cid ∗
    p.[etcdserverpb.Metadata, go!"unknownFields"] ↦ slice.nil)

theorem etcdserverpb.Metadata.PbModelSize.wp_proofRestore (p pn pc : Loc) (id cid : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
       p ↦ ({ (zero_val etcdserverpb.Metadata) with NodeID' := pn, ClusterID' := pc } : etcdserverpb.Metadata) ∗
       pn ↦ id ∗ pc ↦ cid }}
      (App (Val (p @!! go.GoType.PointerType etcdserverpb.Metadata.ty @!! go!"PbModelSize")) (Val #false))
    {{ (n : w64), RET #n; restore.metaFields p pn pc id cid ∗ ⌜0 < sint.Z n⌝ }} := by
  wp_start as ⟨Hm, Hn, Hc⟩
  ihave %hp := typedPointsto_not_null _ _ _ $$ Hm
  ihave %hn := typedPointsto_not_null _ _ _ $$ Hn
  ihave %hc := typedPointsto_not_null _ _ _ $$ Hc
  iStructNamed Hm
  wp_auto
  simp only [decide_eq_false hp]
  wp_auto
  simp only [decide_eq_false hn, Bool.not_false]
  wp_auto
  wp_apply models_lab.pbcodec.SizeVarint.wp_proof
  simp only [decide_eq_false hc, Bool.not_false]
  wp_auto
  wp_apply models_lab.pbcodec.SizeVarint.wp_proof
  have h1 := models_lab.pbcodec.varintSize_le (uint.nat id) id.isLt
  have h2 := models_lab.pbcodec.varintSize_le (uint.nat cid) cid.isLt
  wp_if_destruct
  all_goals
    wp_apply (_root_.Perennial.sync.atomic.wp_StoreInt32 _ _)
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from CoPset.subseteq_top)
    iintro Hclose
    inext
    iexists _
    iframe sizeCache
    iintro -
    imod Hclose with -
    imodintro
    wp_auto
    iapply HΦ
    iunfold restore.metaFields
    iframe
    ipureintro
    exact ⟨hp, by word⟩

theorem etcdserverpb.Metadata.PbModelAppend.wp_proofRestore
    (p pn pc : Loc) (id cid : w64) (b : GoSlice) :
    {{ restore.metaFields (GF := GF) p pn pc id cid ∗
       b ↦* ([] : List w8) ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (p @!! go.GoType.PointerType etcdserverpb.Metadata.ty
        @!! go!"PbModelAppend")) (Val #b)) (Val #true))
    {{ (d : GoSlice), RET (PairV #d #GoInterface.nil); d ↦* walMetaEnc id cid }} := by
  wp_start as ⟨Hm, Hb, Hcap⟩
  iunfold restore.metaFields at Hm
  icases Hm with ⟨%hp, HN, Hn, HC, Hc, Hu⟩
  ihave %hn := typedPointsto_not_null _ _ _ $$ Hn
  ihave %hc := typedPointsto_not_null _ _ _ $$ Hc
  ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  wp_auto
  simp only [decide_eq_false hp]
  wp_auto
  simp only [decide_eq_false hn, Bool.not_false]
  wp_auto
  wp_apply (models_lab.pbcodec.AppendTag.wp_proof models_lab.pbcodec.AppendVarint.wp_proof
    _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, -⟩
  wp_apply models_lab.pbcodec.AppendVarint.wp_proof $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, -⟩
  simp only [decide_eq_false hc, Bool.not_false]
  wp_auto
  wp_apply (models_lab.pbcodec.AppendTag.wp_proof models_lab.pbcodec.AppendVarint.wp_proof
    _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b3 ⟨Hb, Hcap, -⟩
  wp_apply models_lab.pbcodec.AppendVarint.wp_proof $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, -⟩
  wp_apply wp_slice_append $$ [$Hb $Hcap $Hnil] as %b5 ⟨Hb, -, -⟩
  iapply HΦ
  simp only [walMetaEnc, WalEnc.optVarintField, Wire.tag, List.nil_append, List.append_nil, List.append_assoc]
  iexact Hb

omit [models_lab.pbcodec.Assumptions] in
theorem etcdserverpb.Metadata.PbModelIsInit.wp_proofRestore (p : Loc) :
    {{ (True : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType etcdserverpb.Metadata.ty @!! go!"PbModelIsInit")) (Val #()))
    {{ RET #true; True }} := by
  wp_start
  wp_auto
  iapply HΦ
  itrivial

variable [google_golang_org.protobuf.proto.Assumptions]

abbrev restore.metadataMarshal (p pn pc : Loc) (id cid : w64) : Prop :=
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗
       p ↦ ({ (zero_val etcdserverpb.Metadata) with NodeID' := pn, ClusterID' := pc } : etcdserverpb.Metadata) ∗
       pn ↦ id ∗ pc ↦ cid }}
      (App (Val (@! google_golang_org.protobuf.proto.Marshal))
        (Val #(interface.mkOk (go.GoType.PointerType etcdserverpb.Metadata.ty) #p)))
    {{ (d : GoSlice), RET (PairV #d #GoInterface.nil); d ↦* walMetaEnc id cid ∗ ⌜d ≠ slice.nil⌝ }}

theorem proto.Marshal.wp_proofRestore (p pn pc : Loc) (id cid : w64) :
    restore.metadataMarshal (GF := GF) p pn pc id cid := by
  have hT : go.typeSetContains (go.GoType.PointerType etcdserverpb.Metadata.ty)
      google_golang_org.protobuf.proto.pbModelMessage.ty = true := by go_type_set
  unfold restore.metadataMarshal
  wp_start as ⟨Hm, Hn, Hc⟩
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  wp_auto
  wp_apply (proto.modelOfTyped.wp_proof _ _ hT)
  wp_method_call; wp_call
  wp_auto
  wp_apply (etcdserverpb.Metadata.PbModelSize.wp_proofRestore p pn pc id cid)
    $$ [$Hat $Hm $Hn $Hc] as %n ⟨Hm, %Hn⟩
  have hg : sint.Z (0 : w64) < sint.Z ((0 : w64) + n) := by word
  rw [decide_eq_true hg]
  wp_auto
  wp_apply (proto.growcap.wp_proof 0 (0 + n) (by decide) hg) as %nc %Hnc
  wp_apply (wp_slice_make3 (V := w8) (0 : w64) nc ⟨by decide, by omega⟩) as %nb ⟨Hnb, Hnbcap, -⟩
  ihave Hb : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  wp_apply wp_slice_copy nb _ slice.nil ([] : List w8) (DFrac.own 1) $$ [$Hnb $Hb] as %k ⟨-, Hnb, -⟩
  try wp_auto
  simp only [List.replicate_zero, List.length_nil, List.take_zero, List.drop_zero, List.nil_append]
  wp_apply (etcdserverpb.Metadata.PbModelAppend.wp_proofRestore p pn pc id cid nb)
    $$ [$Hm $Hnb $Hnbcap] as %d Hd
  wp_apply (etcdserverpb.Metadata.PbModelIsInit.wp_proofRestore p)
  ihave %Hdl := ownSlice_len _ _ _ $$ Hd
  have h0 : d.len ≠ W64 0 := by
    intro h
    have he : walMetaEnc id cid = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [Hdl.1, h]; rfl
    exact (restore.walMetaEnc_bounds id cid).2 he
  simp only [decide_eq_false h0]
  wp_auto
  iapply HΦ
  iframe Hd
  ipureintro
  intro h; subst d; exact h0 rfl

/-- The exact encoding read by the server's WAL bootstrap on restart. -/
theorem restore.wp_marshalMetadata (p pn pc : Loc) (id cid : w64) :
    restore.metadataMarshal (GF := GF) p pn pc id cid :=
  proto.Marshal.wp_proofRestore p pn pc id cid

end Perennial.EtcdGrove
