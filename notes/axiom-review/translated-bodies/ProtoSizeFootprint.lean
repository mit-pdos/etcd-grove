module
public import Proof.google_golang_org.protobuf.proto.Size
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.WarnSizeOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeaderIntro
@[expose] public section
set_option linter.unusedSectionVars false
/-! The axiom `proto.Size.wp_proof` (its range-response clause) against the translated body: the
precondition says nothing of the size caches, which the body stores. The same program, from the same
state (an owned `RangeResponse` whose cache holds 7, an owned zero header):
`proto.Size(r); r.sizeCache` returns 7 by the axiom (the cache framed) and 3 by the body. -/
noncomputable section
namespace Perennial
namespace EtcdGrove
namespace protoSizeCheck
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic go_etcd_io.etcd.api.v3 EtcdPb
section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [go_etcd_io.etcd.api.v3.mvccpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

/-- `proto.Size(r); r.sizeCache`. -/
abbrev prog (l : Loc) : Expr :=
  Seq (App (Val (@! google_golang_org.protobuf.proto.Size))
      (Val #(interface.mkOk (go.GoType.PointerType etcdserverpb.RangeResponse.ty) #l)))
    (App (Val (GoInstruction (GoLoad go.int32)))
      (Val #(structFieldRef etcdserverpb.RangeResponse go!"sizeCache" l)))

/-- A fresh response with a zero header at `h`, its size cache holding `7`. -/
def resp0 (h : Loc) : etcdserverpb.RangeResponse :=
  { (zeroValDef : etcdserverpb.RangeResponse) with Header' := h, Kvs' := slice.nil, unknownFields' := slice.nil, sizeCache' := W32 7 }

def hdr0 : etcdserverpb.ResponseHeader :=
  { (zeroValDef : etcdserverpb.ResponseHeader) with unknownFields' := slice.nil }

def st (l h : Loc) : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ l ↦ resp0 h ∗ h ↦ hdr0)

/-- **By the axiom**: safe, and returns 7. -/
theorem by_axiom (l h : Loc) :
    st (GF := GF) l h ⊢ (WP (prog (go_gctx := go_gctx) (sem := sem) l) {{ v, ⌜v = #(W32 7)⌝ }} : IProp GF) := by
  unfold st
  iintro ⟨#Hpkg, Hl, Hh⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hln⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hh with ⟨Hh, %Hhn⟩
  iStructNamed Hl
  iStructNamedSuffix Hh "h"
  ipersist Header
  ipersist Kvs
  ipersist More
  ipersist Count
  ipersist Revisionh
  simp only [resp0, hdr0]
  wp_apply ((proto.Size.wp_proof (GF := GF) (hG := hG)).2.1 l (zeroValDef : w64) [] (zeroValDef : Bool) (zeroValDef : w64))
    $$ [ClusterIdh MemberIdh RaftTermh LeaderIdh] as %n -
  · isplitr
    · iunfold txn.rangeResponseIs
      isplitr
      · ipureintro; exact Hln
      iexists h, slice.nil, []
      iframe Header Revisionh Kvs More Count
      isplitr
      · ipureintro; exact Hhn
      isplitr
      · iapply ownSlice_nil
      iunfold txn.kvsIs
      isplitr
      · ipureintro; rfl
      imodintro
      iintro %i %p %v %hp
      simp at hp
    · iunfold txn.respHdrOwn
      iexists h
      iframe Header
      isplitr
      · ipureintro; exact Hhn
      iexists _, _, _, _
      iframe
  ipureintro; rfl

/-- The content the body reads. -/
def c0 : RangeRespC := ⟨some (hdrOfStruct hdr0), [], false, W64 0, []⟩

/-- `proto.Size` from a `PbModelSize(false)` triple (as `txn.proto.Size.wp_proofOfModelSize`, the post kept). -/
theorem size_of_model (l : Loc) (P : IProp GF) (Q : w64 → IProp GF)
    (hS : {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ P }}
      (App (Val (l @!! go.GoType.PointerType etcdserverpb.RangeResponse.ty @!! go!"PbModelSize")) (Val #false))
      {{ (n : w64), RET #n; Q n }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ P }}
      (App (Val (@! google_golang_org.protobuf.proto.Size))
        (Val #(interface.mkOk (go.GoType.PointerType etcdserverpb.RangeResponse.ty) #l)))
    {{ (n : w64), RET #n; Q n }} := by
  wp_start as HP
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_apply (txn.proto.modelOf.wp_proofTy etcdserverpb.RangeResponse.ty (by go_type_set) l)
  wp_apply hS $$ [$Hat $HP] as %n HQ
  iapply HΦ $$ HQ

theorem size0 : rangeRespSize c0 = 2 := by
  simp [rangeRespSize, c0, hdrSize, hdrOfStruct, hdr0, varSize, kvRepSize, zeroValDef, zero_val]
  simp [EtcdPb.optLenSize, varintSize, varintEnc]

/-- **By the translated body** (`RangeResponse.PbModelSize`'s proved triple): safe, and returns 3. -/
theorem by_body (l h : Loc) :
    st (GF := GF) l h ⊢ (WP (prog (go_gctx := go_gctx) (sem := sem) l) {{ v, ⌜v = #(W32 3)⌝ }} : IProp GF) := by
  unfold st
  iintro ⟨#Hpkg, Hl, Hh⟩
  iapply fupd_wp
  imod hdrRoC_intro h hdr0 rfl ⊤ $$ Hh with #Hh
  imodintro
  wp_apply (size_of_model l _ _ (RangeResponse.wp_PbModelSizeOwned (GF := GF) (hG := hG) l c0 (W32 7) h slice.nil [] false))
    $$ [Hl] as %n Hpost
  · simp only [Bool.false_eq_true, ↓reduceIte]
    isplitl
    rotate_left
    · itrivial
    iunfold rangeRespOwnP
    iexists resp0 h
    iframe Hl
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, ufWire_nil _⟩
    simp only [c0, optHdr]
    iframe Hh
    isplitr
    · iexists DFrac.own 1; iapply ownSlice_nil
    isplitr
    · iapply BigSepL2.bigSepL2_nil.2; itrivial
    iexists DFrac.own 1
    simp only [resp0]
    iapply ownSlice_nil
  icases Hpost with ⟨%sc', Hown, %Hsz, -⟩
  have hs := size0
  obtain ⟨-, hsc⟩ := Hsz (by rw [hs]; decide)
  rw [hs] at hsc
  subst hsc
  iunfold rangeRespOwnP at Hown
  icases Hown with ⟨%v, Hl, %Hv, -⟩
  obtain ⟨-, -, -, -, hc, -⟩ := Hv
  iStructNamed Hl
  rw [hc]
  wp_auto
  ipureintro; rfl
end proof
end protoSizeCheck
end EtcdGrove
end Perennial
#print axioms Perennial.EtcdGrove.protoSizeCheck.by_axiom
#print axioms Perennial.EtcdGrove.protoSizeCheck.by_body
