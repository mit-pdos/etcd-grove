/-
**Maintenance.Downgrade's messages are protobuf's codec** (2026-12-28), in the form of `MaintReqCodec.lean` and
`MaintRepCodec.lean`: the bridges of the two models (`MaintDowngradeMsg.lean`) to the generated instances, and a client's
literal as a sender's message.
-/
module

public import Proof.google_golang_org.grpc.CodecAtOf
public import Proof.google_golang_org.grpc.CodecFrozen
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreezeReqM
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintDowngradeMsg

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A client's struct literal below grpc's message limit is a sender's `DowngradeRequest`.** -/
theorem pbDowngradeRequest_send_intro (inp : Loc) (req : etcdserverpb.DowngradeRequest) (hu : req.unknownFields' = slice.nil)
    (hs : (pbDowngradeRequest (GF := GF)).wireLen ⟨req.Action', req.Version', []⟩ < grpcMsgMax) :
    inp ↦ req ⊢ (pbDowngradeRequest (GF := GF)).send inp ⟨req.Action', req.Version', []⟩ := by
  simp only [pbDowngradeRequest]
  iintro Hl
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu]
  isplitl
  · iapply (downgradeReqOwnC_intro inp req (DFrac.own 1) [] (ufWire_nil _))
    iframe Hl
    iexact Hu
  · ipureintro; exact ⟨trivial, hs⟩

/-- **A sender's `DowngradeRequest` is an owned struct.** -/
theorem pbDowngradeRequest_send_own (l : Loc) (m : DowngradeReqC) :
    (pbDowngradeRequest (GF := GF)).send l m ⊢ ∃ v : etcdserverpb.DowngradeRequest, l ↦ v := by
  simp only [pbDowngradeRequest]
  exact sep_elim_left.trans (downgradeReqOwnC_any l m)

/-- **`pbDowngradeRequest` is protobuf's codec at the generated instance.** -/
theorem pbDowngradeRequest_codecAt :
    (pbDowngradeRequest (GF := GF)).CodecAtE downgradeReqEncM pbDowngradeReqC pbDowngradeReqO (fun c => c) := by
  show (pbDowngradeRequest (GF := GF)).CodecAtE (wireEncRel (fun c : DowngradeReqC => c)
    (fun c => downgradeReqStrOk c ∧ ufWire downgradeReqSchema c.uf ∧ c.uf = [] ∧ downgradeReqSize c < grpcMsgMax)
    (pbEncC (pbDowngradeReqC (GF := GF)))) pbDowngradeReqC pbDowngradeReqO (fun c => c)
  refine ProtoMsg.codecAtE_of rfl ?_ ?_ ?_ ?_ ?_
  · intro c h
    exact ⟨h.1, (pbDowngradeReqC_ufValid c).2 h.2.1⟩
  · intro l (m : DowngradeReqC)
    show iprop(downgradeReqOwnC l m ∗ ⌜m.uf = [] ∧ downgradeReqSize m < grpcMsgMax⌝) ⊢ iprop(∃ c : DowngradeReqC, downgradeReqOwnC l c ∗
      ⌜c = m ∧ _ ∧ downgradeReqSize c ≤ downgradeReqSize m⌝ ∗
      (downgradeReqOwnC l c -∗ (downgradeReqOwnC l m ∗ ⌜m.uf = [] ∧ downgradeReqSize m < grpcMsgMax⌝)))
    iintro ⟨Hc, %Hv⟩
    iexists m
    isplitl [Hc]
    · iexact Hc
    isplitr
    · ipureintro
      exact ⟨rfl, fun hm => ⟨hm, by rw [Hv.1]; exact ufWire_nil _, Hv.1, Hv.2⟩, Nat.le_refl _⟩
    iintro H
    isplitl [H]
    · iexact H
    · ipureintro; exact Hv
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.DowngradeRequest)) ⊢ downgradeReqAny l
    unfold downgradeReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l (c : DowngradeReqC) h
    show downgradeReqOwnC (GF := GF) l c ⊢ |={⊤}=> downgradeReqRoC l c ∗ iprop(True)
    iintro H
    imod downgradeReqOwnC_freeze l c ⊤ $$ H with #Hr
    imodintro
    isplitr
    · iexact Hr
    · itrivial

open Iris.ProofMode in
/-- **`pbDowngradeResponse` is protobuf's codec at the generated instance.** -/
theorem pbDowngradeResponse_codecAt :
    (pbDowngradeResponse (GF := GF)).CodecAtE downgradeRepEncM pbDowngradeRespC pbDowngradeRespO (fun c => c) := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbDowngradeResponse (GF := GF)) (I := pbDowngradeRespC) (O := pbDowngradeRespO) (toM := fun c => c)
    (fun c : DowngradeRespC => c.uf = [])
    (fun c : DowngradeRespC => models_lab.pbcodec.utf8Valid c.version = true ∧ downgradeRespUfValid c ∧ c.uf = []) rfl
    (fun c => ⟨fun h => ⟨(pbDowngradeRespC_marshals c).2 h.1, (pbDowngradeRespC_ufValid c).2 h.2.1, h.2.2⟩,
      fun h => ⟨(pbDowngradeRespC_marshals c).1 h.1, (pbDowngradeRespC_ufValid c).1 h.2.1, h.2.2⟩⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l (m : DowngradeRespC)
    show iprop(downgradeRespRoC (GF := GF) l m ∗ ⌜m.uf = []⌝) ⊣⊢ iprop(∃ c : DowngradeRespC, downgradeRespRoC l c ∗ ⌜c = m ∧ c.uf = []⌝)
    constructor
    · iintro ⟨H, %Hu⟩
      iexists m
      iframe H
      ipureintro; exact ⟨rfl, Hu⟩
    · iintro ⟨%c, H, %Hm⟩
      obtain ⟨rfl, Hu⟩ := Hm
      iframe H
      ipureintro; exact Hu
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.DowngradeResponse)) ⊢ downgradeRespAny l
    unfold downgradeRespAny
    iintro H; iexists _; iexact H
  · intro l (c : DowngradeRespC) _ _
    show downgradeRespOwnC (GF := GF) l c ⊢ |={⊤}=> downgradeRespRd l c ∗ iprop(True)
    unfold downgradeRespOwnC downgradeRespOwnP downgradeRespRd
    iintro ⟨%sc, %ph, %v, Hl, %Hv, -, -⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    rcases v with ⟨st, ph', x, us, sc'⟩
    simp only at Hv
    obtain ⟨-, h1, -, -⟩ := Hv
    subst h1
    iStructNamed Hl
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Version with #F1
    imodintro
    isplitl
    · isplitr
      · ipureintro; exact Hl0
      iexact F1
    · itrivial

end defs

end etcd_dist
end EtcdGrove
end Perennial
