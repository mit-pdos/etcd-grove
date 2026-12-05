/-
**`LeaseLeasesResponse`'s grpc reply model as protobuf's codec** (#81 K-a2, step S6 preparation, 2026-12-04;
design `grpc/ka1/DESIGN.md` §2.2; survey row 22, blockers C/C'/H): `pbLeaseLeasesResponse` (`InvLeaseRead.lean`)
restated over its instance (`PbLeaseLeasesResponse.lean`), with the bridge `CodecAtE`, read through
`leaseLeasesRespToM` (the header's model and the elements' `ID`s, in order).

Built as `LeaseRespCodec.lean`: `send = recv` the instance's frozen message at a content whose model is `m`,
with a header. The nested `LeaseStatus` elements are the instance's frozen elements (`leaseStatusRoC`, inside
`roC`), so their unknown fields, which the old model left unpinned, are held exactly. The instance's freeze
law has landed (#37's `etcdserverpb/PbOwnFreeze.lean`), so nothing here takes it as a hypothesis: the producer's
route (`leaseLeasesRespMsgU_of_lit`) freezes the elements (`leaseStatusOwnC_freeze`) and then the reply.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCodec
public import Proof.go_etcd_io.etcd.client.v3.RespCodecBase
public import Proof.go_etcd_io.etcd.client.v3.InvLeaseRead
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseLeasesResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreeze

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

/-- **The encodings of a `*pb.LeaseLeasesResponse` holding `m`** (heap-free): `leaseLeasesRespEnc` of a
content whose model is `m`, with valid unknown fields at every level and a header. -/
def leaseLeasesRespRepEnc : LeaseLeasesRespM → List w8 → Prop :=
  wireEncRel leaseLeasesRespToM (fun c => leaseLeasesRespUfValid c ∧ c.header.isSome = true)
    leaseLeasesRespEnc

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A `*pb.LeaseLeasesResponse` holding `m`** (S6's restated `send` and `recv`, a frozen reply): the
instance's frozen message at a content whose model is `m`, with a header. -/
def leaseLeasesRespMsgU (l : Loc) (m : LeaseLeasesRespM) : IProp GF :=
  iprop(∃ c : LeaseLeasesRespC, (pbLeaseLeasesRespC (GF := GF)).data.roC l c ∗
    ⌜leaseLeasesRespToM c = m ∧ c.header.isSome = true⌝)

instance leaseLeasesRespMsgU_persistent (l : Loc) (m : LeaseLeasesRespM) :
    Persistent (leaseLeasesRespMsgU (GF := GF) l m) := by
  unfold leaseLeasesRespMsgU; rw [pbLeaseLeasesRespC_roC]; infer_instance

/-- **`pbLeaseLeasesResponse` restated over the instance** (`leaseLeasesRespMsgU` its `send` and `recv`). -/
def pbLeaseLeasesResponseU : ProtoMsg GF :=
  { pbLeaseLeasesResponse with
    send := leaseLeasesRespMsgU, recv := leaseLeasesRespMsgU,
    recv_persistent := fun l m => leaseLeasesRespMsgU_persistent l m }

theorem pbLeaseLeasesResponseU_send :
    (pbLeaseLeasesResponseU (GF := GF)).send = leaseLeasesRespMsgU := rfl

open Iris.ProofMode in
/-- **Frozen `LeaseStatus` elements hold their `ID`s, in order** (the old model's per-element cells). -/
theorem leaseStatusesRoC_ids (ps : List Loc) (ks : List LeaseStatusC) :
    (□ [∗list] p;k ∈ ps;ks, leaseStatusRoC (GF := GF) p k) ⊢
      [∗list] i ↦ p ∈ ps, ∃ id : w64, ⌜(ks.map (·.id))[i]? = some id⌝ ∗
        structFieldRef etcdserverpb.LeaseStatus go!"ID" p ↦□ id :=
  BigSepL.bigSepL_intro fun i p hp => by
    iintro #H
    ihave %Hl := BigSepL2.bigSepL2_length $$ H
    have hi : i < ks.length := by
      rw [← Hl]; exact (List.getElem?_eq_some_iff.mp hp).1
    have hk : ks[i]? = some ks[i] := List.getElem?_eq_getElem hi
    ihave Hk := (BigSepL2.bigSepL2_lookup hp hk) $$ H
    unfold leaseStatusRoC leaseStatusCells leaseStatusFields
    icases Hk with ⟨-, #Hid, -, -⟩
    iexists ks[i].id
    isplitr
    · ipureintro; rw [List.getElem?_map, hk]; rfl
    iexact Hid

open Iris.ProofMode in
/-- **The restated message gives the old one** (a consumer's proof is kept at the switch): the frozen
message's `Header` and `Leases` cells, its frozen header's fields, its frozen elements' `ID`s. -/
theorem leaseLeasesRespMsgU_msg (l : Loc) (m : LeaseLeasesRespM) :
    leaseLeasesRespMsgU (GF := GF) l m ⊢ leaseLeasesRespMsg l m := by
  unfold leaseLeasesRespMsgU
  rw [pbLeaseLeasesRespC_roC]
  unfold leaseLeasesRespRoC leaseLeasesRespSubs leaseLeasesRespMsg
  iintro ⟨%c, ⟨%Hn, ⟨%ph, %ss, %ps, #H1, #H2, #H3, #Hh, #Hk⟩, -, -⟩, %Hm⟩
  obtain ⟨rfl, hs⟩ := Hm
  ihave %Hl := BigSepL2.bigSepL2_length $$ Hk
  simp only [leaseLeasesRespToM]
  isplitr
  · ipureintro; exact Hn
  iexists ph, ss, ps
  isplitr
  · iexact H1
  isplitr
  · iapply (optHdr_hdrFull ph c.header hs)
    iexact Hh
  isplitr
  · iexact H2
  isplitr
  · iexact H3
  isplitr
  · ipureintro; rw [List.length_map]; exact Hl
  iapply (leaseStatusesRoC_ids ps c.leases)
  imodintro
  iexact Hk

open Iris.ProofMode in
/-- **Owned `LeaseStatus` elements frozen** (#37's `leaseStatusOwnC_freeze`, element-wise). -/
theorem leaseStatusesOwnC_freeze (ps : List Loc) : ∀ ks : List LeaseStatusC,
    ([∗list] p;k ∈ ps;ks, leaseStatusOwnC (GF := GF) p k) ⊢
      |={⊤}=> [∗list] p;k ∈ ps;ks, leaseStatusRoC p k := by
  induction ps with
  | nil =>
    intro ks
    iintro H
    ihave %h := BigSepL2.bigSepL2_nil_inv_left $$ H
    subst h
    imodintro
    iapply BigSepL2.bigSepL2_nil.2; itrivial
  | cons p ps ih =>
    intro ks
    iintro H
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H with ⟨%k, %ks', %e, H1, Hs⟩
    subst e
    have hf : leaseStatusOwnC (GF := GF) p k ⊢ |={⊤}=> leaseStatusRoC p k := leaseStatusOwnC_freeze p k ⊤
    imod hf $$ H1 with H1
    imod (ih ks') $$ Hs with Hs
    imodintro
    iapply BigSepL2.bigSepL2_cons.2
    iframe

open Iris.ProofMode in
/-- **The producer's route to the restated message**: a struct literal with a frozen header and a slice of
owned `LeaseStatus` elements is, once the elements are frozen, an owned message (the instance's intro law),
frozen by the instance's freeze law (#37's, landed). -/
theorem leaseLeasesRespMsgU_of_lit (l : Loc) (v : etcdserverpb.LeaseLeasesResponse) (h : HdrC)
    (ps : List Loc) (ks : List LeaseStatusC) (ds du : DFrac) (uf : List w8)
    (hu : ufWire leaseLeasesRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' (some h) ∗ v.Leases' ↦*{ds} ps ∗
      ([∗list] p;k ∈ ps;ks, leaseStatusOwnC (GF := GF) p k) ∗ v.unknownFields' ↦*{du} uf ⊢
      |={⊤}=> leaseLeasesRespMsgU (GF := GF) l ⟨hdrMOfC h, ks.map (·.id)⟩ := by
  iintro ⟨Hl, Hh, Hps, Hks, Hu⟩
  imod (leaseStatusesOwnC_freeze ps ks) $$ Hks with Hks
  ihave Ho := leaseLeasesRespOwnC_intro l v (some h) ps ks ds du uf hu $$ [Hl Hh Hps Hks Hu]
  · iframe
  have hf : leaseLeasesRespOwnC (GF := GF) l ⟨some h, ks, uf⟩ ⊢ |={⊤}=> leaseLeasesRespRoC l ⟨some h, ks, uf⟩ :=
    leaseLeasesRespOwnC_freeze l _ ⊤
  imod hf $$ Ho with Hr
  imodintro
  unfold leaseLeasesRespMsgU
  rw [pbLeaseLeasesRespC_roC]
  iexists (⟨some h, ks, uf⟩ : LeaseLeasesRespC)
  iframe Hr
  ipureintro; exact ⟨rfl, rfl⟩

open Iris.ProofMode in
/-- **The restated `pbLeaseLeasesResponse` is protobuf's codec at `pbLeaseLeasesRespC`** (closed: the
instance's freeze law is #37's). -/
theorem pbLeaseLeasesResponseU_codecAt :
    (pbLeaseLeasesResponseU (GF := GF)).CodecAtE leaseLeasesRespRepEnc pbLeaseLeasesRespC
      pbLeaseLeasesRespO leaseLeasesRespToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, ⟨hu, -⟩, rfl⟩
    exact ⟨c, rfl, trivial, (pbLeaseLeasesRespC_ufValid c).2 hu, rfl⟩
  · -- the sender's message: frozen, comes back
    intro l m
    rw [pbLeaseLeasesResponseU_send]
    unfold leaseLeasesRespMsgU
    rw [pbLeaseLeasesRespC_roC]
    iintro ⟨%c, #Hc, %Hm⟩
    obtain ⟨rfl, hs⟩ := Hm
    ihave %Hu := leaseLeasesRespRoC_valid l c $$ Hc
    iexists PbHold.frozen, c
    simp only [pbHeld, pbLeaseLeasesRespC_roC]
    isplitr
    · ipureintro
      exact ⟨rfl, fun _ => ⟨c, rfl, ⟨Hu, hs⟩, rfl⟩, fun h => absurd h (Nat.lt_irrefl _)⟩
    isplitr
    · iexact Hc
    · iintro -
      iexists c
      isplitr
      · iexact Hc
      · ipureintro; exact ⟨rfl, hs⟩
  · -- a blank message is any owned message
    intro l
    change iprop(l ↦ (zero_val etcdserverpb.LeaseLeasesResponse)) ⊢ leaseLeasesRespAny l
    unfold leaseLeasesRespAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: owned, frozen by the instance's law
    intro l c _ huniq henc
    obtain ⟨c', hc', ⟨hu', hs'⟩, heq⟩ := henc
    have hcc : c' = c := huniq c' trivial ((pbLeaseLeasesRespC_ufValid c').2 hu') heq.symm
    have hs : c.header.isSome = true := by rw [← hcc]; exact hs'
    change leaseLeasesRespOwnC l c ⊢ |={⊤}=> iprop(leaseLeasesRespMsgU l (leaseLeasesRespToM c) ∗ True)
    have hf : leaseLeasesRespOwnC (GF := GF) l c ⊢ |={⊤}=> leaseLeasesRespRoC l c :=
      leaseLeasesRespOwnC_freeze l c ⊤
    iintro H
    imod hf $$ H with Hr
    imodintro
    isplitl
    · unfold leaseLeasesRespMsgU
      rw [pbLeaseLeasesRespC_roC]
      iexists c
      iframe Hr
      ipureintro; exact ⟨rfl, hs⟩
    · ipureintro; trivial


open Iris.ProofMode in
/-- **Listed `LeaseStatus`es owned with no unknown fields are owned instances** (#81 (b), 2026-12-05: the
`LeaseLeases` handler's listing, `leasesListIs`'s elements). -/
theorem leaseStatusesOwnC_of_list : ∀ (ps : List Loc) (ids : List w64), ps.length = ids.length →
    ([∗list] k ↦ p ∈ ps, ∃ (st : etcdserverpb.LeaseStatus) (id : w64),
        ⌜ids[k]? = some id ∧ st.ID' = id ∧ st.unknownFields' = slice.nil⌝ ∗ p ↦ st) ⊢@{IProp GF}
      [∗list] p;k ∈ ps;ids.map (fun id => (⟨id, []⟩ : LeaseStatusC)), leaseStatusOwnC p k
  | [], [], _ => by
    iintro -
    simp only [List.map_nil]
    iapply BigSepL2.bigSepL2_nil.2; itrivial
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, id :: ids, h => by
    have ih := leaseStatusesOwnC_of_list ps ids (by simpa using h)
    iintro ⟨⟨%st, %id', %Hs, Hp⟩, Ht⟩
    obtain ⟨Hi, Hid, Hu⟩ := Hs
    simp only [List.getElem?_cons_zero, Option.some.injEq] at Hi
    subst Hi
    subst Hid
    ihave Hu' : st.unknownFields' ↦* ([] : List w8) $$ []
    · rw [Hu]; iapply ownSlice_nil
    icombine Hp Hu' as Hc
    ihave Ho := leaseStatusOwnC_intro p st (DFrac.own 1) [] (ufWire_nil _) $$ Hc
    have ih' : ([∗list] k ↦ q ∈ ps, ∃ (st' : etcdserverpb.LeaseStatus) (i : w64),
        ⌜(st.ID' :: ids)[k + 1]? = some i ∧ st'.ID' = i ∧ st'.unknownFields' = slice.nil⌝ ∗ q ↦ st') ⊢@{IProp GF}
        [∗list] p;k ∈ ps;ids.map (fun id => (⟨id, []⟩ : LeaseStatusC)), leaseStatusOwnC p k := by
      simp only [List.getElem?_cons_succ]; exact ih
    ihave Hts := ih' $$ Ht
    simp only [List.map_cons]
    iapply BigSepL2.bigSepL2_cons.2
    iframe Ho Hts

end defs

end EtcdGrove
end Perennial
