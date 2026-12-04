/-
`json.Unmarshal` into a `**membership.Member` (`Spec/encoding/json/UnmarshalMemberPtrPtr.lean`): the
encoding/json model's `Unmarshal` (proved, `Codec/Unmarshal`) takes the element dispatch's pointer
route for a `**Member` (`*Member` has the generated methods), under the contract `memberJ` (a `*Member`
holding a `Member` with nil URL slices, bytes `memDecode` decodes from it), which `*Member`'s
`JSONModelScan` and `JSONModelUnmarshal` meet (`elemOk`).
-/
module

public import Spec.encoding.json.UnmarshalMemberPtrPtr
public import Spec.encoding.json.Codec.Unmarshal
public import Proof.encoding.json.ElemsScan
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member__JSONModelUnmarshal
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member__JSONModelScan
public import Net.Proof.models_lab.jsoncodec.ScanOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [json_sem : encoding.json.Assumptions]
variable [mem_sem : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions]

open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- The codec contract of decoding into a `*Member`: a `*Member` `l` holding a `Member` with nil URL
slices, bytes that decode from it to `m`; the outcome `Ψ true` once `*l` holds `m`. -/
def membership.memberJ : models_lab.jsoncodec.JsonCodec GF :=
  { enc := fun _ _ => iprop(False)
    dec := fun bs ptr Ψ => iprop(∃ (l : Loc) (v : membership.Member) (m : apply.MemberM),
      ⌜ptr = interface.mkOk (go.GoType.PointerType membership.Member.ty) #l ∧
        v.RaftAttributes'.PeerURLs' = slice.nil ∧ v.Attributes'.ClientURLs' = slice.nil ∧
        membership.memDecode (membership.memberM0 v) bs = some m⌝ ∗
      l ↦ v ∗ (membership.memDecPost l m -∗ Ψ true)) }

/-- Bytes the scanner takes whole are valid to the codec's `jsonValid`. -/
theorem membership.memValid_of_scanL (bs : List w8) (h : JsonScan.scanL bs true = (0, bs.length))
    (hl : bs.length < 2 ^ 63) : models_lab.jsoncodec.jsonValid JsonScan.scanF bs := by
  unfold models_lab.jsoncodec.jsonValid JsonScan.scanF
  rw [h]
  have hu : uint.nat (W64 (bs.length : Int)) = bs.length := by word
  refine ⟨rfl, by rw [hu]; exact Nat.le_refl _, ?_⟩
  rw [hu, List.drop_length]; intro c hc; cases hc

open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- `*Member`'s generated methods meet `memberJ` at every `*Member`. -/
theorem membership.member_elemOk
    (wp_method : membership.Member.JSONModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_scan : membership.Member.JSONModelScan.spec (GF := GF) (hG := hG)) :
    ⊢ _root_.Perennial.encoding.json.elemOk (GF := GF) membership.memberJ JsonScan.scanF
      membership.Member.ty := by
  unfold _root_.Perennial.encoding.json.elemOk
  imodintro
  isplitl
  · iintro %l
    unfold models_lab.jsoncodec.scanOk
    isplitr
    · ipureintro; exact models_lab.jsoncodec.scanF_end_le
    imodintro
    iintro %s %dq %bs %eof %Φ Hs HΦ
    iapply (wp_scan l s dq bs eof) $$ Hs
    iexact HΦ
  · iintro %l
    unfold _root_.Perennial.encoding.json.unmarshalAt
    iintro %data %dq %bs %Ψ %Φ Hd Hdec Hk
    unfold membership.memberJ; dsimp only
    icases Hdec with ⟨%l', %v, %m, %Hj, Hl, Hpost⟩
    obtain ⟨hptr, hpu, hcu, hdec⟩ := Hj
    have hll : l' = l := by
      simp only [interface.mkOk] at hptr
      exact (go.IntoValInj.intoVal_inj (by simpa using hptr)).symm
    subst hll
    have hscan := (membership.memDecode_some hdec).1
    ihave %Hlen := ownSlice_len $$ Hd
    have hl63 : bs.length < 2 ^ 63 := by
      have := Hlen.1; have := Hlen.2
      have : sint.nat data.len < 2 ^ 63 := by word
      omega
    wp_apply (wp_method l' data dq bs l' v m hpu hcu hdec) $$ [$Hd $Hl] as ⟨Hd, Hres⟩
    iapply Hk $$ Hd
    ileft
    isplitr
    · ipureintro; exact membership.memValid_of_scanL bs hscan hl63
    iexists true
    isplitr
    · ipureintro; simp
    iapply Hpost $$ Hres

open go_etcd_io.etcd.server.v3.etcdserver.api in
theorem encoding.json.UnmarshalMemberPtrPtr.wp_proof
    (wp_Unmarshal : _root_.Perennial.encoding.json.Unmarshal.spec (GF := GF) (hG := hG))
    (wp_method : membership.Member.JSONModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_scan : membership.Member.JSONModelScan.spec (GF := GF) (hG := hG)) :
    encoding.json.UnmarshalMemberPtrPtr.spec (GF := GF) (hG := hG) := by
  intro sl dq bs q l v mm hpu hcu hdec
  obtain ⟨hscan, ms, r, -, hobj, -, -⟩ := membership.memDecode_some hdec
  wp_start_folded as ⟨Hsl, Hq, Hl⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  ihave %Hlen := ownSlice_len $$ Hsl
  have hl63 : bs.length < 2 ^ 63 := by
    have := Hlen.1; have := Hlen.2
    have : sint.nat sl.len < 2 ^ 63 := by word
    omega
  have hvalid := membership.memValid_of_scanL bs hscan hl63
  have hT : go.typeSetContains (go.GoType.PointerType membership.Member.ty)
      _root_.Perennial.encoding.json.modelElem.ty = true := by go_type_set
  have hid : go.identByName (go.GoType.PointerType membership.Member.ty) = true := by
    simp [go.identByName, membership.Member.ty]
  have hnull : _root_.Perennial.encoding.json.isNullB bs = false := by
    rw [← hobj]; exact _root_.Perennial.encoding.json.isNullB_brace _
  ihave Hok := membership.member_elemOk wp_method wp_scan
  wp_apply (wp_Unmarshal.2.1 membership.memberJ JsonScan.scanF (V := membership.Member)
      (T := membership.Member.ty) q l sl dq bs
      (fun p ok => iprop(⌜p = l ∧ ok = true⌝ ∗ membership.memDecPost l mm)) hT hid
      _root_.Perennial.encoding.json.scanNonSpace_scanF)
    $$ [Hsl Hq Hl Hok] as %err ⟨Hsl, Hret⟩
  · iframe
    unfold _root_.Perennial.encoding.json.ptrDec
    simp only [Hlnn, ↓reduceIte]
    unfold membership.memberJ; dsimp only
    isplitl [Hok]
    · iexact Hok
    iexists l, v, mm
    iframe Hl
    isplitr
    · ipureintro; exact ⟨rfl, hpu, hcu, hdec⟩
    iintro Hpost
    iframe
    ipureintro; simp
  unfold _root_.Perennial.encoding.json.ptrUnmarshalRet
  simp only [hvalid, ↓reduceIte]
  unfold _root_.Perennial.encoding.json.ptrRet
  simp only [hnull, Bool.false_eq_true, ↓reduceIte]
  icases Hret with ⟨%p, Hq, %Hp, Hret⟩
  have hp : p = l := Hp Hlnn
  subst hp
  icases Hret with (⟨-, %ok, %Hok, %Hpl, Hpost⟩ | ⟨%Hbad, -⟩)
  · obtain ⟨-, rfl⟩ := Hpl
    have herr : err = GoInterface.nil := Hok.2 rfl
    subst herr
    iapply HΦ
    iframe
    ipureintro; rfl
  · exact absurd hvalid Hbad.1

end proof

end EtcdGrove
end Perennial
