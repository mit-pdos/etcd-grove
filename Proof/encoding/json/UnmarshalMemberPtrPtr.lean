/-
`json.Unmarshal` into a `**membership.Member` (`Spec/encoding/json/UnmarshalMemberPtrPtr.lean`): the
encoding/json model's `Unmarshal` (proved, `Codec/Unmarshal`) takes the element dispatch's pointer
route for a `**Member` (`*Member` has the generated methods), under the contract `memberJ` (a `*Member`
holding a `Member` with nil URL slices, bytes `memDecodeT` decodes from it without error), which
`*Member`'s `JSONModelScan` and total `JSONModelUnmarshal` meet (`elemOk`, given `isPkgInit membership`).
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
slices, bytes that decode from it without error to `st`; the outcome `Ψ true` once `*l` holds `st`. -/
def membership.memberJ : models_lab.jsoncodec.JsonCodec GF :=
  { enc := fun _ _ => iprop(False)
    dec := fun bs ptr Ψ => iprop(∃ (l : Loc) (v : membership.Member) (st : membership.MemSt),
      ⌜ptr = interface.mkOk (go.GoType.PointerType membership.Member.ty) #l ∧
        v.RaftAttributes'.PeerURLs' = slice.nil ∧ v.Attributes'.ClientURLs' = slice.nil ∧
        membership.memDecodeT (membership.memberM0 v) bs = some st⌝ ∗
      l ↦ v ∗ (membership.memDecPostT l st -∗ Ψ true)) }

/-- Bytes `Valid` accepts are valid to the codec's `jsonValid`. -/
theorem membership.jsonValid_of_memValid (bs : List w8) (h : membership.memValid bs)
    (hl : bs.length < 2 ^ 63) : models_lab.jsoncodec.jsonValid JsonScan.scanF bs := by
  obtain ⟨h1, h2⟩ := h
  have hle := JsonScan.scanL_le bs true
  have hu : uint.nat (W64 ((JsonScan.scanL bs true).2 : Int)) = (JsonScan.scanL bs true).2 := by word
  unfold models_lab.jsoncodec.jsonValid
  refine ⟨h1, ?_, ?_⟩
  · simp only [JsonScan.scanF]; rw [hu]; exact hle
  · simp only [JsonScan.scanF]; rw [hu]
    intro c hc
    unfold JsonScan.skipEnd at h2
    have hpre := List.takeWhile_prefix JsonScan.spB (l := bs.drop (JsonScan.scanL bs true).2)
    have heq : (bs.drop (JsonScan.scanL bs true).2).takeWhile JsonScan.spB =
        bs.drop (JsonScan.scanL bs true).2 :=
      hpre.eq_of_length (by rw [List.length_drop]; omega)
    rw [← heq] at hc
    have := JsonScan.mem_takeWhile' JsonScan.spB _ c hc
    revert this
    unfold models_lab.jsoncodec.spaceB JsonScan.spB
    intro this
    exact this

open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- `*Member`'s generated methods meet `memberJ` at every `*Member`. -/
theorem membership.member_elemOk
    (wp_method : membership.Member.JSONModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_scan : membership.Member.JSONModelScan.spec (GF := GF) (hG := hG)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ⊢
      _root_.Perennial.encoding.json.elemOk (GF := GF) membership.memberJ JsonScan.scanF
      membership.Member.ty := by
  iintro #Hpkg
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
    icases Hdec with ⟨%l', %v, %st, %Hj, Hl, Hpost⟩
    obtain ⟨hptr, hpu, hcu, hdec⟩ := Hj
    have hll : l' = l := by
      simp only [interface.mkOk] at hptr
      exact (go.IntoValInj.intoVal_inj (by simpa using hptr)).symm
    subst hll
    obtain ⟨hval, hrun, herr⟩ := membership.memDecodeT_some hdec
    have hns : membership.memNoStuck (membership.memberM0 v) bs := fun _ => by rw [hrun]; rfl
    ihave %Hlen := ownSlice_len $$ Hd
    have hl63 : bs.length < 2 ^ 63 := by
      have := Hlen.1; have := Hlen.2
      have : sint.nat data.len < 2 ^ 63 := by word
      omega
    wp_apply (wp_method l' data dq bs l' v hpu hcu hns) $$ [$Hpkg $Hd $Hl] as %err ⟨Hd, Hres⟩
    icases Hres with (⟨%Hbad, -⟩ | ⟨-, %st', %Hst, Hres⟩)
    · exact absurd hval Hbad.1
    obtain ⟨hst', herr'⟩ := Hst
    rw [hrun, Option.some.injEq] at hst'
    subst hst'
    iapply Hk $$ Hd
    ileft
    isplitr
    · ipureintro; exact membership.jsonValid_of_memValid bs hval hl63
    iexists true
    isplitr
    · ipureintro; exact ⟨fun _ => rfl, fun _ => herr'.mpr herr⟩
    iapply Hpost $$ Hres

open go_etcd_io.etcd.server.v3.etcdserver.api in
theorem encoding.json.UnmarshalMemberPtrPtr.wp_proof
    (wp_Unmarshal : _root_.Perennial.encoding.json.Unmarshal.spec (GF := GF) (hG := hG))
    (wp_method : membership.Member.JSONModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_scan : membership.Member.JSONModelScan.spec (GF := GF) (hG := hG)) :
    encoding.json.UnmarshalMemberPtrPtr.spec (GF := GF) (hG := hG) := by
  intro sl dq bs q l v st hpu hcu hdec hnull
  obtain ⟨hval, -, -⟩ := membership.memDecodeT_some hdec
  wp_start_folded as ⟨Hsl, Hq, Hl⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  ihave %Hlen := ownSlice_len $$ Hsl
  have hl63 : bs.length < 2 ^ 63 := by
    have := Hlen.1; have := Hlen.2
    have : sint.nat sl.len < 2 ^ 63 := by word
    omega
  have hvalid := membership.jsonValid_of_memValid bs hval hl63
  have hT : go.typeSetContains (go.GoType.PointerType membership.Member.ty)
      _root_.Perennial.encoding.json.modelElem.ty = true := by go_type_set
  have hid : go.identByName (go.GoType.PointerType membership.Member.ty) = true := by
    simp [go.identByName, membership.Member.ty]
  ihave Hok := membership.member_elemOk wp_method wp_scan $$ Hpkg
  wp_apply (wp_Unmarshal.2.1 membership.memberJ JsonScan.scanF (V := membership.Member)
      (T := membership.Member.ty) q l sl dq bs
      (fun p ok => iprop(⌜p = l ∧ ok = true⌝ ∗ membership.memDecPostT l st)) hT hid
      _root_.Perennial.encoding.json.scanNonSpace_scanF)
    $$ [Hsl Hq Hl Hok] as %err ⟨Hsl, Hret⟩
  · iframe
    unfold _root_.Perennial.encoding.json.ptrDec
    simp only [Hlnn, ↓reduceIte]
    unfold membership.memberJ; dsimp only
    isplitl [Hok]
    · iexact Hok
    iexists l, v, st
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
