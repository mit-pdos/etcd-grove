/-
Proof of `Spec/encoding/json/UnmarshalMembers.lean` (#85 imb leg, h18, 2026-12-04): `json.Unmarshal` into a nil
`*[]*membership.Member` is the encoding/json model's slice route (`Perennial.encoding.json.Unmarshal.spec`, third
conjunct), each element decoded by `*Member`'s generated `JSONModelUnmarshal` under the TOTAL contract `memberJT`
(any bytes that do not get the decoder stuck, `memNoStuck`, which `membersElemsOk` gives at every non-`null`
element; `UnmarshalMemberPtrPtr`'s `memberJ` covers only bytes that decode without error). A decoded element is an
owned member (`memberAt_of_decPostT`); a nil one comes from a `null` element (`elemRet`), which is a `null` element
in `membersNullElem`'s lexical sense (`membersNullElem_of_arrElems`).
Lean-first.
-/
module

public import Spec.encoding.json.UnmarshalMembers
public import Spec.encoding.json.Codec.Unmarshal
public import Proof.encoding.json.ElemsScan
public import Proof.encoding.json.SliceLoop
public import Proof.encoding.json.MemberValid
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.MembersNull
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
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [json_sem : encoding.json.Assumptions]
variable [mem_sem : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option warn.classDefReducibility false in
open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- **The total codec contract of decoding into a `*Member`**: a `*Member` `l` holding a `Member` with nil URL
slices, bytes that do not get the generated decoder stuck (`memNoStuck`); the outcome `Ψ ok` once `*l` holds the
state `st` the decoder leaves (`ok`: no error recorded). Invalid bytes leave the deposit as it was. -/
def membership.memberJT : models_lab.jsoncodec.JsonCodec GF :=
  { enc := fun _ _ => iprop(False)
    dec := fun bs ptr Ψ => iprop(∃ (l : Loc) (v : membership.Member),
      ⌜ptr = interface.mkOk (go.GoType.PointerType membership.Member.ty) #l ∧
        v.RaftAttributes'.PeerURLs' = slice.nil ∧ v.Attributes'.ClientURLs' = slice.nil ∧
        membership.memNoStuck (membership.memberM0 v) bs⌝ ∗
      l ↦ v ∗ (∀ st : membership.MemSt, ⌜membership.memRunT (membership.memberM0 v) bs = some st⌝ -∗
        membership.memDecPostT l st -∗ Ψ (!st.err))) }

open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- `*Member`'s generated methods meet `memberJT` at every `*Member`. -/
theorem membership.member_elemOkT
    (wp_method : membership.Member.JSONModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_scan : membership.Member.JSONModelScan.spec (GF := GF) (hG := hG)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ⊢
      _root_.Perennial.encoding.json.elemOk (GF := GF) membership.memberJT JsonScan.scanF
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
    unfold membership.memberJT; dsimp only
    icases Hdec with ⟨%l', %v, %Hj, Hl, Hpost⟩
    obtain ⟨hptr, hpu, hcu, hns⟩ := Hj
    have hll : l' = l := by
      simp only [interface.mkOk] at hptr
      exact (go.IntoValInj.intoVal_inj (by simpa using hptr)).symm
    subst hll
    ihave %Hlen := ownSlice_len $$ Hd
    have hl63 : bs.length < 2 ^ 63 := by
      have := Hlen.1; have := Hlen.2
      have : sint.nat data.len < 2 ^ 63 := by word
      omega
    wp_apply (wp_method l' data dq bs l' v hpu hcu hns) $$ [$Hpkg $Hd $Hl] as %err ⟨Hd, Hres⟩
    icases Hres with (⟨%Hbad, Hl⟩ | ⟨%Hval, %st, %Hst, Hres⟩)
    · iapply Hk $$ Hd
      iright
      isplitr
      · ipureintro
        exact ⟨fun hv => Hbad.1 (membership.memValid_of_jsonValid bs hv hl63), Hbad.2⟩
      iexists l', v
      isplitr
      · ipureintro; exact ⟨hptr, hpu, hcu, hns⟩
      iframe
    · obtain ⟨hst, herr⟩ := Hst
      iapply Hk $$ Hd
      ileft
      isplitr
      · ipureintro; exact membership.jsonValid_of_memValid bs Hval hl63
      iexists (!st.err)
      isplitr
      · ipureintro
        rw [herr]
        cases st.err <;> simp
      iapply Hpost $$ %st %hst Hres

open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- **A decoded `*Member` is an owned member** (its client URLs made read-only), whatever its URL lists' nil-ness. -/
theorem membership.memberAt_of_decPostT (l : Loc) (st : membership.MemSt) :
    membership.memDecPostT (GF := GF) l st ⊢ |==> ∃ mm : apply.MemberM, membership.memberAt l 1 mm := by
  iintro H
  iunfold membership.memDecPostT at H
  icases H with ⟨%v', Hl, Hpu, Hcu, %Hv⟩
  obtain ⟨hid, hil, hnm, -, -⟩ := Hv
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  iStructNamed Hl
  ihave %Hra := typedPointsto_not_null _ _ _ $$ RaftAttributes
  ihave %Hat := typedPointsto_not_null _ _ _ $$ Attributes
  iStructNamed RaftAttributes
  iStructNamed Attributes
  ihave H := membership.memberAt_of_owned l 1
    { st.m with peerNil := decide (v'.RaftAttributes'.PeerURLs' = slice.nil) }
    v'.RaftAttributes'.PeerURLs' v'.Attributes'.ClientURLs' Hnn (by simp) Hra Hat $$ [-]
  · simp only
    rw [← hid, ← hil, ← hnm]
    iframe
  imod H
  imodintro
  iexists _
  iexact H

/-- What the slice route's element outcome is here: the `*Member` holds some decoder state. -/
def membership.memRet (_e : List w8) (l : Loc) (_ok : Bool) : IProp GF :=
  iprop(∃ st : membership.MemSt, membership.memDecPostT l st)

/-- **The elements' outcomes as `UnmarshalMembers.spec` states them**: each slot nil (from a `null` element) or an
owned member. -/
theorem membership.elemRets_members : ∀ (es : List (List w8)) (los : List (Loc × Bool)),
    ([∗list] e;lo ∈ es;los, encoding.json.elemRet (GF := GF) membership.memRet e lo) ⊢
      |==> ∃ mms : List apply.MemberM,
        ⌜null ∈ los.map Prod.fst → ∃ e ∈ es, encoding.json.isNullB e = true⌝ ∗
        [∗list] l;mm ∈ los.map Prod.fst; mms, iprop(⌜l = null⌝ ∨ membership.memberAt (GF := GF) l 1 mm)
  | [], [] => by
    iintro -
    imodintro
    iexists []
    isplitr
    · ipureintro; simp
    · simp only [List.map_nil]
      iapply BigSepL2.bigSepL2_nil.2
      itrivial
  | [], _ :: _ => BigSepL2.bigSepL2_nil_inv_left.trans (pure_elim' fun h => by cases h)
  | _ :: _, [] => BigSepL2.bigSepL2_nil_inv_right.trans (pure_elim' fun h => by cases h)
  | e :: es, lo :: los => by
    iintro ⟨Hh, Ht⟩
    imod (membership.elemRets_members es los) $$ Ht with ⟨%mms, %Hn, Hm⟩
    unfold encoding.json.elemRet
    by_cases hn : encoding.json.isNullB e = true
    · simp only [hn, ↓reduceIte]
      icases Hh with %Hlo
      imodintro
      iexists (membership.memberM0 (zero_val go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member)) :: mms
      isplitr
      · ipureintro; intro _; exact ⟨e, List.mem_cons_self, hn⟩
      simp only [List.map_cons]
      iapply BigSepL2.bigSepL2_cons.2
      isplitr
      · ileft; ipureintro; exact Hlo.1
      · iexact Hm
    · simp only [hn, Bool.false_eq_true, ↓reduceIte]
      unfold membership.memRet
      icases Hh with ⟨%st, Hh⟩
      imod membership.memberAt_of_decPostT $$ Hh with ⟨%mm, Hh⟩
      ihave %Hnn : ⌜lo.1 ≠ null⌝ $$ [Hh]
      · unfold membership.memberAt
        icases Hh with ⟨%Hnn, -⟩
        ipureintro; exact Hnn
      imodintro
      iexists mm :: mms
      isplitr
      · ipureintro
        intro hmem
        simp only [List.map_cons, List.mem_cons] at hmem
        rcases hmem with h | h
        · exact absurd h.symm Hnn
        · obtain ⟨e', he', hn'⟩ := Hn h
          exact ⟨e', List.mem_cons_of_mem _ he', hn'⟩
      simp only [List.map_cons]
      iapply BigSepL2.bigSepL2_cons.2
      isplitl [Hh]
      · iright; iexact Hh
      · iexact Hm

open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- **The deposits for the elements**: at each non-`null` element, the fresh zero `Member` decodes without getting
stuck (`membersElemsOk`). -/
theorem membership.memberDecs (bs : List w8) (hok : membersElemsOk bs) :
    ⊢ encoding.json.elemDecs (GF := GF) (V := membership.Member) membership.memberJT membership.Member.ty
      ((encoding.json.arrElems bs).getD []) membership.memRet := by
  unfold encoding.json.elemDecs
  apply BigSepL.bigSepL_intro
  intro k e hk
  have hmem : ∀ es, encoding.json.arrElems bs = some es → e ∈ es := by
    intro es hes
    rw [hes] at hk
    exact List.mem_of_getElem? hk
  unfold encoding.json.elemDec
  by_cases hn : encoding.json.isNullB e = true
  · simp only [hn, ↓reduceIte]
    exact .rfl
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]
    have hns : membership.memNoStuck
        (membership.memberM0 (zero_val membership.Member)) e := by
      cases hes : encoding.json.arrElems bs with
      | none => rw [hes] at hk; simp at hk
      | some es => exact hok es hes e (hmem es hes) (by simpa using hn)
    unfold encoding.json.ptrDec
    simp only [↓reduceIte]
    iintro - %p Hp
    unfold membership.memberJT; dsimp only
    iexists p, zero_val membership.Member
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, hns⟩
    iframe
    iintro %st %_ Hpost
    unfold membership.memRet
    iexists st
    iexact Hpost

open go_etcd_io.etcd.server.v3.etcdserver.api in
theorem encoding.json.UnmarshalMembers.wp_proof
    (wp_Unmarshal : _root_.Perennial.encoding.json.Unmarshal.spec (GF := GF) (hG := hG))
    (wp_method : membership.Member.JSONModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_scan : membership.Member.JSONModelScan.spec (GF := GF) (hG := hG)) :
    encoding.json.UnmarshalMembers.spec (GF := GF) (hG := hG) := by
  intro sl bs dq q hok
  wp_start_folded as ⟨Hsl, Hq⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  have hT : go.typeSetContains (go.GoType.PointerType membership.Member.ty)
      _root_.Perennial.encoding.json.modelElem.ty = true := by go_type_set
  have hid : go.identByName (go.GoType.PointerType membership.Member.ty) = true := by
    simp [go.identByName, membership.Member.ty]
  iapply wp_fupd
  ihave Hok := membership.member_elemOkT wp_method wp_scan $$ Hpkg
  ihave Hdecs := membership.memberDecs (GF := GF) bs hok
  wp_apply (wp_Unmarshal.2.2 membership.memberJT (V := membership.Member) (T := membership.Member.ty)
      q sl dq bs membership.memRet hT hid) $$ [Hsl Hq] as %err ⟨Hsl, Hret⟩
  · iframe
    isplitr
    · iexact Hok
    · iexact Hdecs
  unfold _root_.Perennial.encoding.json.sliceUnmarshalRet
  by_cases hv : models_lab.jsoncodec.jsonValid JsonScan.scanF bs
  case neg =>
    simp only [hv, ↓reduceIte]
    icases Hret with ⟨%herr, Hq, -⟩
    imodintro
    iapply HΦ
    iframe Hsl
    ileft
    isplitr
    · ipureintro; exact herr
    iexists _
    iexact Hq
  simp only [hv, ↓reduceIte]
  have hv0 : (JsonScan.scanL bs true).1 = 0 := _root_.Perennial.encoding.json.scanF_done hv.1
  unfold _root_.Perennial.encoding.json.sliceRet
  cases hes : _root_.Perennial.encoding.json.arrElems bs with
  | none =>
    simp only []
    by_cases hn : _root_.Perennial.encoding.json.isNullB bs = true
    · simp only [hn, ↓reduceIte]
      icases Hret with ⟨%herr, Hq⟩
      imodintro
      iapply HΦ
      iframe Hsl
      iright
      isplitr
      · ipureintro; exact herr
      iexists slice.nil, [], []
      iframe Hq
      isplitl []
      · iapply ownSlice_nil (V := Loc) (GF := GF) (DFrac.own 1)
      isplitr
      · ipureintro; simp
      iapply BigSepL2.bigSepL2_nil.2
      itrivial
    · simp only [hn, Bool.false_eq_true, ↓reduceIte]
      icases Hret with ⟨%herr, Hq⟩
      imodintro
      iapply HΦ
      iframe Hsl
      ileft
      isplitr
      · ipureintro; exact herr
      iexists _
      iexact Hq
  | some es =>
    simp only []
    icases Hret with ⟨%s, %los, Hq, Hs, -, %Herr, Hels⟩
    by_cases hall : ∀ lo ∈ los, lo.2 = true
    · have herr : err = interface.nil := Herr.2 hall
      imod membership.elemRets_members es los $$ Hels with ⟨%mms, %Hn, Hm⟩
      imodintro
      iapply HΦ
      iframe Hsl
      iright
      isplitr
      · ipureintro; exact herr
      iexists s, los.map Prod.fst, mms
      iframe
      ipureintro
      intro hmem
      obtain ⟨e, he, hne⟩ := Hn hmem
      exact membersNullElem_of_arrElems bs hv0 hes he hne
    · have herr : err ≠ interface.nil := fun h => hall (Herr.1 h)
      imodintro
      iapply HΦ
      iframe Hsl
      ileft
      isplitr
      · ipureintro; exact herr
      iexists _
      iexact Hq

end proof

end EtcdGrove
end Perennial
