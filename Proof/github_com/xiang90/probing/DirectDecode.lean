/-
Decode into the Health allocated by the probe worker. The decoder
keeps ownership of the destination and returns a printable error or nil.
-/
module

public import Proof.encoding.json.DirectDecode
public import Proof.github_com.xiang90.probing.ProbeDecoder
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.JsonDecHashKV
public import Proof.encoding.json.ObjWalk
public import Proof.encoding.json.SliceLoop
public import Net.Proof.models_lab.jsoncodec.StrEnd
public import Net.Proof.models_lab.jsoncodec.DecPureSpecs
public import Net.Proof.models_lab.jsoncodec.DecBase
public import Net.Proof.models_lab.jsoncodec.Linked
public import Perennial.Proof.time.Link
public import Proof.errors.ErrStr

@[expose] public section

noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.xiang90.probing models_lab.jsoncodec

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [github_com.xiang90.probing.Assumptions]

set_option goose.wp.extras true

def probing.errSlot (e : Loc) : IProp GF :=
  iprop(∃ v : GoInterface, e ↦ v ∗ http.errStrOk v)

def probing.fields (p : Loc) : IProp GF :=
  iprop((∃ ok : Bool, structFieldRef Health go!"OK" p ↦ ok) ∗
  (∃ now : time.Time, structFieldRef Health go!"Now" p ↦ now))

abbrev probing.setSpec : Prop :=
  ∀ e : Loc, {{ probing.errSlot (GF := GF) e }}
    (App (Val (@! jsonSetErr)) (Val #e))
  {{ RET #(); probing.errSlot e }}

abbrev probing.userSpec : Prop :=
  ∀ (e : Loc) (v : GoInterface), {{ (probing.errSlot e ∗ http.errStrOk v : IProp GF) }}
    (App (App (Val (@! jsonUserErr)) (Val #e)) (Val #v))
  {{ RET #(); probing.errSlot e }}

abbrev probing.nowSpec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (i : w64) (p e : Loc) (j k : Nat) (c : w8),
  dAt bs (uint.nat i) = some (j, c) → dEnd bs j = some k →
  {{ (isPkgInit (PROP := IProp GF) pkg_id.time ∗ b ↦* bs ∗
      (∃ now : time.Time, p ↦ now) ∗ probing.errSlot e : IProp GF) }}
    (App (App (App (App (Val (@! jdec_p0_time_Time)) (Val #b)) (Val #i)) (Val #p)) (Val #e))
  {{ RET #(W64 (k : Int)); b ↦* bs ∗ (∃ now : time.Time, p ↦ now) ∗ probing.errSlot e }}

abbrev probing.memberSpec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (i : w64) (key : GoString) (p e : Loc) (j k : Nat) (c : w8),
  dAt bs (uint.nat i) = some (j, c) → dEnd bs j = some k →
  {{ (isPkgInit (PROP := IProp GF) pkg_id.strings ∗ isPkgInit (PROP := IProp GF) pkg_id.time ∗
      b ↦* bs ∗ probing.fields p ∗ probing.errSlot e : IProp GF) }}
    (App (App (App (App (App (Val (@! jdecMember_Health)) (Val #b)) (Val #i))
      (Val #key)) (Val #p)) (Val #e))
  {{ RET #(W64 (k : Int)); b ↦* bs ∗ probing.fields p ∗ probing.errSlot e }}

set_option linter.iris.dupNamespace false in
/-- A type mismatch leaves an error whose Msg can always be read. -/
theorem probing.Error.Error.wp_proof (x : Loc) (e : models_lab.jsoncodec.Error) :
    x ↦ e ⊢ |==> (http.errStrOk (GF := GF)
      (interface.mkOk (go.GoType.PointerType models_lab.jsoncodec.Error.ty) #x)) := by
  have h := fun m => go.method_set_is (t := go.GoType.PointerType models_lab.jsoncodec.Error.ty) m
  have hAs := h go!"As"; have hU := h go!"Unwrap"; have hIs := h go!"Is"
  have hF := h go!"Format"; have hE := h go!"Error"
  simp only [go.methodSetLookup_cons, go.methodSetLookup_nil, gooseReduceIteDecide] at hAs hU hIs hF hE
  iintro He
  iStructNamed He
  ipersist Msg
  imodintro
  iunfold http.errStrOk
  iright
  iexists ⟨go.GoType.PointerType models_lab.jsoncodec.Error.ty, #x⟩
  isplitr
  · ipureintro; rfl
  isplitr
  · iintro !> %Φ HΦ
    wp_method_call
    wp_call
    wp_auto
    iapply HΦ
  isplitl
  rotate_left
  · ipureintro; exact ⟨hF, hE⟩
  iunfold http.errTreeOk
  iintro !> %target %Ht
  iexists (· = interface.mkOk (go.GoType.PointerType models_lab.jsoncodec.Error.ty) #x),
    (fun _ => False)
  isplitr
  · ipureintro
    exact ⟨rfl, _root_.Perennial.errors.treeTyped_pointer _ _ ⟨_, _, rfl, rfl⟩⟩
  iapply _root_.Perennial.errors.errorIsTree_leaf
    ⟨go.GoType.PointerType models_lab.jsoncodec.Error.ty, #x⟩ _ _
    (by simp [_root_.Perennial.errors.isLeafError, hAs, hU]) (by simp [hIs])

theorem probing.setError : probing.setSpec (hG := hG) := by
  intro e
  wp_start as He
  iunfold probing.errSlot at He
  icases He with ⟨%ev, He, Hok⟩
  wp_auto
  cases ev with
  | nil =>
    wp_auto
    wp_alloc x as Hx
    imod probing.Error.Error.wp_proof x _ $$ Hx with Hnew
    wp_auto
    iapply HΦ
    iunfold probing.errSlot
    iexists (interface.mkOk (go.GoType.PointerType models_lab.jsoncodec.Error.ty) #x)
    iframe He Hnew
  | ok i =>
    wp_auto
    iapply HΦ
    iunfold probing.errSlot
    iexists GoInterface.ok i
    iframe He Hok

theorem probing.userError : probing.userSpec (hG := hG) := by
  intro e v
  wp_start as ⟨He, Hv⟩
  iunfold probing.errSlot at He
  icases He with ⟨%ev, He, Hok⟩
  wp_auto
  cases ev with
  | nil =>
    wp_auto
    iapply HΦ
    iunfold probing.errSlot
    iexists v
    iframe He Hv
  | ok i =>
    wp_auto
    iapply HΦ
    iunfold probing.errSlot
    iexists GoInterface.ok i
    iframe He Hok

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
open JsonScan in
/-- The next member starts after the encoded string, even when unquoting
changes the number of bytes in the text passed to time. -/
theorem probing.stringEnd {bs : List w8} {j k : Nat}
    (hc : bs[j]? = some (W8 34)) (he : dEnd bs j = some k) :
    unqEnd bs (j+1) + 1 = k := by
  obtain ⟨-, hd, hk⟩ := dEnd_some he
  have hg : goL (bs.drop j) j [] 0 false true = (0, k) := by
    rw [goL_idx_at, ← scanL, hd, Nat.add_comm, ← hk]
  rw [w8_34] at hc
  rw [drop_cons_of bs j _ hc, goL_scalar (c := 34#8) (hs := by decide) (hc1 := by decide) (hc2 := by decide) (hc3 := by decide)] at hg
  simp only [scalarL, ite_true] at hg
  split at hg
  · rename_i hn
    exact absurd (congrArg Prod.fst hg) hn
  · rename_i hn
    have hj := lt_of_getElem? hc
    rw [unqEnd_strL bs (j+1) (by omega) (by simpa using hn)]
    exact congrArg Prod.snd hg

/-- The only external method used by the field decoders. It receives
a fresh time and the unquoted bytes. Only a successful parse replaces
the destination, which a previous occurrence of Now may have set. -/
abbrev probing.timeSpec : Prop :=
  ∀ (p : Loc) (s : GoSlice) (bs : List w8),
  {{ (isPkgInit (PROP := IProp GF) pkg_id.time ∗ p ↦ zero_val time.Time ∗ s ↦* bs : IProp GF) }}
    (App (Val (p @!! go.GoType.PointerType time.Time.ty @!! go!"UnmarshalText")) (Val #s))
  {{ (err : GoInterface) (t : time.Time), RET #err; p ↦ t ∗ http.errStrOk err }}

theorem probing.decodeNow
    (ht : probing.timeSpec (hG := hG)) (hu : probing.userSpec (hG := hG))
    (hs : probing.setSpec (hG := hG)) : probing.nowSpec (hG := hG) := by
  intro b bs i p e j k c ha he
  obtain ⟨hi, rfl, hc, -⟩ := dAt_some ha
  obtain ⟨-, hscan, hk⟩ := dEnd_some he
  have hstr := models_lab.jsoncodec.String.wp (hG := hG) b (DFrac.own 1) bs i c hi hc (fun _ => hscan)
  wp_start as ⟨Hb, ⟨%old, Hp⟩, He⟩
  wp_auto
  by_cases hq : c = W8 34
  · rw [ite_eq_left hq, probing.stringEnd (hq ▸ hc) he] at hstr
    wp_apply hstr $$ Hb as Hb
    wp_apply wp_string_to_bytes as %s ⟨Hs, -⟩
    wp_apply (ht t_ptr s _) $$ [$Hpkg $t $Hs] as %err %now ⟨Ht, Herr⟩
    cases err with
    | nil =>
      wp_auto
      iapply HΦ; iframe Hb He; iexists now; iexact Hp
    | ok ei =>
      wp_auto
      wp_apply (hu e (.ok ei)) $$ [$He $Herr] as He
      iapply HΦ; iframe Hb He; iexists old; iexact Hp
  · rw [ite_eq_right hq, ← hk] at hstr
    by_cases hn : c = W8 110
    · rw [ite_eq_left hn] at hstr
      wp_apply hstr $$ Hb as Hb
      iapply HΦ; iframe Hb He; iexists old; iexact Hp
    rw [ite_eq_right hn] at hstr
    wp_apply hstr $$ Hb as Hb
    wp_apply (hs e) $$ He as He
    iapply HΦ; iframe Hb He; iexists old; iexact Hp

-- The exact and case-insensitive tests each dispatch to the same two field blocks.
set_option hygiene false in
local macro "health_ok" : tactic => `(tactic| (
  obtain ⟨hi, rfl, hc, -⟩ := dAt_some ha
  obtain ⟨-, hscan, rfl⟩ := dEnd_some he
  icases Hok with ⟨%ok, Hok⟩
  wp_apply (models_lab.jsoncodec.Bool.wp b _ bs i c hi hc hscan) $$ Hb as Hb
  wp_if_destruct
  · iapply HΦ
    iframe
  wp_if_destruct
  · wp_apply (hs e) $$ He as He
    iapply HΦ
    iframe
  iapply HΦ
  iframe))

set_option hygiene false in
local macro "health_now" : tactic => `(tactic| (
  wp_apply (ht b bs i (structFieldRef Health go!"Now" p) e j k c ha he)
    $$ [Hb Hnow He] as ⟨Hb, Hnow, He⟩
  · iframe
  iapply HΦ
  iframe))

theorem probing.decodeMember (hs : probing.setSpec (hG := hG))
    (ht : probing.nowSpec (hG := hG)) : probing.memberSpec (hG := hG) := by
  intro b bs i key p e j k c ha he
  unfold probing.fields
  wp_start as ⟨Hb, ⟨Hok, Hnow⟩, He⟩
  wp_auto
  wp_if_destruct
  · health_ok
  wp_if_destruct
  · health_now
  wp_apply (FoldEq.wp key go!"OK") as %r₁ %_
  cases r₁ with
  | true => wp_auto; health_ok
  | false =>
  wp_auto
  wp_apply (FoldEq.wp key go!"Now") as %r₂ %_
  cases r₂ with
  | true => wp_auto; health_now
  | false =>
  wp_auto
  obtain ⟨hi, rfl, -, hlt⟩ := dAt_some ha
  ihave %Hlen := ownSlice_len $$ Hb
  have hl63 := len_lt b bs Hlen
  wp_apply (SkipSpace.wp b _ bs i hi) $$ Hb as Hb
  wp_apply (wp_dEnd ValueEnd.wp b _ bs (W64 (JsonScan.skipEnd bs (uint.nat i) : Int)) k
    (by rw [show uint.nat (W64 (JsonScan.skipEnd bs (uint.nat i) : Int)) =
      JsonScan.skipEnd bs (uint.nat i) by word]; exact he)) $$ Hb as Hb
  iapply HΦ
  iframe

/-- No second pure decoder is needed. At each iteration the scanner is at
an object key. The next field owns the full current value of its receiver,
including any updates left by earlier occurrences of that key. -/
theorem probing.decodeObject (hs : probing.setSpec (hG := hG))
    (hm : probing.memberSpec (hG := hG)) (b : GoSlice) (bs : List w8) (p e : Loc)
    (hv : validL bs) :
  {{ (isPkgInit (PROP := IProp GF) pkg_id.strings ∗ isPkgInit (PROP := IProp GF) pkg_id.time ∗
      b ↦* bs ∗ probing.fields p ∗ probing.errSlot e : IProp GF) }}
    (App (App (App (App (Val (@! jdec_Health)) (Val #b)) (Val #(W64 0))) (Val #p)) (Val #e))
  {{ (n : w64), RET #n; b ↦* bs ∗ probing.fields p ∗ probing.errSlot e }} := by
  wp_start as ⟨Hb, Hown, He⟩
  ihave %Hlen := ownSlice_len $$ Hb
  have hl63 := len_lt b bs Hlen
  have hdone := encoding.json.scanF_done hv.1
  obtain ⟨j, c, ha, he⟩ := top_at bs hdone
  have hj := (dAt_some ha).2.2.2
  have hjw : uint.nat (W64 (j : Int)) = j := by word
  wp_auto
  wp_apply (wp_dAt At.wp b (DFrac.own 1) bs (W64 0) j c (by simpa using ha)) $$ Hb as Hb
  try wp_auto
  by_cases hn : c = W8 110
  · subst hn
    try wp_auto
    iapply HΦ
    iframe
  rw [decide_eq_false hn]
  try wp_auto
  wp_if_destruct
  · try wp_auto
    obtain ⟨em, k0, hem, hkey⟩ := top_obj bs hdone j ha
    wp_apply (wp_dEmpty Empty.wp b (DFrac.own 1) bs (W64 (j : Int)) em k0
        (by rw [hjw]; exact hem)) $$ Hb as Hb
    cases em with
    | true =>
      try wp_auto
      iapply HΦ
      iframe
    | false =>
      try wp_auto
      have hk := (hkey rfl).1
      ihave HI : (∃ (kw : w64) (firstKey : Bool),
          "k" ∷ k_ptr ↦ kw ∗ "Hown" ∷ probing.fields p ∗ "He" ∷ probing.errSlot e ∗
          "%Hinv" ∷ ⌜objKeyOk bs (uint.nat kw) firstKey⌝ : IProp GF)
          $$ [k Hown He]
      · iexists W64 (k0 : Int), true
        iframe
        ipureintro
        rw [show uint.nat (W64 (k0 : Int)) = k0 by word]
        exact hkey rfl
      wp_for HI
      obtain ⟨key, k1, hmem, -, hval⟩ :=
        obj_key (fun bs j hj h => unqEnd_strL bs j hj h) bs _ _ Hinv
      obtain ⟨j1, c1, k2, hat, hend, -, hafter⟩ := obj_val bs k1 hval
      obtain ⟨more, k3, hnext, -, hk3, hmore⟩ := obj_next bs k2 hafter
      have hk1 := (dAt_some hat).1
      have hk2 := (dNext_some hnext).choose_spec.1
      have hk1w : uint.nat (W64 (k1 : Int)) = k1 := by word
      have hk2w : uint.nat (W64 (k2 : Int)) = k2 := by word
      have hk3w : uint.nat (W64 (k3 : Int)) = k3 := by word
      wp_apply (wp_dMem Member.wp b (DFrac.own 1) bs kw key k1 hmem) $$ Hb as Hb
      try wp_auto
      wp_apply (hm b bs (W64 (k1 : Int)) key p e j1 k2 c1
          (by rw [hk1w]; exact hat) hend) $$ [$Hb $Hown $He] as ⟨Hb, Hown, He⟩
      · iexact Hpkg2
      try wp_auto
      wp_apply (wp_dNext Next.wp b (DFrac.own 1) bs (W64 (k2 : Int)) more k3
          (by rw [hk2w]; exact hnext)) $$ Hb as Hb
      cases more with
      | false =>
        try wp_auto
        wp_for_post
        iapply HΦ
        iframe
      | true =>
        try wp_auto
        wp_for_post
        iframe
        iexists W64 (k3 : Int), false
        iframe
        ipureintro
        rw [hk3w]
        exact hmore rfl
  · try wp_auto
    wp_apply (hs e) $$ He as He
    try wp_auto
    wp_apply (wp_dEnd ValueEnd.wp b (DFrac.own 1) bs (W64 (j : Int)) _ (by rw [hjw]; exact he))
      $$ Hb as Hb
    try wp_auto
    iapply HΦ
    iframe

/-- The generated method needs the imports of probing, including strings
for case-insensitive matching and time for the Now field. -/
theorem probing.unmarshalHealth (ht : probing.timeSpec (hG := hG))
    (hh : Loc) (b : GoSlice) (bs : List w8) (hv : jsonValid JsonScan.scanF bs) :
    ⊢ {{ (isPkgInit (PROP := IProp GF) pkg_id.strings ∗ isPkgInit (PROP := IProp GF) pkg_id.time ∗
          hh ↦ zero_val Health) ∗ b ↦* bs }}
      (App (App (Val (hh @!! go.GoType.PointerType Health.ty @!! go!"JSONModelUnmarshal"))
        (Val #b)) (Val #(interface.mkOk (go.PointerType Health.ty) #hh)))
    {{ (err : GoInterface), RET #err; http.errStrOk (GF := GF) err ∗ ∃ h : Health, hh ↦ h }} := by
  wp_start as ⟨⟨#Hstr, #Htime, Hp⟩, Hd⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hp
  ihave %Hlen := ownSlice_len $$ Hd
  have hvalid := (etcdserverpb.validL_iff_jsonValid bs (len_lt b bs Hlen)).mpr hv
  wp_auto
  wp_apply (Valid.wp b (DFrac.own 1) bs) $$ Hd as Hd
  erw [decide_eq_true hvalid]
  try wp_auto
  iStructNamed Hp
  wp_if_destruct
  · exact absurd rfl Hnn
  try wp_auto
  have hm := probing.decodeMember probing.setError (probing.decodeNow ht probing.userError probing.setError)
  wp_apply (probing.decodeObject probing.setError hm b bs hh err_ptr hvalid)
    $$ [$Hstr $Htime $Hd OK Now err] as %n ⟨Hd, Hfields, He⟩
  · iunfold probing.fields
    iunfold probing.errSlot
    iframe
    iapply http.errStrOk_nil
  iunfold probing.errSlot at He
  icases He with ⟨%ev, He, Herr⟩
  iunfold probing.fields at Hfields
  icases Hfields with ⟨⟨%ok, Hok⟩, ⟨%now, Hnow⟩⟩
  try wp_auto
  iapply HΦ
  iframe Herr
  iexists Health.mk ok now
  iapply typedPointsto_combine _ _ _ Hnn
  simp only [TypedPointsto.typedPointstoDef]
  iframe


end Perennial.EtcdGrove

namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.xiang90.probing encoding.json

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [github_com.xiang90.probing.Assumptions]

theorem probing.scanHealth (jr : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8) (eof : Bool) :
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (App (Val (jr @!! go.GoType.PointerType Health.ty @!! go!"JSONModelScan"))
      (Val #b)) (Val #eof))
  {{ RET (PairV #(JsonScan.scanF bs eof).1 #(JsonScan.scanF bs eof).2); b ↦*{dq} bs }} := by
  unfold JsonScan.scanF
  wp_start as Hb
  wp_auto
  wp_apply (models_lab.jsoncodec.Scan.wp b dq bs eof) $$ Hb as Hb
  iapply HΦ $$ Hb

theorem probing.nilHealthScan :
    ⊢ models_lab.jsoncodec.scanOk (GF := GF) JsonScan.scanF
       (methods (go.PointerType Health.ty) go!"JSONModelScan" #(null : Loc)) := by
  iunfold models_lab.jsoncodec.scanOk
  isplitr
  · ipureintro; exact models_lab.jsoncodec.scanF_end_le
  iintro !> %s %dq %bs %eof %Ψ Hs HΨ
  iapply (probing.scanHealth null s dq bs eof) $$ Hs
  iexact HΨ

variable [encoding.json.Assumptions]

variable [HasExt reflectExt]

theorem probing.decodeHealth (rd : GoInterfaceOk) (S : Bool → IProp GF)
    (hread : Decoder.fetch_reader.readSpec rd S (http.errStrOk (GF := GF)))
    (htime : probing.timeSpec (hG := hG)) (dec hh : Loc) :
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ codecDirect ∗
        dec ↦ Decoder.mk (.ok rd) slice.nil 0 0 0 .nil false ∗ S false ∗
        isPkgInit (PROP := IProp GF) pkg_id.strings ∗
        isPkgInit (PROP := IProp GF) pkg_id.time ∗ hh ↦ zero_val Health }}
      (App (Val (dec @!! go.GoType.PointerType Decoder.ty @!! go!"Decode"))
        (Val #(interface.mkOk (go.PointerType Health.ty) #hh)))
    {{ (err : GoInterface), RET #err; http.errStrOk err ∗ ∃ h : Health, hh ↦ h }} := by
  have ht : go.typeSetContains (go.PointerType Health.ty) modelElem.ty = true := by go_type_set
  have hu : go.typeSetContains (go.PointerType Health.ty) modelUnmarshaler.ty = true := by go_type_set
  have hk : (isPkgInit (PROP := IProp GF) pkg_id.strings ∗
        isPkgInit (PROP := IProp GF) pkg_id.time ∗ hh ↦ zero_val Health) ⊢ ∃ h : Health, hh ↦ h := by
    iintro ⟨-, -, H⟩; iexists (zero_val Health); iexact H
  iintro %Φ !> ⟨#Hp, #Hdir, Hd, Hr, #Hstr, #Htime, Hh⟩ HΦ
  icases probing.ioErrors $$ Hp with ⟨%xe, %xu, #He, #Hu, #Hpe, #Hpu⟩
  ihave #Hscan := probing.nilHealthScan (hG := hG)
  wp_apply directDecode Health.ty hh dec ht hu rd S _ hread _ _ hk
    probing.SyntaxError.Error.wp_proof (probing.unmarshalHealth htime hh) xe xu $$ [Hd Hr Hh] as %err Hret
  · iframe Hd Hr Hh Hdir Hscan He Hu Hpe Hpu Hstr Htime
  iapply HΦ $$ Hret

end Perennial.EtcdGrove
