/-
Check the proposed streaming JSON model with the actual first registry
initialization, a fresh reader, and the translated decoder. The same
codecDirect established during initialization is used by the lookup.
Both Health methods are generated. The time.Time.UnmarshalText
contract is an explicit premise.
-/
import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.JsonDecHashKV
import Proof.encoding.json.ObjWalk
import Proof.encoding.json.SliceLoop
import Net.Proof.models_lab.jsoncodec.StrEnd
import Net.Proof.models_lab.jsoncodec.DecPureSpecs
import Net.Proof.models_lab.jsoncodec.DecBase
import Net.Proof.models_lab.jsoncodec.Linked
import GeneratedProof.github_com.xiang90.probing
import Perennial.Proof.time.Link
import Proof.errors.ErrStr
import Proof.encoding.json.Codec.Decoder__readValue_reader
import Proof.encoding.json.Codec.Decoder__badStart_reader
import Proof.encoding.json.Codec.Decoder__fetch_conn
import Proof.encoding.json.Codec.endsInNumber
import Proof.encoding.json.Results
import Perennial.Proof.reflect.Link
import Perennial.Proof.reflect.Results
import Proof.runtime.PkgInitRes
import Proof.encoding.json.Init
import Proof.encoding.json.Registry
import Proof.runtime.PkgInitFirst

noncomputable section
namespace Perennial.encoding.json
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdGrove
set_option linter.iris.style.nameCheck false
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- A process which will never call SetCodec can freeze the spare half at
nil. Every decoder can then use the same fact, including concurrent readers. -/
def codecDirect : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.sync ∗
    (∃ γm, sync.isMutex γm (globalAddr encoding.json.codecMu) codecInv) ∗
    globalAddr encoding.json.codec ↦□ (null : Loc))

instance codecDirect_persistent : Persistent (codecDirect (GF := GF)) := by
  unfold codecDirect; infer_instance

/-- The nil fact fixes the value read under the lock. Give the entire
lock invariant back so a later reader can use the same argument. -/
theorem codecDirect_read (c : Loc) :
    codecDirect (GF := GF) ∗
      typedPointsto (globalAddr encoding.json.codec) c (DFrac.own (1 : Qp).half) ⊢
    iprop(⌜c = null⌝ ∗ codecInv (GF := GF)) := by
  unfold codecDirect codecInv
  iintro ⟨⟨-, -, #Hnil⟩, Hc⟩
  icombine Hc Hnil gives %Heq
  subst c
  isplitr
  · ipureintro; rfl
  iexists null
  iexact Hc

/-- A stronger table can tag just the import path. Both table conversions
keep the full list of pending registration rights. -/
def tagged (S : List GoString) (G : GoString → IProp GF) (p : GoString) : IProp GF :=
  if p ∈ S then iprop(G p ∗ codecDirect (GF := GF)) else G p

theorem untag (S : List GoString) (G : GoString → IProp GF)
    (L : List (GoString × IProp GF)) :
    ownInitResL (tagged S G) L ⊢ ownInitResL G L := by
  unfold ownInitResL initsOk
  iintro ⟨%σ, Hstate, #Hinit, Hres⟩
  iexists σ
  iframe Hstate Hres
  imodintro
  iapply BigSepM.bigSepM_impl $$ Hinit
  imodintro
  iintro %p %b %_ H
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial
  by_cases h : p ∈ S
  · simp only [tagged, h, ↓reduceIte]
    icases H with ⟨H, -⟩
    iexact H
  · simp only [tagged, h, ↓reduceIte]
    iexact H

theorem retag (S : List GoString) (G : GoString → IProp GF)
    (L : List (GoString × IProp GF)) :
    codecDirect (GF := GF) ∗ ownInitResL G L ⊢ ownInitResL (tagged S G) L := by
  unfold ownInitResL initsOk
  iintro ⟨#Hd, %σ, Hstate, #Hinit, Hres⟩
  iexists σ
  iframe Hstate Hres
  imodintro
  iapply BigSepM.bigSepM_impl $$ Hinit
  imodintro
  iintro %p %b %_ H
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial
  by_cases h : p ∈ S
  · simp only [tagged, h, ↓reduceIte]
    iframe H Hd
  · simp only [tagged, h, ↓reduceIte]
    iexact H

variable [package_sem : encoding.json.Assumptions]

/-- The caller must identify the first call in the initialization graph.
Ordinary repeated package initialization gives no fresh registry. -/
theorem boot_direct [HasExt reflectExt] (gA G : GoString → IProp GF)
    (hA : gA pkg_id.encoding.json ⊢ iprop(False)) (hAB : ∀ p, gA p ⊢ G p)
    (hk : GetIsPkgInitProp pkg_id.encoding.json G) :
    {{ ownInitializing gA }}
      (App (Val encoding.json.initialize') (Val #()))
    {{ RET #(); ownInitializing G ∗ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗
        codecDirect (GF := GF) }} := by
  wp_start as Hown
  iapply wp_package_init_first (gA := gA) (gB := G) (gC := G)
    (hA := hA) (hAB := hAB) (heq := hk.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  iapply wp_fupd
  wp_apply wp_GlobalAlloc (V := _) encoding.json.codec _ as Hcodec
  wp_apply wp_GlobalAlloc (V := _) encoding.json.codecMu _ as HcodecMu
  wp_apply io.wp_initialize' _ hk.2.2.2.1 $$ Hown as ⟨Hown, #Hd2⟩
  wp_apply sync.wp_initialize' _ hk.2.2.1 $$ Hown as ⟨Hown, #Hd1⟩
  wp_apply reflect.wp_initialize' _ hk.2.1 $$ Hown as ⟨Hown, #Hd0⟩
  try wp_auto
  icases (typedPointsto_half_split (globalAddr encoding.json.codec) (null : Loc) 1).1 $$ Hcodec
    with ⟨Hh1, Hh2⟩
  imod (sync.init_Mutex (GF := GF) codecInv ⊤ (globalAddr encoding.json.codecMu))
    $$ HcodecMu [Hh1] with #Hmu
  · inext
    unfold codecInv
    iexists null
    iexact Hh1
  imod (typedPointsto_dfractional (GF := GF) _ (null : Loc)).dfractional_persist _ $$ Hh2 with #Hkeep
  imodintro
  iframe Hown
  isplitr
  · unfold codecDirect
    iframe Hd1 Hmu Hkeep
  isplitr
  · ipureintro; exact isPanic_intoVal ()
  is_pkg_init_finish

#print axioms codecDirect_read
#print axioms boot_direct
/-- In the strengthened package table a repeated call also yields the
persistent nil fact. The registry mutex is allocated only on the first run. -/
theorem boot_tagged [HasExt reflectExt] (g : GoString → IProp GF)
    (L : List (GoString × IProp GF))
    (hjson : g pkg_id.encoding.json =
       iprop(isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ codecDirect (GF := GF)))
    (hio : GetIsPkgInitProp pkg_id.io g)
    (hs : GetIsPkgInitProp pkg_id.sync g)
    (hr : GetIsPkgInitProp pkg_id.reflect g) :
    {{ ownInitResL g L }}
      (App (Val encoding.json.initialize') (Val #()))
    {{ RET #(); ownInitResL g L ∗ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗
        codecDirect (GF := GF) }} := by
  wp_start as Hown
  iapply wp_package_init_resL (heq := hjson) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  iapply wp_fupd
  wp_apply wp_GlobalAlloc (V := _) encoding.json.codec _ as Hcodec
  wp_apply wp_GlobalAlloc (V := _) encoding.json.codecMu _ as HcodecMu
  wp_apply (EtcdGrove.initResL_carry _ _ _ _ (EtcdGrove.initLb_of_spec pkg_id.io _root_.Perennial.io.initialize'
      EtcdGrove.ExternalInit.io _root_.Perennial.io.wp_initialize' _ hio)) $$ Hown as ⟨Hown, #Hd3⟩
  wp_apply (EtcdGrove.initResL_carry _ _ _ _ (EtcdGrove.initLb_of_spec pkg_id.sync _root_.Perennial.sync.initialize'
      EtcdGrove.ExternalInit.sync _root_.Perennial.sync.wp_initialize' _ hs)) $$ Hown as ⟨Hown, #Hd2⟩
  wp_apply (EtcdGrove.initResL_carry _ _ _ _ (EtcdGrove.initLb_of_spec pkg_id.reflect _root_.Perennial.reflect.initialize'
      EtcdGrove.ExternalInit.reflect _root_.Perennial.reflect.wp_initialize' _ hr)) $$ Hown as ⟨Hown, #Hd1⟩
  try wp_auto
  icases (typedPointsto_half_split (globalAddr encoding.json.codec) (null : Loc) 1).1 $$ Hcodec
    with ⟨Hh1, Hh2⟩
  imod (sync.init_Mutex (GF := GF) codecInv ⊤ (globalAddr encoding.json.codecMu))
    $$ HcodecMu [Hh1] with #Hmu
  · inext
    unfold codecInv
    iexists null
    iexact Hh1
  imod (typedPointsto_dfractional (GF := GF) _ (null : Loc)).dfractional_persist _ $$ Hh2 with #Hkeep
  imodintro
  iframe Hown
  isplitr
  · ipureintro; exact isPanic_intoVal ()
  imodintro
  isplitr
  · is_pkg_init_finish
  · unfold codecDirect
    iframe Hd2 Hmu Hkeep

#print axioms boot_tagged
#print axioms retag
#print axioms untag
end Perennial.encoding.json
namespace Perennial.encoding.json
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
set_option linter.iris.style.nameCheck false
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

variable [encoding.json.Assumptions] [reflect.Assumptions] [HasExt reflectExt]

/-- The lock protects the lookup. The captured receiver is the typed nil
constructed by reflect.Zero. The scanner must work on this receiver, so
a promoted method requiring a dereference cannot satisfy the premise. -/
theorem directDecoderCodec (T : go.GoType) (p : Loc)
    (ht : go.typeSetContains (go.PointerType T) modelElem.ty = true)
    (F : List w8 → Bool → w64 × w64) :
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ codecDirect ∗
       models_lab.jsoncodec.scanOk F (methods (go.PointerType T) go!"JSONModelScan" #(null : Loc)) }}
      (App (Val (@! decoderCodec)) (Val #(interface.mkOk (go.PointerType T) #p)))
    {{ (out : Loc), RET #out; ∃ fs : GoFunc,
       structFieldRef Codec go!"Scan" out ↦□ fs ∗ models_lab.jsoncodec.scanOk F fs }} := by
  wp_start as ⟨#Hdirect, #Hscan⟩
  iunfold codecDirect at Hdirect
  icases Hdirect with ⟨#Hsync, ⟨%γ, #Hmu⟩, #Hnil⟩
  wp_auto
  wp_apply sync.Mutex.wp_Lock γ (globalAddr codecMu) codecInv $$ [Hsync Hmu] as ⟨Hown, Hinv⟩
  · iframe Hmu
  unfold codecInv
  icases Hinv with ⟨%c, Hhalf⟩
  icombine Hhalf Hnil gives %Heq
  subst c
  wp_apply sync.Mutex.wp_Unlock γ (globalAddr codecMu)
      iprop(∃ c : Loc, typedPointsto (globalAddr encoding.json.codec) c (DFrac.own (1 : Qp).half))
      $$ [Hsync Hmu Hown Hhalf]
  · iframe Hmu Hown
    iexists null; iexact Hhalf
  simp only [ht]
  wp_auto
  wp_apply reflect.wp_ValueOf.1 (t := go.PointerType T) (u := go.PointerType T) 22 1 #p
    (kindOf_pointer T) (directIfaceN_pointer T)
  wp_apply reflect.Value.wp_Kind
  wp_apply reflect.Value.wp_Type _ (by show W64 22 ≠ W64 0; decide)
    (by show W64 22 &&& W64 512 = W64 0; decide)
  wp_apply reflect.wp_Zero.2 (V := Loc) (T := go.PointerType T) (u := go.PointerType T) 22 1
    (kindOf_pointer T) (directIfaceN_pointer T) (by simp [go.isInterfaceType])
    (by simp [go.isUntypedNil])
  wp_apply reflect.Value.wp_Interface.1 _ T (zero_val Loc) rfl rfl
    (by show W64 22 &&& W64 31 = W64 22; decide) (by show W64 22 &&& W64 736 = W64 0; decide)
  simp only [ht, ↓reduceIte]
  wp_auto
  -- Name the translated closure without copying its body.
  have foldScan (e : Expr) : RecV BAnon "b" e = (#(func.mk BAnon "b" e) : val) := by
    rw [go.intoVal_unfold GoFunc]
  rw [foldScan]
  iapply wp_fupd
  wp_auto
  iStructNamed «$r0»
  ipersist Scan
  ipersist m
  imodintro
  iapply HΦ
  iexists _
  iframe Scan
  iunfold models_lab.jsoncodec.scanOk at Hscan
  icases Hscan with ⟨%hb, #Hscan⟩
  iunfold models_lab.jsoncodec.scanOk
  isplitr
  · ipureintro; exact hb
  iintro !> %s %dq %bs %eof %Ψ Hs HΨ
  rw [← foldScan]
  wp_call
  wp_auto
  -- The method triple proves a normal return. The deferred recover
  -- sees nil and cannot enter the unsupported promotion case.
  wp_apply wp_with_defer_recover as %defer %pnc Hdefer Hpnc
  rw [show zero_val Loc = null from rfl]
  wp_apply Hscan $$ Hs
  iintro Hs
  wp_auto
  wp_apply wp_recoverPanic $$ Hpnc as Hpnc
  iapply HΨ $$ Hs

#print axioms directDecoderCodec

/-- The destination owns P until a complete, valid JSON value is read.
An early error leaves P intact and gets stored on the decoder. Only a
successful read hands P to the destination method, which must return Q
even if decoding the value fails. E describes errors the caller can use. -/
theorem directDecode (T : go.GoType) (p dec : Loc)
    (ht : go.typeSetContains (go.PointerType T) modelElem.ty = true)
    (hu : go.typeSetContains (go.PointerType T) modelUnmarshaler.ty = true)
    (rd : GoInterfaceOk) (S : Bool → IProp GF) (E : GoInterface → IProp GF)
    (hread : Decoder.fetch_reader.readSpec rd S E)
    (P Q : IProp GF) (hkeep : P ⊢ Q)
    (hsyntax : ∀ (x : Loc) (e : SyntaxError), x ↦ e ⊢ |==>
       E (interface.mkOk (go.GoType.PointerType SyntaxError.ty) #x))
    (hdecode : ∀ (b : GoSlice) (bs : List w8), models_lab.jsoncodec.jsonValid JsonScan.scanF bs →
      ⊢ {{ P ∗ b ↦* bs }}
        (App (App (Val (p @!! go.GoType.PointerType T @!! go!"JSONModelUnmarshal"))
          (Val #b)) (Val #(interface.mkOk (go.PointerType T) #p)))
      {{ (err : GoInterface), RET #err; E err ∗ Q }})
    (xe xu : Loc) :
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ codecDirect ∗
        models_lab.jsoncodec.scanOk JsonScan.scanF (methods (go.PointerType T) go!"JSONModelScan" #(null : Loc)) ∗
        globalAddr io.ErrUnexpectedEOF ↦□ Decoder.ioErr xu ∗ globalAddr io.EOF ↦□ Decoder.ioErr xe ∗
        E (Decoder.ioErr xu) ∗ E (Decoder.ioErr xe) ∗
        dec ↦ Decoder.mk (.ok rd) slice.nil 0 0 0 .nil false ∗ S false ∗ P }}
      (App (Val (dec @!! go.GoType.PointerType Decoder.ty @!! go!"Decode"))
        (Val #(interface.mkOk (go.PointerType T) #p)))
    {{ (err : GoInterface), RET #err; E err ∗ Q }} := by
  wp_start as ⟨#Hdirect, #Hscan, #Hu, #He, Hpu, Hpe, Hd, Hread, HP⟩
  wp_auto
  wp_apply directDecoderCodec T p ht JsonScan.scanF $$ [$Hdirect $Hscan] as %c ⟨%fs, #Hfs, #Hok⟩
  have hskip := skipSpace.wp_proof (hG := hG) isSpace.wp_proof
  have hfetch := Decoder.fetch_reader.wp_proof rd S E hread
  have hbad := Decoder.firstBadStart rd S E hfetch hskip
  have hrv := Decoder.firstReadValue rd S E hfetch hskip endsInNumber.wp_proof hbad
  wp_apply hrv dec c fs xe xu $$ [Hd Hread] as %b %err ⟨%d, Hd, %Hd0, Hr⟩
  · iframe Hd Hread Hfs He Hu Hok
  icases Hr with (⟨%Herr, %bs, Hb, %Hvalid⟩ | ⟨%Hne, HE⟩)
  · subst err
    wp_auto
    simp only [hu, ↓reduceIte]
    wp_auto
    wp_apply hdecode b bs Hvalid $$ [$HP $Hb] as %err Hret
    iapply HΦ $$ Hret
  cases err with
  | nil => exact absurd rfl Hne
  | ok ei =>
    ihave Hprint : (|==> E (.ok ei)) $$ [HE Hpu Hpe]
    · icases HE with (%Hio | HE | ⟨%x, %e, Hx, %Heq⟩)
      · imodintro
        rcases Hio with h | h
        · rw [h]; iexact Hpe
        · rw [h]; iexact Hpu
      · imodintro; iexact HE
      · rw [Heq]; iapply hsyntax x e $$ Hx
    imod Hprint
    wp_auto
    iapply HΦ
    iframe Hprint
    iapply hkeep $$ HP

#print axioms directDecode
end Perennial.encoding.json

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
  · first | exact absurd rfl Hnn | exact absurd Hif Hnn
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

#print axioms probing.decodeNow
#print axioms probing.decodeMember
#print axioms probing.decodeObject
#print axioms probing.unmarshalHealth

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

omit [github_com.xiang90.probing.Assumptions] in
/-- Syntax errors returned by the decoder carry their own Error method
and are leaves of the error tree. -/
theorem probing.SyntaxError.Error.wp_proof (x : Loc) (e : encoding.json.SyntaxError) :
    x ↦ e ⊢ |==> (http.errStrOk (GF := GF)
      (interface.mkOk (go.GoType.PointerType encoding.json.SyntaxError.ty) #x)) := by
  have h := fun m => go.method_set_is (t := go.GoType.PointerType encoding.json.SyntaxError.ty) m
  have hAs := h go!"As"; have hU := h go!"Unwrap"; have hIs := h go!"Is"
  have hF := h go!"Format"; have hE := h go!"Error"
  simp only [go.methodSetLookup_cons, go.methodSetLookup_nil, gooseReduceIteDecide] at hAs hU hIs hF hE
  iintro He
  iStructNamed He
  ipersist msg
  imodintro
  iunfold http.errStrOk
  iright
  iexists ⟨go.GoType.PointerType encoding.json.SyntaxError.ty, #x⟩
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
  iexists (· = interface.mkOk (go.GoType.PointerType encoding.json.SyntaxError.ty) #x),
    (fun _ => False)
  isplitr
  · ipureintro
    exact ⟨rfl, _root_.Perennial.errors.treeTyped_pointer _ _ ⟨_, _, rfl, rfl⟩⟩
  iapply _root_.Perennial.errors.errorIsTree_leaf
    ⟨go.GoType.PointerType encoding.json.SyntaxError.ty, #x⟩ _ _
    (by simp [_root_.Perennial.errors.isLeafError, hAs, hU]) (by simp [hIs])

omit [github_com.xiang90.probing.Assumptions] in
/-- The two sentinel errors returned by readValue are printable, even
when the reader supplies no bytes at all. -/
theorem probing.ioErrors :
    isPkgInit (PROP := IProp GF) pkg_id.encoding.json ⊢
      ∃ x y : Loc,
        globalAddr _root_.Perennial.io.EOF ↦□ encoding.json.Decoder.ioErr x ∗
        globalAddr _root_.Perennial.io.ErrUnexpectedEOF ↦□ encoding.json.Decoder.ioErr y ∗
        http.errStrOk (encoding.json.Decoder.ioErr x) ∗ http.errStrOk (encoding.json.Decoder.ioErr y) := by
  iintro #Hjson
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave Hi := _root_.Perennial.io.isInit_access $$ Hio
  icases Hi with ⟨-, -, -, -, #He, #Hu, -⟩
  iunfold _root_.Perennial.errors.newVar at He Hu
  icases He with ⟨%x, #Hxe, -, #Hmx⟩
  icases Hu with ⟨%y, #Hyu, -, #Hmy⟩
  ihave #Hx := http.errorString_errStrOk x _ $$ Hmx
  ihave #Hy := http.errorString_errStrOk y _ $$ Hmy
  iexists x, y
  iframe Hxe Hyu Hx Hy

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

#print axioms probing.nilHealthScan
#print axioms probing.decodeHealth
end Perennial.EtcdGrove
