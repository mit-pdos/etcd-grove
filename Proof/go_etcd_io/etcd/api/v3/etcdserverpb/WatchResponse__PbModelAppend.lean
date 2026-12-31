/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/WatchResponse__PbModelAppend.lean`: the `Header` as
`RangeResponse`'s; then each scalar's `if` (as `WatchCreateRequest`'s, joined with `wp_join` into the buffer holding
the encoding so far: `watchRespVarPart`, `watchRespBoolPart`, `watchRespStrPart`; the string valid UTF-8, so its check
passes); then a range loop over `Events` (as `RangeResponse`'s `Kvs`): each element's tag, its size (`Event`'s
`PbModelSize(cached)`, under its witness when cached: so exact) and its encoding (`Event`'s `PbModelAppend` on its
frozen fields, `watchRespEventAppendRo`), whose length is that size, so the size check passes; then the unknown
fields; `watchRespEnc_parts`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Spec.models_lab.pbcodec.AppendString
public import Net.Spec.models_lab.pbcodec.ValidString
public import Net.Spec.models_lab.pbcodec.EncodeBool
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelAppend
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Proof.github_com.mit_pdos.etcd_grove.OmegaOnly
public import Proof.github_com.mit_pdos.etcd_grove.ClearPropsLenient
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestFresh

@[expose] public section

-- Build speed: the unused-variables linter cost 0.7s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [package_sem' : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

theorem watchRespSubFresh_hdr2g (ph : Loc) (ps : List Loc) (h : HdrC) (x : w64) (cr ca : Bool) (y : w64)
    (s : List w8) (fr : Bool) (es : List EventC) (u : List w8) (cached : Bool) :
    (if cached then watchRespSubFresh (GF := GF) ph ps ⟨some h, x, cr, ca, y, s, fr, es, u⟩ else True) ⊢
      (if cached then guardF (hdrSize h) (hdrFresh ph h) else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold watchRespSubFresh; iintro ⟨H, -⟩; iexact H

theorem watchRespSubFresh_ev2g (ph : Loc) (ps : List Loc) (c : WatchRespC) (j : Nat) (p : Loc) (e : EventC)
    (hp : ps[j]? = some p) (he : c.events[j]? = some e) (fr : Bool) :
    (if fr then watchRespSubFresh (GF := GF) ph ps c else True) ⊢
      (if fr then guardF (eventSize e) (eventFresh p e) else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold watchRespSubFresh
    iintro ⟨-, #H⟩
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => guardF (eventSize b) (eventFresh (GF := GF) a b)) hp he)
    iexact H

theorem watchRespSubFresh_hdr2 (ph : Loc) (ps : List Loc) (h : HdrC) (x : w64) (cr ca : Bool) (y : w64)
    (s : List w8) (fr : Bool) (es : List EventC) (u : List w8) (cached : Bool) (hsz : hdrSize h < 2 ^ 63) :
    (if cached then watchRespSubFresh (GF := GF) ph ps ⟨some h, x, cr, ca, y, s, fr, es, u⟩ else True) ⊢
      (if cached then hdrFresh ph h else True) := by
  refine (watchRespSubFresh_hdr2g ph ps h x cr ca y s fr es u cached).trans ?_
  cases cached
  · exact .rfl
  · simp only [↓reduceIte]; exact guardF_elim _ _ hsz

theorem watchRespSubFresh_ev2 (ph : Loc) (ps : List Loc) (c : WatchRespC) (j : Nat) (p : Loc) (e : EventC)
    (hp : ps[j]? = some p) (he : c.events[j]? = some e) (fr : Bool) (hsz : eventSize e < 2 ^ 63) :
    (if fr then watchRespSubFresh (GF := GF) ph ps c else True) ⊢ (if fr then eventFresh p e else True) := by
  refine (watchRespSubFresh_ev2g ph ps c j p e hp he fr).trans ?_
  cases fr
  · exact .rfl
  · simp only [↓reduceIte]; exact guardF_elim _ _ hsz

instance watchResp_ite_persistent2 (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem watchResp_uint_nat_of_sint (X : w64) (n : Nat) (h : sint.Z X = n) : uint.nat X = n := by word

theorem watchResp_ownSlice_cast (b : GoSlice) (L L' : List w8) :
    (b ↦* L : IProp GF) ⊢ ⌜L = L'⌝ -∗ b ↦* L' := by
  iintro H %h
  subst h
  iexact H

/-- `Header`'s bytes. -/
def watchRespHdrPart (oh : Option HdrC) : List w8 :=
  match oh with | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)

/-- A proto3 varint field's bytes. -/
def watchRespVarPart (n : Nat) (x : w64) : List w8 :=
  if x = 0 then [] else Wire.tag n 0 ++ varintEnc (uint.nat x)

/-- A proto3 `bool` field's bytes. -/
def watchRespBoolPart (n : Nat) (b : Bool) : List w8 :=
  if b then Wire.tag n 0 ++ varintEnc 1 else []

/-- A proto3 `string` field's bytes. -/
def watchRespStrPart (n : Nat) (s : List w8) : List w8 :=
  if s = [] then [] else Wire.tag n 2 ++ (varintEnc s.length ++ s)

/-- The bytes before the events. -/
def watchRespPre (c : WatchRespC) : List w8 :=
  watchRespHdrPart c.header ++ watchRespVarPart 2 c.watchId ++ watchRespBoolPart 3 c.created ++
    watchRespBoolPart 4 c.canceled ++ watchRespVarPart 5 c.compactRevision ++
    watchRespStrPart 6 c.cancelReason ++ watchRespBoolPart 7 c.fragment

theorem watchRespEnc_parts (c : WatchRespC) :
    watchRespEnc c = watchRespPre c ++ c.events.flatMap (eventRec 11) ++ c.uf := by
  rw [watchRespEnc_unfold]; rfl

theorem watchRespPre_length (c : WatchRespC) :
    (watchRespPre c).length + eventRepSize c.events + c.uf.length = watchRespSize c := by
  have h := watchRespEnc_length c
  rw [watchRespEnc_parts] at h
  simp only [List.length_append, flatMap_eventRec_length 11 (by decide)] at h
  omega

theorem watchResp_evBound (c : WatchRespC) (j : Nat) (e : EventC) (he : c.events[j]? = some e) (n : Nat)
    (hb : n + watchRespSize c < 2 ^ 48) :
    n + (watchRespPre c).length + eventRepSize (c.events.take j) + 1 + varintSize (eventSize e) + eventSize e <
      2 ^ 48 := by
  have h1 := watchRespPre_length c
  have h2 := eventRepSize_take_le c.events (j + 1)
  rw [eventRepSize_take_succ c.events j e he] at h2
  unfold eventRecSize at h2
  omega

theorem watchRespEventFresh_sub (p : Loc) (e : EventC) (pk pp : Loc) :
    (p.[mvccpb.Event, go!"Kv"] ↦□ pk : IProp GF) -∗ p.[mvccpb.Event, go!"PrevKv"] ↦□ pp -∗ eventFresh p e -∗
      eventSubFresh pk pp e := by
  unfold eventFresh
  iintro #HK #HP ⟨-, %pk', %pp', #HK', #HP', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HK HK'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
  subst e1 e2
  iexact Hsf

set_option goose.wp.extras true

/-- A frozen `Event` appended (`Event`'s `PbModelAppend` on its frozen fields, its sub-messages' witnesses out of
its own when cached). -/
theorem watchRespEventAppendRo (wp_Append : mvccpb.Event.PbModelAppend.spec (GF := GF) (hG := hG)) (q : Loc)
    (r : EventC) (b : GoSlice) (bs : List w8) (cached : Bool) (hb : bs.length + eventSize r < 2 ^ 48) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ eventRoC (GF := GF) q r ∗
        (if cached then eventFresh q r else True) ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (q @!! go.GoType.PointerType mvccpb.Event.ty @!! go!"PbModelAppend"))
        (Val #b)) (Val #cached))
    {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
        b' ↦* (bs ++ eventEnc r) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }} := by
  wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
  iunfold eventRoC at Hro
  icases Hro with ⟨%Hq, #Hc, #Hpb, -⟩
  iunfold eventSubs at Hc
  icases Hc with ⟨%pk, %pp, #HT, #HK, #HP, #Hk, #Hp⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave #Hsf : (if cached then eventSubFresh pk pp r else True) $$ []
  · cases cached
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    · simp only [↓reduceIte]
      ihave #X := watchRespEventFresh_sub q r pk pp $$ HK HP Hfr
      iexact X
  wp_apply (wp_Append q DFrac.discard DFrac.discard pk pp us r b bs cached Hq hb)
    $$ [$Hpkg $HT $HK $HP $Hk $Hp $Hsf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, Hb, Hcap, Hk'⟩
  iapply HΦ
  iframe

set_option maxHeartbeats 400000000 in
theorem WatchResponse.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_HdrAppend : ResponseHeader.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_EventSize : mvccpb.Event.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_EventAppend : mvccpb.Event.PbModelAppend.spec (GF := GF) (hG := hG)) :
    WatchResponse.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq ds du ph ss ps us c b bs cached Hl hutf hbnd
  wp_start as ⟨HH, HW, HCr, HCa, HR, HN, HF, HP, HS, #Hh, #Hks, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hn3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have hn4 : uint.nat (W64 4) < 2 ^ 61 := by decide
  have hn5 : uint.nat (W64 5) < 2 ^ 61 := by decide
  have hn6 : uint.nat (W64 6) < 2 ^ 61 := by decide
  have hn7 : uint.nat (W64 7) < 2 ^ 61 := by decide
  have hn11 : uint.nat (W64 11) < 2 ^ 61 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  have hu0 : uint.nat (W64 0) = 0 := rfl
  have hu1 : uint.nat (W64 1) = 1 := rfl
  have hu2 : uint.nat (W64 2) = 2 := rfl
  have hu3 : uint.nat (W64 3) = 3 := rfl
  have hu4 : uint.nat (W64 4) = 4 := rfl
  have hu5 : uint.nat (W64 5) = 5 := rfl
  have hu6 : uint.nat (W64 6) = 6 := rfl
  have hu7 : uint.nat (W64 7) = 7 := rfl
  have hu11 : uint.nat (W64 11) = 11 := rfl
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  have hbnd' := hbnd
  have hutf' := hutf
  rcases c with ⟨_ | h, x, cr, ca, y, s, fr, es, u⟩
  all_goals simp only [optHdr, watchRespSize, EtcdPb.optLenSize, Option.map] at hbnd Hll hutf ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hhf := watchRespSubFresh_hdr2 ph ps _ _ _ _ _ _ _ _ _ cached (by omega) $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_HdrSize ph h cached cached) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, -⟩
       have hk1 : sint.Z k1 = hdrSize h := Hk1 (by cases cached <;> simp) (by omega)
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       ihave #Hh2 := Hh
       iunfold hdrRoC at Hh2
       icases Hh2 with ⟨-, #Hhc, #Hhpb, -⟩
       iunfold hdrCells at Hhc
       iunfold pbMsg at Hhpb
       icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
       wp_apply (wp_HdrAppend ph DFrac.discard DFrac.discard hus h b2 _ cached Hphn)
         $$ [$Hhc $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (hdrEnc h).length = hdrSize h := hdrEnc_length _
       simp only [List.length_append, hlen] at Hb2l Hb3l
       wp_if_destruct
       rotate_left
       · (exfalso; (clear_props_except [Hwf, Hbl, Hsl, hbnd, Hll, hbnd', hk1, hlen, Hb2l, Hb3l, Hif]; word))
       all_goals (try wp_auto))
  -- the buffer so far: the `Header`'s bytes
  all_goals
    ihave Hb := watchResp_ownSlice_cast _ _ (bs ++ watchRespHdrPart rc.header) $$ Hb
      %(by subst hrc
           simp only [watchRespHdrPart, List.append_assoc, List.append_nil, hu1, hu2]
           (try rw [watchResp_uint_nat_of_sint _ _ hk1]))
  -- `WatchId`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗ "HW" ∷ l.[etcdserverpb.WatchResponse, go!"WatchId"] ↦{dq} x ∗
        "Hb" ∷ bk ↦* (bs ++ watchRespHdrPart rc.header ++ watchRespVarPart 2 x) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗
        sliceKeep w8 b bk)
      with [b m HW Hb Hcap Hkp] as ⟨%bk1, b, m, HW, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((have _hx : ¬ x = 0 := (by assumption); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hx, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (have _hx : ¬ x = 0 := (by assumption); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hx, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos (show (W64 0 : w64) = 0 from rfl), ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos (show (W64 0 : w64) = 0 from rfl), ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((have _hx : ¬ x = 0 := (by assumption); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hx, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (have _hx : ¬ x = 0 := (by assumption); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hx, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos (show (W64 0 : w64) = 0 from rfl), ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos (show (W64 0 : w64) = 0 from rfl), ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
  -- `Created`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗ "HCr" ∷ l.[etcdserverpb.WatchResponse, go!"Created"] ↦{dq} cr ∗
        "Hb" ∷ bk ↦* (bs ++ watchRespHdrPart rc.header ++ watchRespVarPart 2 x ++ watchRespBoolPart 3 cr) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗
        sliceKeep w8 b bk)
      with [b m HCr Hb Hcap Hkp] as ⟨%bk2, b, m, HCr, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_EncodeBool
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_EncodeBool
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
  -- `Canceled`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗ "HCa" ∷ l.[etcdserverpb.WatchResponse, go!"Canceled"] ↦{dq} ca ∗
        "Hb" ∷ bk ↦* (bs ++ watchRespHdrPart rc.header ++ watchRespVarPart 2 x ++ watchRespBoolPart 3 cr ++ watchRespBoolPart 4 ca) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗
        sliceKeep w8 b bk)
      with [b m HCa Hb Hcap Hkp] as ⟨%bk3, b, m, HCa, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_EncodeBool
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_EncodeBool
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
  -- `CompactRevision`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗ "HR" ∷ l.[etcdserverpb.WatchResponse, go!"CompactRevision"] ↦{dq} y ∗
        "Hb" ∷ bk ↦* (bs ++ watchRespHdrPart rc.header ++ watchRespVarPart 2 x ++ watchRespBoolPart 3 cr ++ watchRespBoolPart 4 ca ++ watchRespVarPart 5 y) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗
        sliceKeep w8 b bk)
      with [b m HR Hb Hcap Hkp] as ⟨%bk4, b, m, HR, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((have _hx : ¬ y = 0 := (by assumption); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hx, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (have _hx : ¬ y = 0 := (by assumption); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hx, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos (show (W64 0 : w64) = 0 from rfl), ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos (show (W64 0 : w64) = 0 from rfl), ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((have _hx : ¬ y = 0 := (by assumption); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hx, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (have _hx : ¬ y = 0 := (by assumption); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hx, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos (show (W64 0 : w64) = 0 from rfl), ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos (show (W64 0 : w64) = 0 from rfl), ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
  -- `CancelReason`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗ "HN" ∷ l.[etcdserverpb.WatchResponse, go!"CancelReason"] ↦{dq} s ∗
        "Hb" ∷ bk ↦* (bs ++ watchRespHdrPart rc.header ++ watchRespVarPart 2 x ++ watchRespBoolPart 3 cr ++ watchRespBoolPart 4 ca ++ watchRespVarPart 5 y ++ watchRespStrPart 6 s) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗
        sliceKeep w8 b bk)
      with [b m HN Hb Hcap Hkp] as ⟨%bk5, b, m, HN, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendString $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_ValidString
           rw [hutf]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((have _hl : s.length ≠ 0 := (by word); have _hs : ¬ s = [] := (fun h => _hl (by rw [h]; rfl)); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hs, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (have _hl : s.length ≠ 0 := (by word); have _hs : ¬ s = [] := (fun h => _hl (by rw [h]; rfl)); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hs, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((have _hl : s.length = 0 := (by word); have _hs : s = [] := List.eq_nil_of_length_eq_zero _hl; simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos _hs, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (have _hl : s.length = 0 := (by word); have _hs : s = [] := List.eq_nil_of_length_eq_zero _hl; simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos _hs, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendString $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_ValidString
           rw [hutf]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((have _hl : s.length ≠ 0 := (by word); have _hs : ¬ s = [] := (fun h => _hl (by rw [h]; rfl)); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hs, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (have _hl : s.length ≠ 0 := (by word); have _hs : ¬ s = [] := (fun h => _hl (by rw [h]; rfl)); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hs, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((have _hl : s.length = 0 := (by word); have _hs : s = [] := List.eq_nil_of_length_eq_zero _hl; simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos _hs, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (have _hl : s.length = 0 := (by word); have _hs : s = [] := List.eq_nil_of_length_eq_zero _hl; simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos _hs, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
  -- `Fragment`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗ "HF" ∷ l.[etcdserverpb.WatchResponse, go!"Fragment"] ↦{dq} fr ∗
        "Hb" ∷ bk ↦* (bs ++ watchRespHdrPart rc.header ++ watchRespVarPart 2 x ++ watchRespBoolPart 3 cr ++ watchRespBoolPart 4 ca ++ watchRespVarPart 5 y ++ watchRespStrPart 6 s ++ watchRespBoolPart 7 fr) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗
        sliceKeep w8 b bk)
      with [b m HF Hb Hcap Hkp] as ⟨%bk6, b, m, HF, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_EncodeBool
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_EncodeBool
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
  -- the buffer so far, as `watchRespPre`
  all_goals
    ihave Hb := watchResp_ownSlice_cast _ _ (bs ++ watchRespPre rc) $$ Hb
      %(by subst hrc; simp only [watchRespPre, List.append_assoc])
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗ "%Hj" ∷ ⌜j ≤ es.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ watchRespPre rc ++ (es.take j).flatMap (eventRec 11)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e HS Hb Hcap Hkp]
    · iexists 0, _, _
      simp only [List.take_zero, List.flatMap_nil, List.append_nil]
      iframe
      first
        | (ipureintro; omega)
        | (isplitr
           · ipureintro; omega
           iexact Hkp)
    wp_for HI
    by_cases hj : j < es.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, es[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      have hen' : rc.events[j]? = some en := by subst hrc; exact hen
      have heb := watchResp_evBound rc j en hen' bs.length (by subst hrc; exact hbnd')
      have hrk : rc.events = es := by subst hrc; rfl
      rw [hrk] at heb
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => eventRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxf := watchRespSubFresh_ev2 _ ps rc j p en hp hen' cached (by omega) $$ [Hsf]
      · subst hrc; iexact Hsf
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_EventSize p en cached cached (fun h _ => h)) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, -⟩
      have hkw : sint.Z kw = eventSize en := Hkw (by omega)
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hb2 : (bs ++ watchRespPre rc ++ (es.take j).flatMap (eventRec 11) ++ Wire.tag 11 2 ++
          varintEnc (uint.nat kw)).length + eventSize en < 2 ^ 48 := by
        rw [watchResp_uint_nat_of_sint _ _ hkw]
        simp only [varintSize] at heb
        simp only [List.length_append, Wire.tag_length_small 11 2 (by decide),
          flatMap_eventRec_length 11 (by decide)]
        omega
      wp_apply (watchRespEventAppendRo wp_EventAppend p en b2 _ cached hb2) $$ [$Hpkg $Hx $Hxf $Hb $Hcap]
        as %b3 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlen : (eventEnc en).length = eventSize en := eventEnc_length _
      simp only [List.length_append, hlen] at Hb2l Hb3l
      rw [watchResp_uint_nat_of_sint _ _ hkw]
      wp_if_destruct
      all_goals first
        | (exfalso; (clear_props_except [Hb2l, Hb3l, Hif, Hkw]; word))
        | skip
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      have hlist : bs ++ watchRespPre rc ++ (es.take (j + 1)).flatMap (eventRec 11) =
          bs ++ watchRespPre rc ++
            (es.take j).flatMap (eventRec 11) ++ Wire.tag 11 2 ++ varintEnc (eventSize en) ++ eventEnc en := by
        rw [flatMap_eventRec_take_succ 11 es j en hen]
        simp only [eventRec, List.append_assoc]
      rw [hlist]
      iframe
      ipureintro; exact hj
    · have hc := rangeIdx_end j ss.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = es.length := by omega
      subst hjl
      rw [List.take_length]
      try wp_auto
      -- the unknown fields, then the result
      wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
      ihave Hk := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hk $Hk1']
      try wp_auto
      iapply HΦ
      subst hrc
      rw [watchRespEnc_parts]
      simp only [List.append_assoc]
      iframe

set_option maxHeartbeats 400000000 in
/-- `specFail`: at any content, `nil` only for a valid UTF-8 `CancelReason` (`wp_proof`'s code path; the
`CancelReason` check is case split instead of joined, a failing check returning at once). -/
theorem WatchResponse.PbModelAppend.wp_proofFail
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_HdrAppend : ResponseHeader.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_EventSize : mvccpb.Event.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_EventAppend : mvccpb.Event.PbModelAppend.spec (GF := GF) (hG := hG)) :
    WatchResponse.PbModelAppend.specFail (GF := GF) (hG := hG) := by
  intro l dq ds du ph ss ps us c b bs cached Hl hbnd
  wp_start as ⟨HH, HW, HCr, HCa, HR, HN, HF, HP, HS, #Hh, #Hks, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hn3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have hn4 : uint.nat (W64 4) < 2 ^ 61 := by decide
  have hn5 : uint.nat (W64 5) < 2 ^ 61 := by decide
  have hn6 : uint.nat (W64 6) < 2 ^ 61 := by decide
  have hn7 : uint.nat (W64 7) < 2 ^ 61 := by decide
  have hn11 : uint.nat (W64 11) < 2 ^ 61 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  have hu0 : uint.nat (W64 0) = 0 := rfl
  have hu1 : uint.nat (W64 1) = 1 := rfl
  have hu2 : uint.nat (W64 2) = 2 := rfl
  have hu3 : uint.nat (W64 3) = 3 := rfl
  have hu4 : uint.nat (W64 4) = 4 := rfl
  have hu5 : uint.nat (W64 5) = 5 := rfl
  have hu6 : uint.nat (W64 6) = 6 := rfl
  have hu7 : uint.nat (W64 7) = 7 := rfl
  have hu11 : uint.nat (W64 11) = 11 := rfl
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  have hbnd' := hbnd
  rcases c with ⟨_ | h, x, cr, ca, y, s, fr, es, u⟩
  all_goals simp only [optHdr, watchRespSize, EtcdPb.optLenSize, Option.map] at hbnd Hll ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hhf := watchRespSubFresh_hdr2 ph ps _ _ _ _ _ _ _ _ _ cached (by omega) $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_HdrSize ph h cached cached) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, -⟩
       have hk1 : sint.Z k1 = hdrSize h := Hk1 (by cases cached <;> simp) (by omega)
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       ihave #Hh2 := Hh
       iunfold hdrRoC at Hh2
       icases Hh2 with ⟨-, #Hhc, #Hhpb, -⟩
       iunfold hdrCells at Hhc
       iunfold pbMsg at Hhpb
       icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
       wp_apply (wp_HdrAppend ph DFrac.discard DFrac.discard hus h b2 _ cached Hphn)
         $$ [$Hhc $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (hdrEnc h).length = hdrSize h := hdrEnc_length _
       simp only [List.length_append, hlen] at Hb2l Hb3l
       wp_if_destruct
       rotate_left
       · (exfalso; (clear_props_except [Hwf, Hbl, Hsl, hbnd, Hll, hbnd', hk1, hlen, Hb2l, Hb3l, Hif]; word))
       all_goals (try wp_auto))
  -- the buffer so far: the `Header`'s bytes
  all_goals
    ihave Hb := watchResp_ownSlice_cast _ _ (bs ++ watchRespHdrPart rc.header) $$ Hb
      %(by subst hrc
           simp only [watchRespHdrPart, List.append_assoc, List.append_nil, hu1, hu2]
           (try rw [watchResp_uint_nat_of_sint _ _ hk1]))
  -- `WatchId`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗ "HW" ∷ l.[etcdserverpb.WatchResponse, go!"WatchId"] ↦{dq} x ∗
        "Hb" ∷ bk ↦* (bs ++ watchRespHdrPart rc.header ++ watchRespVarPart 2 x) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗
        sliceKeep w8 b bk)
      with [b m HW Hb Hcap Hkp] as ⟨%bk1, b, m, HW, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((have _hx : ¬ x = 0 := (by assumption); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hx, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (have _hx : ¬ x = 0 := (by assumption); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hx, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos (show (W64 0 : w64) = 0 from rfl), ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos (show (W64 0 : w64) = 0 from rfl), ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((have _hx : ¬ x = 0 := (by assumption); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hx, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (have _hx : ¬ x = 0 := (by assumption); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hx, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos (show (W64 0 : w64) = 0 from rfl), ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos (show (W64 0 : w64) = 0 from rfl), ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
  -- `Created`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗ "HCr" ∷ l.[etcdserverpb.WatchResponse, go!"Created"] ↦{dq} cr ∗
        "Hb" ∷ bk ↦* (bs ++ watchRespHdrPart rc.header ++ watchRespVarPart 2 x ++ watchRespBoolPart 3 cr) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗
        sliceKeep w8 b bk)
      with [b m HCr Hb Hcap Hkp] as ⟨%bk2, b, m, HCr, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_EncodeBool
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_EncodeBool
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
  -- `Canceled`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗ "HCa" ∷ l.[etcdserverpb.WatchResponse, go!"Canceled"] ↦{dq} ca ∗
        "Hb" ∷ bk ↦* (bs ++ watchRespHdrPart rc.header ++ watchRespVarPart 2 x ++ watchRespBoolPart 3 cr ++ watchRespBoolPart 4 ca) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗
        sliceKeep w8 b bk)
      with [b m HCa Hb Hcap Hkp] as ⟨%bk3, b, m, HCa, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_EncodeBool
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_EncodeBool
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
  -- `CompactRevision`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗ "HR" ∷ l.[etcdserverpb.WatchResponse, go!"CompactRevision"] ↦{dq} y ∗
        "Hb" ∷ bk ↦* (bs ++ watchRespHdrPart rc.header ++ watchRespVarPart 2 x ++ watchRespBoolPart 3 cr ++ watchRespBoolPart 4 ca ++ watchRespVarPart 5 y) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗
        sliceKeep w8 b bk)
      with [b m HR Hb Hcap Hkp] as ⟨%bk4, b, m, HR, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((have _hx : ¬ y = 0 := (by assumption); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hx, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (have _hx : ¬ y = 0 := (by assumption); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hx, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos (show (W64 0 : w64) = 0 from rfl), ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos (show (W64 0 : w64) = 0 from rfl), ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((have _hx : ¬ y = 0 := (by assumption); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hx, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (have _hx : ¬ y = 0 := (by assumption); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hx, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos (show (W64 0 : w64) = 0 from rfl), ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos (show (W64 0 : w64) = 0 from rfl), ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
  -- `CancelReason` (case split, not joined: a failing check returns at once)
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
    wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
                  wp_apply wp_AppendString $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
                  wp_apply wp_ValidString
                  cases hv0 : models_lab.pbcodec.utf8Valid s <;> (try rw [hv0]) <;> try wp_auto))
  -- a failing check: the error, at once
  all_goals (first
    | (wp_alloc pe as Hpe
       try wp_auto
       iapply HΦ
       iframe
       ipureintro
       intro h
       simp [interface.mkOk] at h
       done)
    | skip)
  -- the other cases: `wp_proof`'s join assertion, under its names
  all_goals
    ihave HR : iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗ "HN" ∷ l.[etcdserverpb.WatchResponse, go!"CancelReason"] ↦{dq} s ∗
        "Hb" ∷ bk ↦* (bs ++ watchRespHdrPart rc.header ++ watchRespVarPart 2 x ++ watchRespBoolPart 3 cr ++ watchRespBoolPart 4 ca ++ watchRespVarPart 5 y ++ watchRespStrPart 6 s) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗
        sliceKeep w8 b bk) $$ [b m HN Hb Hcap Hkp]
    · first
        | ((have _hl : s.length ≠ 0 := (by (clear_props_except [Hsl0, Hif]; word)); have _hs : ¬ s = [] := (fun h => _hl (by rw [h]; rfl)); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hs, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
           iexists _
           iframe
           try iexact Hkp
           done)
        | ((have _hl : s.length = 0 := (by word); have _hs : s = [] := List.eq_nil_of_length_eq_zero _hl; simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos _hs, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
           iexists _
           iframe
           try iexact Hkp
           done)
    icases HR with ⟨%bk5, b, m, HN, Hb, Hcap, Hkp⟩
    try wp_auto
  -- `Fragment`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗ "HF" ∷ l.[etcdserverpb.WatchResponse, go!"Fragment"] ↦{dq} fr ∗
        "Hb" ∷ bk ↦* (bs ++ watchRespHdrPart rc.header ++ watchRespVarPart 2 x ++ watchRespBoolPart 3 cr ++ watchRespBoolPart 4 ca ++ watchRespVarPart 5 y ++ watchRespStrPart 6 s ++ watchRespBoolPart 7 fr) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗
        sliceKeep w8 b bk)
      with [b m HF Hb Hcap Hkp] as ⟨%bk6, b, m, HF, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_EncodeBool
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_EncodeBool
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
  -- the buffer so far, as `watchRespPre`
  all_goals
    ihave Hb := watchResp_ownSlice_cast _ _ (bs ++ watchRespPre rc) $$ Hb
      %(by subst hrc; simp only [watchRespPre, List.append_assoc])
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗ "%Hj" ∷ ⌜j ≤ es.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ watchRespPre rc ++ (es.take j).flatMap (eventRec 11)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e HS Hb Hcap Hkp]
    · iexists 0, _, _
      simp only [List.take_zero, List.flatMap_nil, List.append_nil]
      iframe
      first
        | (ipureintro; omega)
        | (isplitr
           · ipureintro; omega
           iexact Hkp)
    wp_for HI
    by_cases hj : j < es.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, es[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      have hen' : rc.events[j]? = some en := by subst hrc; exact hen
      have heb := watchResp_evBound rc j en hen' bs.length (by subst hrc; exact hbnd')
      have hrk : rc.events = es := by subst hrc; rfl
      rw [hrk] at heb
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => eventRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxf := watchRespSubFresh_ev2 _ ps rc j p en hp hen' cached (by omega) $$ [Hsf]
      · subst hrc; iexact Hsf
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_EventSize p en cached cached (fun h _ => h)) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, -⟩
      have hkw : sint.Z kw = eventSize en := Hkw (by omega)
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hb2 : (bs ++ watchRespPre rc ++ (es.take j).flatMap (eventRec 11) ++ Wire.tag 11 2 ++
          varintEnc (uint.nat kw)).length + eventSize en < 2 ^ 48 := by
        rw [watchResp_uint_nat_of_sint _ _ hkw]
        simp only [varintSize] at heb
        simp only [List.length_append, Wire.tag_length_small 11 2 (by decide),
          flatMap_eventRec_length 11 (by decide)]
        omega
      wp_apply (watchRespEventAppendRo wp_EventAppend p en b2 _ cached hb2) $$ [$Hpkg $Hx $Hxf $Hb $Hcap]
        as %b3 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlen : (eventEnc en).length = eventSize en := eventEnc_length _
      simp only [List.length_append, hlen] at Hb2l Hb3l
      rw [watchResp_uint_nat_of_sint _ _ hkw]
      wp_if_destruct
      rotate_left
      · (exfalso; (clear_props_except [Hb2l, Hb3l, Hif, Hkw]; word))
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      have hlist : bs ++ watchRespPre rc ++ (es.take (j + 1)).flatMap (eventRec 11) =
          bs ++ watchRespPre rc ++
            (es.take j).flatMap (eventRec 11) ++ Wire.tag 11 2 ++ varintEnc (eventSize en) ++ eventEnc en := by
        rw [flatMap_eventRec_take_succ 11 es j en hen]
        simp only [eventRec, List.append_assoc]
      rw [hlist]
      iframe
      ipureintro; exact hj
    · have hc := rangeIdx_end j ss.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = es.length := by omega
      subst hjl
      rw [List.take_length]
      try wp_auto
      -- the unknown fields, then the result
      wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
      ihave Hk := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hk $Hk1']
      try wp_auto
      iapply HΦ
      iframe
      ipureintro
      intro _
      first
      | trivial
      | exact hv0
      | (have he : s = [] := List.eq_nil_of_length_eq_zero (by word)
         subst he; rfl)

/-- A frozen `Event` appended, at every size. -/
theorem watchRespEventAppendRoX (wp_Append : mvccpb.Event.PbModelAppend.specExact (GF := GF) (hG := hG)) (q : Loc)
    (r : EventC) (b : GoSlice) (bs : List w8) (cached : Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ eventRoC (GF := GF) q r ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (q @!! go.GoType.PointerType mvccpb.Event.ty @!! go!"PbModelAppend"))
        (Val #b)) (Val #cached))
    {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
        (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ eventEnc r) ∗ ownSliceCap w8 b' (DFrac.own 1)) }} := by
  wp_start_folded as ⟨#Hro, Hb, Hcap⟩
  iunfold eventRoC at Hro
  icases Hro with ⟨%Hq, #Hc, #Hpb, -⟩
  iunfold eventSubs at Hc
  icases Hc with ⟨%pk, %pp, #HT, #HK, #HP, #Hk, #Hp⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  wp_apply (wp_Append q DFrac.discard DFrac.discard pk pp us r b bs cached Hq)
    $$ [$Hpkg $HT $HK $HP $Hk $Hp $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, -, Hr⟩
  iapply HΦ
  iexact Hr

set_option maxHeartbeats 400000000 in
/-- `specExact`: at every size, the size checks after the sub-messages making their length prefixes right
(`wp_proofFail`'s code path, a failing check returning at once). -/
theorem WatchResponse.PbModelAppend.wp_proofExact
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_HdrAppend : ResponseHeader.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_EventSize : mvccpb.Event.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_EventAppend : mvccpb.Event.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    WatchResponse.PbModelAppend.specExact (GF := GF) (hG := hG) := by
  intro l dq ds du ph ss ps us c b bs cached Hl
  wp_start as ⟨HH, HW, HCr, HCa, HR, HN, HF, HP, HS, #Hh, #Hks, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hn3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have hn4 : uint.nat (W64 4) < 2 ^ 61 := by decide
  have hn5 : uint.nat (W64 5) < 2 ^ 61 := by decide
  have hn6 : uint.nat (W64 6) < 2 ^ 61 := by decide
  have hn7 : uint.nat (W64 7) < 2 ^ 61 := by decide
  have hn11 : uint.nat (W64 11) < 2 ^ 61 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  have hu0 : uint.nat (W64 0) = 0 := rfl
  have hu1 : uint.nat (W64 1) = 1 := rfl
  have hu2 : uint.nat (W64 2) = 2 := rfl
  have hu3 : uint.nat (W64 3) = 3 := rfl
  have hu4 : uint.nat (W64 4) = 4 := rfl
  have hu5 : uint.nat (W64 5) = 5 := rfl
  have hu6 : uint.nat (W64 6) = 6 := rfl
  have hu7 : uint.nat (W64 7) = 7 := rfl
  have hu11 : uint.nat (W64 11) = 11 := rfl
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨_ | h, x, cr, ca, y, s, fr, es, u⟩
  all_goals simp only [optHdr] at Hll ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hhg := watchRespSubFresh_hdr2g ph ps _ _ _ _ _ _ _ _ _ cached $$ Hsf
       ihave #Hhf := guardF_ite cached (hdrSize h) (hdrFresh ph h) $$ Hhg
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_HdrSize ph h cached (cached && decide (hdrSize h < 2 ^ 63))) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨-, -⟩
       obtain ⟨kv1, hkv1⟩ : ∃ x, x = k1 := ⟨_, rfl⟩
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       ihave #Hh2 := Hh
       iunfold hdrRoC at Hh2
       icases Hh2 with ⟨-, #Hhc, #Hhpb, -⟩
       iunfold hdrCells at Hhc
       iunfold pbMsg at Hhpb
       icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
       wp_apply (wp_HdrAppend ph DFrac.discard DFrac.discard hus h b2 _ cached Hphn)
         $$ [$Hhc $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (hdrEnc h).length = hdrSize h := hdrEnc_length _
       simp only [List.length_append, hlen] at Hb2l Hb3l
       wp_if_destruct
       rotate_left
       · wp_alloc pe as Hpe
         try wp_auto
         iapply HΦ
         iframe
         iintro %He
         simp [interface.mkOk] at He
       have hk1 : sint.Z kv1 = hdrSize h := by
         clear_props_except? [hkv1, Hwf, Hbl, hlen, Hb2l, Hb3l, Hif]; word
       all_goals (try wp_auto))
  -- the buffer so far: the `Header`'s bytes
  all_goals
    ihave Hb := watchResp_ownSlice_cast _ _ (bs ++ watchRespHdrPart rc.header) $$ Hb
      %(by subst hrc
           simp only [watchRespHdrPart, List.append_assoc, List.append_nil, hu1, hu2]
           (try rw [← hkv1, watchResp_uint_nat_of_sint _ _ hk1]))
  -- `WatchId`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗ "HW" ∷ l.[etcdserverpb.WatchResponse, go!"WatchId"] ↦{dq} x ∗
        "Hb" ∷ bk ↦* (bs ++ watchRespHdrPart rc.header ++ watchRespVarPart 2 x) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗
        sliceKeep w8 b bk)
      with [b m HW Hb Hcap Hkp] as ⟨%bk1, b, m, HW, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((have _hx : ¬ x = 0 := (by assumption); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hx, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (have _hx : ¬ x = 0 := (by assumption); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hx, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos (show (W64 0 : w64) = 0 from rfl), ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos (show (W64 0 : w64) = 0 from rfl), ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((have _hx : ¬ x = 0 := (by assumption); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hx, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (have _hx : ¬ x = 0 := (by assumption); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hx, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos (show (W64 0 : w64) = 0 from rfl), ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos (show (W64 0 : w64) = 0 from rfl), ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
  -- `Created`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗ "HCr" ∷ l.[etcdserverpb.WatchResponse, go!"Created"] ↦{dq} cr ∗
        "Hb" ∷ bk ↦* (bs ++ watchRespHdrPart rc.header ++ watchRespVarPart 2 x ++ watchRespBoolPart 3 cr) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗
        sliceKeep w8 b bk)
      with [b m HCr Hb Hcap Hkp] as ⟨%bk2, b, m, HCr, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_EncodeBool
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_EncodeBool
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
  -- `Canceled`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗ "HCa" ∷ l.[etcdserverpb.WatchResponse, go!"Canceled"] ↦{dq} ca ∗
        "Hb" ∷ bk ↦* (bs ++ watchRespHdrPart rc.header ++ watchRespVarPart 2 x ++ watchRespBoolPart 3 cr ++ watchRespBoolPart 4 ca) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗
        sliceKeep w8 b bk)
      with [b m HCa Hb Hcap Hkp] as ⟨%bk3, b, m, HCa, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_EncodeBool
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_EncodeBool
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
  -- `CompactRevision`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗ "HR" ∷ l.[etcdserverpb.WatchResponse, go!"CompactRevision"] ↦{dq} y ∗
        "Hb" ∷ bk ↦* (bs ++ watchRespHdrPart rc.header ++ watchRespVarPart 2 x ++ watchRespBoolPart 3 cr ++ watchRespBoolPart 4 ca ++ watchRespVarPart 5 y) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗
        sliceKeep w8 b bk)
      with [b m HR Hb Hcap Hkp] as ⟨%bk4, b, m, HR, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((have _hx : ¬ y = 0 := (by assumption); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hx, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (have _hx : ¬ y = 0 := (by assumption); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hx, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos (show (W64 0 : w64) = 0 from rfl), ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos (show (W64 0 : w64) = 0 from rfl), ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((have _hx : ¬ y = 0 := (by assumption); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hx, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (have _hx : ¬ y = 0 := (by assumption); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hx, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos (show (W64 0 : w64) = 0 from rfl), ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos (show (W64 0 : w64) = 0 from rfl), ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
  -- `CancelReason` (case split, not joined: a failing check returns at once)
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
    wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
                  wp_apply wp_AppendString $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
                  wp_apply wp_ValidString
                  cases hv0 : models_lab.pbcodec.utf8Valid s <;> (try rw [hv0]) <;> try wp_auto))
  -- a failing check: the error, at once
  all_goals (first
    | (wp_alloc pe as Hpe
       try wp_auto
       iapply HΦ
       iframe
       iintro %He
       simp [interface.mkOk] at He
       done)
    | skip)
  -- the other cases: `wp_proof`'s join assertion, under its names
  all_goals
    ihave HR : iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗ "HN" ∷ l.[etcdserverpb.WatchResponse, go!"CancelReason"] ↦{dq} s ∗
        "Hb" ∷ bk ↦* (bs ++ watchRespHdrPart rc.header ++ watchRespVarPart 2 x ++ watchRespBoolPart 3 cr ++ watchRespBoolPart 4 ca ++ watchRespVarPart 5 y ++ watchRespStrPart 6 s) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗
        sliceKeep w8 b bk) $$ [b m HN Hb Hcap Hkp]
    · first
        | ((have _hl : s.length ≠ 0 := (by (clear_props_except [Hsl0, Hif]; word)); have _hs : ¬ s = [] := (fun h => _hl (by rw [h]; rfl)); simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_neg _hs, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
           iexists _
           iframe
           try iexact Hkp
           done)
        | ((have _hl : s.length = 0 := (by word); have _hs : s = [] := List.eq_nil_of_length_eq_zero _hl; simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, if_pos _hs, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
           iexists _
           iframe
           try iexact Hkp
           done)
    icases HR with ⟨%bk5, b, m, HN, Hb, Hcap, Hkp⟩
    try wp_auto
  -- `Fragment`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗ "HF" ∷ l.[etcdserverpb.WatchResponse, go!"Fragment"] ↦{dq} fr ∗
        "Hb" ∷ bk ↦* (bs ++ watchRespHdrPart rc.header ++ watchRespVarPart 2 x ++ watchRespBoolPart 3 cr ++ watchRespBoolPart 4 ca ++ watchRespVarPart 5 y ++ watchRespStrPart 6 s ++ watchRespBoolPart 7 fr) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗
        sliceKeep w8 b bk)
      with [b m HF Hb Hcap Hkp] as ⟨%bk6, b, m, HF, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_EncodeBool
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_EncodeBool
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | ((simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)
             | (isplitr
                · ipureintro; rfl
                (simp only [watchRespVarPart, watchRespBoolPart, watchRespStrPart, Wire.FVal.payload, List.append_assoc, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte])
                iexists _
                iframe
                try iexact Hkp
                done)))
  -- the buffer so far, as `watchRespPre`
  all_goals
    ihave Hb := watchResp_ownSlice_cast _ _ (bs ++ watchRespPre rc) $$ Hb
      %(by subst hrc; simp only [watchRespPre, List.append_assoc])
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗ "%Hj" ∷ ⌜j ≤ es.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ watchRespPre rc ++ (es.take j).flatMap (eventRec 11)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) : IProp GF)
        $$ [i b e HS Hb Hcap]
    · iexists 0, _, _
      simp only [List.take_zero, List.flatMap_nil, List.append_nil]
      iframe
      ipureintro; omega
    wp_for HI
    by_cases hj : j < es.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, es[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      have hen' : rc.events[j]? = some en := by subst hrc; exact hen
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => eventRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxg := watchRespSubFresh_ev2g _ ps rc j p en hp hen' cached $$ [Hsf]
      · subst hrc; iexact Hsf
      ihave #Hxf := guardF_ite cached (eventSize en) (eventFresh p en) $$ Hxg
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_EventSize p en cached (cached && decide (eventSize en < 2 ^ 63)) (fun h h' => guardFr h h'))
        $$ [$Hpkg $Hx $Hxf] as %kw ⟨-, -⟩
      obtain ⟨kv, hkv⟩ : ∃ x, x = kw := ⟨_, rfl⟩
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      wp_apply (watchRespEventAppendRoX wp_EventAppend p en b2 _ cached) $$ [$Hpkg $Hx $Hb $Hcap] as %b3 %err Hr
      rcases err with i | _
      · try wp_auto
        wp_for_post
        iapply HΦ
        iframe
        iintro %He
        cases He
      ihave ⟨Hb, Hcap⟩ := Hr $$ []
      · ipureintro; rfl
      try wp_auto
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlen : (eventEnc en).length = eventSize en := eventEnc_length _
      simp only [List.length_append, hlen] at Hb2l Hb3l
      wp_if_destruct
      rotate_left
      · wp_alloc pe as Hpe
        try wp_auto
        wp_for_post
        iapply HΦ
        iframe
        iintro %He
        simp [interface.mkOk] at He
      have hkw : sint.Z kv = eventSize en := by
        clear_props_except? [hkv, Hwf, hlen, Hb2l, Hb3l, Hif]; word
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      have hlist : bs ++ watchRespPre rc ++ (es.take (j + 1)).flatMap (eventRec 11) =
          bs ++ watchRespPre rc ++
            (es.take j).flatMap (eventRec 11) ++ Wire.tag 11 2 ++ varintEnc (eventSize en) ++ eventEnc en := by
        rw [flatMap_eventRec_take_succ 11 es j en hen]
        simp only [eventRec, List.append_assoc]
      rw [hlist, ← hkv, watchResp_uint_nat_of_sint _ _ hkw]
      iframe
      ipureintro; exact hj
    · have hc := rangeIdx_end j ss.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = es.length := by omega
      subst hjl
      rw [List.take_length]
      try wp_auto
      -- the unknown fields, then the result
      wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
      try wp_auto
      iapply HΦ
      iframe HH HW HCr HCa HR HN HF HP HS HU HUs
      iintro -
      subst hrc
      rw [watchRespEnc_parts]
      simp only [List.append_assoc]
      iframe

end proof

end EtcdGrove
end Perennial
