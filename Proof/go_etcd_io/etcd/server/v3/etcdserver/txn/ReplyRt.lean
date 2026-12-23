/-
**The KV replies' runtime cells** (#81 route R-W, D5'; F1's fix, coordinator-E #81 7431743772): what the
server's own posts carry of a fresh `*pb.PutResponse` (and, later, `DeleteRangeResponse`,
`RangeResponse`) beside the shared read-only view (`txn.putResponseIs`, ...), never inside it (the shared
views are also derived on the client side from decoded messages, which hold no such cells): both levels'
hidden cells in protobuf's invariant (`pbMsg`, allocated with the literals, unknown fields nil) and the
nested key-values frozen as protobuf's `KeyValue` (`kvRoC`). With the header's owned ids
(`txn.respHdrOwn`), they make the reply the lent view `dispatch`'s deferred `proto.Size` takes
(`txn.putRespRt_lent`: `putRespLent`, `PbPutResponseLent.lean`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.KvPtrRoC
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Requests
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Write
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.InvRange
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseLent
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbReplyLent

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A fresh `*pb.PutResponse`'s runtime cells** (persistent; beside `txn.putResponseIs resp rev prev`):
both levels' hidden cells in protobuf's invariant, unknown fields nil, and its `PrevKv` frozen as
protobuf's `KeyValue` at the model's `prev` (nil for `none`). -/
def txn.putRespRt (resp : Loc) (prev : Option EtcdKv) : IProp GF :=
  iprop(pbMsg etcdserverpb.PutResponse resp [] ∗ ∃ h pk : Loc,
    resp.[etcdserverpb.PutResponse, go!"Header"] ↦□ h ∗ pbMsg etcdserverpb.ResponseHeader h [] ∗
    resp.[etcdserverpb.PutResponse, go!"PrevKv"] ↦□ pk ∗ optKv pk (prev.map mvcc.kvCOf))

instance txn.putRespRt_persistent (resp : Loc) (prev : Option EtcdKv) :
    Persistent (txn.putRespRt (GF := GF) resp prev) := by
  unfold txn.putRespRt; infer_instance

/-- **A fresh `*pb.DeleteRangeResponse`'s runtime cells** (persistent; beside
`txn.deleteRangeResponseIs resp rev n prevs`): both levels' hidden cells in protobuf's invariant, unknown
fields nil, and its `PrevKvs` frozen as protobuf's `KeyValue`s at the model's `prevs`. -/
def txn.delRangeRespRt (resp : Loc) (prevs : List EtcdKv) : IProp GF :=
  iprop(pbMsg etcdserverpb.DeleteRangeResponse resp [] ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
    resp.[etcdserverpb.DeleteRangeResponse, go!"Header"] ↦□ h ∗ pbMsg etcdserverpb.ResponseHeader h [] ∗
    resp.[etcdserverpb.DeleteRangeResponse, go!"PrevKvs"] ↦□ sl ∗ sl ↦*□ ps ∗
    [∗list] p;k ∈ ps;prevs.map mvcc.kvCOf, kvRoC p k)

instance txn.delRangeRespRt_persistent (resp : Loc) (prevs : List EtcdKv) :
    Persistent (txn.delRangeRespRt (GF := GF) resp prevs) := by
  unfold txn.delRangeRespRt; infer_instance

/-- **A fresh `*pb.RangeResponse`'s runtime cells** (persistent; beside `txn.rangeResponseIs`): both
levels' hidden cells in protobuf's invariant, unknown fields nil, and its `Kvs` frozen as protobuf's
`KeyValue`s (at some contents: the shared view gives the model's) with no unknown fields (#81 FIT (A) step 3a,
ledger 2026-12-06: what bounds the reply's size). -/
def txn.rangeRespRt (resp : Loc) : IProp GF :=
  iprop(pbMsg etcdserverpb.RangeResponse resp [] ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc) (cs : List KvC),
    resp.[etcdserverpb.RangeResponse, go!"Header"] ↦□ h ∗ pbMsg etcdserverpb.ResponseHeader h [] ∗
    resp.[etcdserverpb.RangeResponse, go!"Kvs"] ↦□ sl ∗ sl ↦*□ ps ∗
    ([∗list] p;k ∈ ps;cs, kvRoC p k) ∗ ⌜∀ k ∈ cs, k.uf = []⌝)

instance txn.rangeRespRt_persistent (resp : Loc) :
    Persistent (txn.rangeRespRt (GF := GF) resp) := by
  unfold txn.rangeRespRt; infer_instance

/-- **A range's runtime cells, if it answered** (`err = nil`: `txn.rangeRespRt`). -/
def txn.rangeRtIf (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ GoInterface.nil⌝ ∨ txn.rangeRespRt resp)

instance txn.rangeRtIf_persistent (resp : Loc) (err : GoInterface) :
    Persistent (txn.rangeRtIf (GF := GF) resp err) := by
  unfold txn.rangeRtIf; infer_instance

/-- **The apply thread's range reply, frozen** (persistent; `apply.rangeOutcomeIs`): if it answered, its
runtime cells and its header's four ids read-only. Nobody fills the header of a range the apply thread
answers (no caller of the apply path's `Range` holds its ids: the backend froze them), so the whole
reply is read-only from then on. -/
def txn.rangeRespFz (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ GoInterface.nil⌝ ∨ (txn.rangeRespRt resp ∗ ∃ (h : Loc) (c m t l : w64),
    resp.[etcdserverpb.RangeResponse, go!"Header"] ↦□ h ∗
    h.[etcdserverpb.ResponseHeader, go!"ClusterId"] ↦□ c ∗
    h.[etcdserverpb.ResponseHeader, go!"MemberId"] ↦□ m ∗
    h.[etcdserverpb.ResponseHeader, go!"RaftTerm"] ↦□ t ∗
    h.[etcdserverpb.ResponseHeader, go!"LeaderId"] ↦□ l))

instance txn.rangeRespFz_persistent (resp : Loc) (err : GoInterface) :
    Persistent (txn.rangeRespFz (GF := GF) resp err) := by
  unfold txn.rangeRespFz; infer_instance

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen key-value is read-only** (`kvRoC` at the model's content gives the shared `txn.kvIs`). -/
theorem txn.kvRoC_kvIs (p : Loc) (kv : EtcdKv) :
    kvRoC (GF := GF) p (mvcc.kvCOf kv) ⊢ txn.kvIs p kv := by
  unfold kvRoC kvCells kvFields txn.kvIs mvcc.kvCOf
  iintro ⟨%Hn, ⟨%ks, %vs, ⟨#H1, #H2, #H3, #H4, #H5, #H6⟩, #Hk, #Hv⟩, -, -⟩
  iexists ks, vs
  iframe H1 H2 H3 H4 H5 H6 Hk Hv
  ipureintro; exact Hn

/-- **A put's reply, lent** (the shared view, the runtime cells, the header's owned ids, as
`putRespLent` at full fractions for the ids, the revision read-only), with the way back to the ids. -/
theorem txn.putRespRt_lent (resp : Loc) (rev : w64) (prev : Option EtcdKv) :
    txn.putResponseIs (GF := GF) resp rev prev ∗ txn.putRespRt resp prev ∗
      txn.respHdrOwn (resp.[etcdserverpb.PutResponse, go!"Header"]) ⊢
    ∃ c : PutRespC, putRespLent resp (DFrac.own 1) DFrac.discard c ∗
      (putRespLent resp (DFrac.own 1) DFrac.discard c -∗
        txn.respHdrOwn (resp.[etcdserverpb.PutResponse, go!"Header"])) := by
  iintro ⟨#Hv, #Hrt, Hown⟩
  iunfold txn.putResponseIs at Hv
  icases Hv with ⟨%Hn, %h, %pk, #HH, %Hhn, #HR, #HP, -⟩
  iunfold txn.putRespRt at Hrt
  icases Hrt with ⟨#Hpb, %h2, %pk2, #HH2, #Hpbh, #HP2, #Hok⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH2
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP2
  subst e1 e2
  iunfold txn.respHdrOwn at Hown
  icases Hown with ⟨%h3, #HH3, -, %c0, %m0, %t0, %l0, H1, H2, H3, H4⟩
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH3
  subst e3
  iexists ⟨some ⟨c0, m0, rev, t0, l0, []⟩, prev.map mvcc.kvCOf, []⟩
  isplitl [H1 H2 H3 H4]
  · iunfold putRespLent
    isplitr
    · ipureintro; exact Hn
    isplitl
    · iexists h, pk
      iframe HH HP Hok
      simp only [optHdrLent, hdrLent, hdrFieldsQ]
      iframe Hpbh H1 H2 H3 H4 HR
      ipureintro; exact ⟨Hhn, ufWire_nil _⟩
    isplitr
    · iexact Hpb
    · ipureintro; exact ufWire_nil _
  · iintro Hl
    iunfold putRespLent at Hl
    icases Hl with ⟨-, ⟨%ph, %pk3, #HH', -, Hh, -⟩, -, -⟩
    ihave %e' := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    subst e'
    simp only [optHdrLent, hdrLent, hdrFieldsQ]
    icases Hh with ⟨-, ⟨H1, H2, -, H4, H5⟩, -, -⟩
    iunfold txn.respHdrOwn
    iexists h
    iframe HH
    isplitr
    · ipureintro; exact Hhn
    iexists _, _, _, _
    iframe H1 H2 H4 H5

namespace txn
open mvcc

/-- **Frozen key-values are read-only** (the shared `kvsIs`). -/
theorem kvsRoC_kvsIs : ∀ (ps : List Loc) (sel : List EtcdKv),
    ([∗list] p;k ∈ ps;sel.map mvcc.kvCOf, kvRoC (GF := GF) p k) ⊢ kvsIs ps sel
  | [], [] => by
    iintro -
    unfold kvsIs
    isplitl []
    · ipureintro; rfl
    imodintro
    iintro %i %q %w %Hq
    simp at Hq
  | p :: ps, v :: vs => by
    have ih := kvsRoC_kvsIs ps vs
    simp only [List.map_cons]
    iintro ⟨#Hp, Ht⟩
    ihave #Hk := txn.kvRoC_kvIs p v $$ Hp
    ihave #Ht := ih $$ Ht
    unfold kvsIs
    icases Ht with ⟨%Hl, #Ht⟩
    isplitl []
    · ipureintro; simp [Hl]
    imodintro
    iintro %i %q %w %Hq %Hw
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at Hq Hw
      subst Hq Hw
      iexact Hk
    | succ i =>
      simp only [List.getElem?_cons_succ] at Hq Hw
      iapply Ht $$ %i %q %w %Hq %Hw
  | [], _ :: _ => by
    iintro H
    ihave %h := BigSepL2.bigSepL2_length $$ H
    simp at h
  | _ :: _, [] => by
    iintro H
    ihave %h := BigSepL2.bigSepL2_length $$ H
    simp at h

section mvccSem
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- **The fresh key-values of a range read, one per answer, frozen** (`kvPtrIs_roC` of each; as
`zip_kvsIs`). -/
theorem zip_kvsRoC (log : Log) (st : List EtcdKv) (E : CoPset) :
    ∀ (ps : List Loc) (answers : List (GoString × Rev × w64 × w64)) (sel : List EtcdKv),
    List.Forall₂ (AnsKv log st) answers sel → ps.length = answers.length →
    ([∗list] pa ∈ ps.zip answers, ∃ kv : EtcdKv, ⌜findKey pa.2.1 st = some kv⌝ ∗
        kvPtrIs (GF := GF) true pa.1 kv) ⊢ |={E}=> [∗list] p;k ∈ ps;sel.map mvcc.kvCOf, kvRoC p k
  | [], _, _, .nil, _ => by
    iintro -
    imodintro
    simp only [List.map_nil]
    iapply BigSepL2.bigSepL2_nil.2; itrivial
  | p :: ps, a :: ans, v :: vs, .cons hav t, hlen => by
    have ih := zip_kvsRoC log st E ps ans vs t (by simpa using hlen)
    simp only [List.zip_cons_cons, List.map_cons]
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨%kv, %Hkv, Hp⟩, Ht⟩
    have hkv : kv = v := by have := hav.1; rw [Hkv] at this; exact Option.some.inj this
    subst hkv
    imod mvcc.kvPtrIs_roC p kv E $$ Hp with #Hp
    imod ih $$ Ht with Ht
    imodintro
    iframe Hp Ht
  | [], _ :: _, _, .cons _ _, hlen => by simp at hlen
  | _ :: _, [], _, .nil, hlen => by simp at hlen

/-- **A full range read, its key-values frozen** (`rangeOutcome_sel`, with `kvRoC` of each in place of
the read-only views, which `kvsRoC_kvsIs` gives back). -/
theorem rangeOutcome_selRoC (r : Loc) (err : GoInterface) (kind : mvcc.api.MTxn) (endNil : Bool)
    (k e : GoString) (ro : go_etcd_io.etcd.server.v3.storage.mvcc.RangeOptions) (hok : KindOk kind)
    (hro : ro.Rev' = W64 0 ∧ ro.Limit' = W64 0 ∧ ro.CountOnly' = false ∧ ro.FastKeysOnly' = false)
    (E : CoPset) :
    rangeOutcome (GF := GF) r err kind.readLog kind.readRev endNil k e ro ⊢ |={E}=>
      (⌜r = null ∧ err ≠ GoInterface.nil⌝ ∨
       (⌜err = GoInterface.nil⌝ ∗ ∃ (kvs : GoSlice) (rev cnt : w64) (ps : List Loc),
          r ↦ ({ KVs' := kvs, Rev' := rev, Count' := cnt } :
            go_etcd_io.etcd.server.v3.storage.mvcc.RangeResult) ∗ kvs ↦* ps ∗
          [∗list] p;k ∈ ps;(srvSel (kindState kind) endNil k e).map mvcc.kvCOf, kvRoC p k)) := by
  obtain ⟨hok, h0, hlt⟩ := hok
  obtain ⟨hrev, hlim, hco, hfk⟩ := hro
  have h00 : sint.Z (W64 0 : w64) = 0 := by decide
  have hRR : rangeRev kind.readRev ro.Rev' = kind.readRev := by
    unfold rangeRev; rw [hrev, h00]; simp
  have hans := rangeAnswers_stateAt kind.readLog hok endNil k e (sint.nat kind.readRev)
    (by show (sint.Z kind.readRev).toNat < 2 ^ 63; have := hok.len; omega)
  rw [W64_sint_nat _ h0] at hans
  unfold rangeOutcome
  iintro (⟨%Hlt, -, -⟩ | ⟨-, -, %Hn, #He⟩ | ⟨-, %Herr, H⟩)
  · rw [hrev, h00] at Hlt; omega
  · ihave %He' := mvcc.rangeKeysErr_ne_nil err $$ He
    imodintro; ileft; ipureintro; exact ⟨Hn, He'⟩
  rw [hco, hfk, hRR, hlim, rangeTaken_nonpos _ _ _ _ _ _ (by rw [h00]; omega)]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
  icases H with ⟨%kvs, Hr, Hkvs⟩
  unfold rangeKvs
  icases Hkvs with ⟨%ps, Hps, %Hlen, Hzip⟩
  imod zip_kvsRoC _ _ E ps _ _ hans Hlen $$ Hzip with Hk
  imodintro
  iright
  isplitl []
  · ipureintro; exact Herr
  iexists kvs, kind.readRev, _, ps
  iframe Hr Hps
  unfold kindState
  iexact Hk

end mvccSem

end txn

/-- **A delete's reply, lent** (as `txn.putRespRt_lent`: `delRangeRespLent`), with the way back to the
ids. -/
theorem txn.delRangeRespRt_lent (resp : Loc) (rev : w64) (n : Nat) (prevs : List EtcdKv) :
    txn.deleteRangeResponseIs (GF := GF) resp rev n prevs ∗ txn.delRangeRespRt resp prevs ∗
      txn.respHdrOwn (resp.[etcdserverpb.DeleteRangeResponse, go!"Header"]) ⊢
    ∃ c : DelRangeRespC, delRangeRespLent resp (DFrac.own 1) DFrac.discard c ∗
      (delRangeRespLent resp (DFrac.own 1) DFrac.discard c -∗
        txn.respHdrOwn (resp.[etcdserverpb.DeleteRangeResponse, go!"Header"])) := by
  iintro ⟨#Hv, #Hrt, Hown⟩
  iunfold txn.deleteRangeResponseIs at Hv
  icases Hv with ⟨%Hn, %h, %sl, %ps, #HH, %Hhn, #HR, #HD, #HS, #HL, -⟩
  iunfold txn.delRangeRespRt at Hrt
  icases Hrt with ⟨#Hpb, %h2, %sl2, %ps2, #HH2, #Hpbh, #HS2, #HL2, #Hok⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH2
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HS HS2
  subst e1 e2
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ HL HL2
  subst e4
  iunfold txn.respHdrOwn at Hown
  icases Hown with ⟨%h3, #HH3, -, %c0, %m0, %t0, %l0, H1, H2, H3, H4⟩
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH3
  subst e3
  iexists ⟨some ⟨c0, m0, rev, t0, l0, []⟩, W64 (n : Int), prevs.map mvcc.kvCOf, []⟩
  isplitl [H1 H2 H3 H4]
  · iunfold delRangeRespLent
    iunfold delRangeRespSubsLent
    isplitr
    · ipureintro; exact Hn
    isplitl
    · iexists h, sl, ps
      iframe HH HD HS HL Hok
      simp only [optHdrLent, hdrLent, hdrFieldsQ]
      iframe Hpbh H1 H2 H3 H4 HR
      ipureintro; exact ⟨Hhn, ufWire_nil _⟩
    isplitr
    · iexact Hpb
    · ipureintro; exact ufWire_nil _
  · iintro Hl
    iunfold delRangeRespLent at Hl
    iunfold delRangeRespSubsLent at Hl
    icases Hl with ⟨-, ⟨%ph, %ss, %ps3, #HH', -, -, -, Hh, -⟩, -, -⟩
    ihave %e' := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    subst e'
    simp only [optHdrLent, hdrLent, hdrFieldsQ]
    icases Hh with ⟨-, ⟨H1, H2, -, H4, H5⟩, -, -⟩
    iunfold txn.respHdrOwn
    iexists h
    iframe HH
    isplitr
    · ipureintro; exact Hhn
    iexists _, _, _, _
    iframe H1 H2 H4 H5

/-- **Owned fresh key-values, frozen** (`kvPtrIs_roC` of each). -/
theorem txn.kvsAt_roC (E : CoPset) : ∀ (l : List (Loc × EtcdKv)),
    txn.kvsAt (GF := GF) l ⊢ |={E}=>
      [∗list] p;k ∈ l.map Prod.fst;(l.map Prod.snd).map mvcc.kvCOf, kvRoC p k
  | [] => by
    iintro -
    imodintro
    simp only [List.map_nil]
    iapply BigSepL2.bigSepL2_nil.2; itrivial
  | x :: l => by
    have ih := txn.kvsAt_roC E l
    iintro H
    icases (txn.kvsAt_cons _ _).1 $$ H with ⟨Hx, H⟩
    imod mvcc.kvPtrIs_roC x.1 x.2 E $$ Hx with #Hx
    imod ih $$ H with H
    imodintro
    simp only [List.map_cons]
    iframe Hx H

/-- **The apply thread freezes a range's reply** (its header's ids made read-only). -/
theorem txn.rangeRespFz_intro (resp : Loc) (err : GoInterface) :
    txn.rangeHdr (GF := GF) resp err ∗ txn.rangeRtIf resp err ⊢ |==> txn.rangeRespFz resp err := by
  iintro ⟨Hh, #Hrt⟩
  iunfold txn.rangeRtIf at Hrt
  iunfold txn.rangeRespFz
  icases Hrt with (%He | #Hrt)
  · imodintro; ileft; ipureintro; exact He
  by_cases he : err = GoInterface.nil
  · iunfold txn.rangeHdr at Hh
    ihave Hh := Hh $$ %he
    iunfold txn.respHdrOwn at Hh
    icases Hh with ⟨%h, #HH, -, %c, %m, %t, %l, H1, H2, H3, H4⟩
    ipersist H1
    ipersist H2
    ipersist H3
    ipersist H4
    imodintro
    iright
    iframe Hrt
    iexists h, c, m, t, l
    iframe HH H1 H2 H3 H4
  · imodintro; ileft; ipureintro; exact he

/-- **The apply thread's range reply, lent to `proto.Size`** (`rangeRespLent` at discarded fractions:
nothing to give back). -/
theorem txn.rangeRespFz_lent (resp : Loc) (rev : w64) (kvs : List EtcdKv) (more : Bool) (count : w64) :
    txn.rangeResponseIs (GF := GF) resp rev kvs more count ∗ txn.rangeRespFz resp GoInterface.nil ⊢
    ∃ c : RangeRespC, rangeRespLent resp DFrac.discard DFrac.discard c := by
  iintro ⟨#Hv, #Hfz⟩
  iunfold txn.rangeRespFz at Hfz
  icases Hfz with (%He | ⟨#Hrt, %h4, %c0, %m0, %t0, %l0, #HH4, #H1, #H2, #H3, #H4⟩)
  · exact absurd rfl He
  iunfold txn.rangeResponseIs at Hv
  icases Hv with ⟨%Hn, %h, %sl, %ps, #HH, %Hhn, #HR, #HS, #HL, -, #HM, #HC⟩
  iunfold txn.rangeRespRt at Hrt
  icases Hrt with ⟨#Hpb, %h2, %sl2, %ps2, %cs, #HH2, #Hpbh, #HS2, #HL2, #Hok, -⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH2
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HS HS2
  subst e1 e2
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ HL HL2
  subst e4
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH4
  subst e3
  iexists ⟨some ⟨c0, m0, rev, t0, l0, []⟩, cs, more, count, []⟩
  iunfold rangeRespLent
  iunfold rangeRespSubsLent
  isplitr
  · ipureintro; exact Hn
  isplitl
  · iexists h, sl, ps
    iframe HH HS HL HM HC Hok
    simp only [optHdrLent, hdrLent, hdrFieldsQ]
    iframe Hpbh H1 H2 H3 H4 HR
    ipureintro; exact ⟨Hhn, ufWire_nil _⟩
  isplitr
  · iexact Hpb
  · ipureintro; exact ufWire_nil _

/-- **A range's reply, lent** (as `txn.putRespRt_lent`: `rangeRespLent`), with the way back to the ids. -/
theorem txn.rangeRespRt_lent (resp : Loc) (rev : w64) (kvs : List EtcdKv) (more : Bool) (count : w64) :
    txn.rangeResponseIs (GF := GF) resp rev kvs more count ∗ txn.rangeRespRt resp ∗
      txn.respHdrOwn (resp.[etcdserverpb.RangeResponse, go!"Header"]) ⊢
    ∃ c : RangeRespC, rangeRespLent resp (DFrac.own 1) DFrac.discard c ∗
      (rangeRespLent resp (DFrac.own 1) DFrac.discard c -∗
        txn.respHdrOwn (resp.[etcdserverpb.RangeResponse, go!"Header"])) := by
  iintro ⟨#Hv, #Hrt, Hown⟩
  iunfold txn.rangeResponseIs at Hv
  icases Hv with ⟨%Hn, %h, %sl, %ps, #HH, %Hhn, #HR, #HS, #HL, -, #HM, #HC⟩
  iunfold txn.rangeRespRt at Hrt
  icases Hrt with ⟨#Hpb, %h2, %sl2, %ps2, %cs, #HH2, #Hpbh, #HS2, #HL2, #Hok, -⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH2
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HS HS2
  subst e1 e2
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ HL HL2
  subst e4
  iunfold txn.respHdrOwn at Hown
  icases Hown with ⟨%h3, #HH3, -, %c0, %m0, %t0, %l0, H1, H2, H3, H4⟩
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH3
  subst e3
  iexists ⟨some ⟨c0, m0, rev, t0, l0, []⟩, cs, more, count, []⟩
  isplitl [H1 H2 H3 H4]
  · iunfold rangeRespLent
    iunfold rangeRespSubsLent
    isplitr
    · ipureintro; exact Hn
    isplitl
    · iexists h, sl, ps
      iframe HH HS HL HM HC Hok
      simp only [optHdrLent, hdrLent, hdrFieldsQ]
      iframe Hpbh H1 H2 H3 H4 HR
      ipureintro; exact ⟨Hhn, ufWire_nil _⟩
    isplitr
    · iexact Hpb
    · ipureintro; exact ufWire_nil _
  · iintro Hl
    iunfold rangeRespLent at Hl
    iunfold rangeRespSubsLent at Hl
    icases Hl with ⟨-, ⟨%ph, %ss, %ps3, #HH', -, -, -, -, Hh, -⟩, -, -⟩
    ihave %e' := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    subst e'
    simp only [optHdrLent, hdrLent, hdrFieldsQ]
    icases Hh with ⟨-, ⟨H1, H2, -, H4, H5⟩, -, -⟩
    iunfold txn.respHdrOwn
    iexists h
    iframe HH
    isplitr
    · ipureintro; exact Hhn
    iexists _, _, _, _
    iframe H1 H2 H4 H5

end lemmas

end EtcdGrove
end Perennial
