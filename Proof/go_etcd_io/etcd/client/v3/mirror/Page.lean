/-
Lean-first (no Rocq counterpart).

# `SyncBase`'s pages (#102 item 8, 2026-12-22)

`SyncBase` reads the prefix from a start key with `WithLimit(1000)`, `WithRev(rev)`, `WithSort(SortByKey, SortAscend)`
and the prefix's range end (`mirrorGs`); `mirror_page`: such an answer is the first page of the scope from the start
key, and, if there is more, the scope from the last key and `"\x00"` is the rest. `wp_mirror_get`: the client's promoted
`Get`, its reply frozen but for its keys' spare capacity.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.mirror.Defs
public import Spec.go_etcd_io.etcd.client.v3.kv__GetO
public import Proof.go_etcd_io.etcd.client.v3.InvOpLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mirror

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver client

/-- **`SyncBase`'s options**, at the revision `rev`. -/
def mirrorGs (p : GoString) (rev : w64) : List (OpFull → OpFull) :=
  [withLimitM (W64 1000), withRevM rev, withSortM (W64 0) (W64 1)] ++
    if p = [] then [withFromKeyM] else [withRangeM (prefixRangeEnd p)]

theorem rangeWireOf_mirror [GooseExts] (p st : GoString) (rev : w64) (hst : st ≠ []) :
    rangeWireOf (opGetModel st (mirrorGs p rev)) = k8s.pageOp p st rev (W64 1000) := by
  unfold mirrorGs
  by_cases hp : p = []
  · subst hp
    simp only [↓reduceIte]
    simp [rangeWireOf, opGetModel, opFold, withLimitM, withRevM, withSortM, withFromKeyM, OpFull.getInit, OpFull.newOp,
      OpModel.zero, sortOrderWire, sortTargetWire, hst, prefixRangeEnd]
    try rfl
  · simp only [hp, ↓reduceIte]
    simp [rangeWireOf, opGetModel, opFold, withLimitM, withRevM, withSortM, withRangeM, OpFull.getInit, OpFull.newOp,
      OpModel.zero, sortOrderWire, sortTargetWire]
    try rfl

/-- **A page** (see the file header). -/
theorem mirror_page [GooseExts] (p st : GoString) (rev : w64) (s : KVStore) (kvs : List EtcdKv) (more : Bool)
    (hst : p <+: st) (h0 : st ≠ [])
    (h : txn.srvRangeOk (rangeWireOf (opGetModel st (mirrorGs p rev))) s.kvs kvs more) :
    (more = false → k8s.fromL s p true st = kvs) ∧
    (more = true → ∃ kv, kvs.getLast? = some kv ∧ kv ∈ s.kvs ∧ p <+: kv.key ∧
      k8s.fromL s p true st = kvs ++ k8s.fromL s p true (kv.key ++ [W8 0])) := by
  rw [rangeWireOf_mirror p st rev h0] at h
  have h1 := (k8s.srvRangeOk_page p st rev (W64 1000) s kvs more hst (by decide) h).1
  have h2 := k8s.srvRangeOk_page_more p st rev (W64 1000) s kvs more hst (by decide) (by decide) h
  have hl : k8s.limN (W64 1000) = 1000 := by decide
  have hn : sint.nat (W64 1000) = 1000 := by decide
  rw [k8s.pageKvsL_eq, hl] at h1
  rw [hn] at h2
  have h1' : kvs = (k8s.fromL s p true st).take 1000 := h1
  constructor
  · intro hm
    rw [hm] at h2
    have := of_decide_eq_false h2.symm
    rw [h1', List.take_of_length_le (by omega)]
  · intro hm
    rw [hm] at h2
    have hlt := of_decide_eq_true h2.symm
    obtain ⟨kv, hkv, hnext⟩ := k8s.syncNext s p st 1000 (by omega) hlt
    have hmem : kv ∈ k8s.fromL s p true st := List.mem_of_mem_take (List.mem_of_getLast? hkv)
    unfold k8s.fromL at hmem
    obtain ⟨hs, hsc⟩ := List.mem_filter.1 hmem
    refine ⟨kv, h1' ▸ hkv, hs, ?_, ?_⟩
    · simp only [k8s.kInScope, ↓reduceIte, Bool.and_eq_true] at hsc
      exact of_decide_eq_true hsc.1
    · rw [hnext, h1', List.take_append_drop]

/-- A page's request fits a gRPC message. -/
theorem mirror_opSizeOk (p st : GoString) (rev : w64) (hp : p.length ≤ etcdKeyMax) (hst : st.length ≤ etcdKeyMax + 1) :
    opSizeOk (opGetModel st (mirrorGs p rev)) := by
  have hE : (prefixRangeEnd p).length ≤ etcdKeyMax + 1 := by
    have := prefixRangeEnd_length_le p
    omega
  refine opSizeOk_opGetModel (K := etcdKeyMax + 1) (E := etcdKeyMax + 1) (V := 0) ?_ hst (by decide)
  unfold mirrorGs
  refine optsKeep_append (optsKeep_cons (withLimitM_keep _) (optsKeep_cons (withRevM_keep _)
    (optsKeep_cons (withSortM_keep _ _) (optsKeep_nil _ _ _)))) ?_
  split
  · exact optsKeep_cons (withFromKeyM_keep (by decide) (by decide)) (optsKeep_nil _ _ _)
  · exact optsKeep_cons (withRangeM_keep hE) (optsKeep_nil _ _ _)

theorem mirrorGs_ok (p st : GoString) (rev : w64) :
    ¬ opGetPanics (mirrorGs p rev) ∧ (opGetModel st (mirrorGs p rev)).t = W64 1 := by
  unfold mirrorGs opGetPanics opGetModel
  split <;> simp [opFold, withLimitM, withRevM, withSortM, withFromKeyM, withRangeM, OpFull.getInit, OpFull.newOp]

/-- The keys of a state a `Get` read are short. -/
theorem kvLogOk_at_keys {σ : KVState} (h : kvLogOk σ) (r : Nat) (hr : r ≤ σ.rev) :
    ∀ v ∈ (σ.at r).kvs, v.key.length ≤ etcdKeyMax := by
  have hk := kvLogOk_keys h
  have he : σ = kvStateOf σ.log σ.leases := h.1
  have hl := (kvLogOk_log h).2.2.2
  rw [he, kvStateOf_at_kvs _ _ (by omega)]
  exact mvcc.stateAt_keys hk r

/-- **What a page's answer says**, at the revision `R` asked: the scope from the start key `st` in the store at `R` is
the answer's key-values, then, if there is more, the scope from its last key and `"\x00"`. -/
def pageAns [GooseExts] (p st : GoString) (R : w64) (σ : KVState) (m : RangeRespM) : Prop :=
  sint.Z R ≤ (σ.rev : Int) ∧ kvRevFits σ.rev ∧
    (m.more = false → k8s.fromL (σ.at (sint.nat R)) p true st = m.kvs) ∧
    (m.more = true → ∃ kv, m.kvs.getLast? = some kv ∧ kv.key.length ≤ etcdKeyMax ∧ p <+: kv.key ∧
      k8s.fromL (σ.at (sint.nat R)) p true st = m.kvs ++ k8s.fromL (σ.at (sint.nat R)) p true (kv.key ++ [W8 0]))

theorem pageAns_of [GooseExts] (p st : GoString) (R : w64) (σ : KVState) (m : RangeRespM) (hR : 1 ≤ sint.Z R)
    (hst : p <+: st) (h0 : st ≠ [])
    (h1 : sint.Z (rangeWireOf (opGetModel st (mirrorGs p R))).base.rev ≤ (σ.rev : Int))
    (h2 : txn.srvRangeOk (rangeWireOf (opGetModel st (mirrorGs p R)))
      (σ.at (σ.readRev (rangeWireOf (opGetModel st (mirrorGs p R))).base.rev)).kvs m.kvs m.more)
    (hf : kvRevFits σ.rev) (hl : kvLogOk σ) : pageAns p st R σ m := by
  have hr : (rangeWireOf (opGetModel st (mirrorGs p R))).base.rev = R := by rw [rangeWireOf_mirror p st R h0]; rfl
  rw [hr] at h1 h2
  have hrr : σ.readRev R = sint.nat R := by unfold KVState.readRev; rw [if_neg (by omega)]
  rw [hrr] at h2
  obtain ⟨ha, hb⟩ := mirror_page p st R (σ.at (sint.nat R)) m.kvs m.more hst h0 h2
  refine ⟨h1, hf, ha, fun hm => ?_⟩
  obtain ⟨kv, hk, hmem, hp, he⟩ := hb hm
  exact ⟨kv, hk, kvLogOk_at_keys hl _ (by word) kv hmem, hp, he⟩

section calls
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- A reply's header revision and `More`. -/
theorem rangeRespMsg_hdr (l : Loc) (m : RangeRespM) :
    rangeRespMsg (GF := GF) l m ⊢ ⌜l ≠ null⌝ ∗
      (∃ h : Loc, structFieldRef etcdserverpb.RangeResponse go!"Header" l ↦□ h ∗
        structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ m.hdr.revision) ∗
      structFieldRef etcdserverpb.RangeResponse go!"More" l ↦□ m.more := by
  unfold rangeRespMsg hdrFull
  iintro ⟨%Hnn, %h, %sl, %ps, #HH, ⟨-, -, -, #Hr, -⟩, -, -, -, #HM, -⟩
  isplitr
  · ipureintro; exact Hnn
  iframe HM
  iexists h
  iframe #

/-- **A reply's last key**, with the spare capacity of its slice. -/
theorem rangeRespMsg_last (l : Loc) (m : RangeRespM) (kv : EtcdKv) (hl : m.kvs.getLast? = some kv) :
    rangeRespMsg (GF := GF) l m ∗ rangeRespKeyCaps l ⊢
      ∃ (sl : GoSlice) (ps : List Loc) (p : Loc) (ksl : GoSlice),
        structFieldRef etcdserverpb.RangeResponse go!"Kvs" l ↦□ sl ∗ sl ↦*□ ps ∗
        ⌜1 ≤ ps.length ∧ ps[ps.length - 1]? = some p⌝ ∗
        structFieldRef mvccpb.KeyValue go!"Key" p ↦□ ksl ∗ ksl ↦*□ kv.key ∗ ownSliceCap w8 ksl (DFrac.own 1) := by
  unfold rangeRespMsg rangeRespKeyCaps txn.kvsIs
  iintro ⟨⟨%Hnn, %h, %sl, %ps, -, -, #HK, #Hsl, ⟨%Hlen, #Hkvs⟩, -⟩, %sl', %ps', #HK', #Hsl', Hcaps⟩
  ihave %he := typedPointsto_agree_wand _ _ _ _ _ $$ HK HK'
  subst he
  ihave %he := ownSlice_agree _ _ _ _ _ $$ Hsl Hsl'
  subst he
  have hk : m.kvs[m.kvs.length - 1]? = some kv := by rw [← List.getLast?_eq_getElem?]; exact hl
  have h1 : 1 ≤ m.kvs.length := by
    cases hc : m.kvs with
    | nil => rw [hc] at hl; simp at hl
    | cons a b => simp
  have hp : ∃ p, ps[ps.length - 1]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨p, hp⟩ := hp
  ispecialize Hkvs $$ %(ps.length - 1) %p %kv %hp %(by rw [Hlen]; exact hk)
  iunfold txn.kvIs at Hkvs
  icases Hkvs with ⟨%ksl, %vs, #Hf, #Hks, -⟩
  icases BigSepL.bigSepL_lookup_acc hp $$ Hcaps with ⟨Hc, -⟩
  iunfold kvKeyCap at Hc
  icases Hc with ⟨%ksl', #Hf', Hcap⟩
  ihave %he := typedPointsto_agree_wand _ _ _ _ _ $$ Hf Hf'
  subst he
  iexists sl, ps, p, ksl
  iframe HK Hsl Hf Hks Hcap
  ipureintro
  exact ⟨by omega, hp⟩

/-- `SyncBase`'s option slice: a limit, a revision and a last option, called at will, and the sort option, whose
closure needs `Rs`. -/
theorem mirrorOpts (sl : GoSlice) (f0 f1 f2 f3 : GoFunc) (g0 g1 g2 g3 : OpFull → OpFull) (Rs : IProp GF) :
    ⊢ optSpec (GF := GF) f0 g0 -∗ optSpec f1 g1 -∗ optSpecRes f2 g2 Rs -∗ optSpec f3 g3 -∗
      sl ↦*□ [f0, f1, f2, f3] -∗ optsAtRes sl ([g0, g1, g2] ++ [g3]) Rs := by
  iintro #H0 #H1 #H2 #H3 #Hsl
  unfold optsAtRes
  iexists [f0, f1, f2, f3]
  iframe Hsl
  isplitr
  · ipureintro; rfl
  imodintro
  iintro %i %f %g %Hf %Hg
  simp only [List.cons_append, List.nil_append] at Hg
  rcases i with _ | _ | _ | _ | i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at Hf Hg
    subst Hf Hg
    iapply optSpec_res $$ H0
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at Hf Hg
    subst Hf Hg
    iapply optSpec_res $$ H1
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at Hf Hg
    subst Hf Hg
    iexact H2
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at Hf Hg
    subst Hf Hg
    iapply optSpec_res $$ H3
  · simp at Hf

/-- **The client's `Get`**, linearizable, with a read `Q`: the server's selection at the revision asked. -/
theorem wp_mirror_get (wp_Get : kv.Get.specO (GF := GF) (hG := hG)) (cl : Loc) (γk : KVNames) (dup : Bool)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (key : GoString)
    (opts_sl : GoSlice) (opts : List (OpFull → OpFull)) (R : IProp GF) (Q : KVState → IProp GF)
    (hp : ¬ opGetPanics opts ∧ (opGetModel key opts).t = W64 1)
    (hser : (rangeWireOf (opGetModel key opts)).base.serializable = false)
    (hsz : opSizeOk (opGetModel key opts)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
        mirrorClient cl γk dup ∗ ctxOk ctx cd ∗ ctxErrClient ctx cd ∗ optsAtRes opts_sl opts R ∗ R ∗
        sortNamesOk ∗ kvReadAu γk Q }}
      (App (App (App (Val (cl @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty @!!
          go!"Get")) (Val #(GoInterface.ok ctx))) (Val #key)) (Val #opts_sl))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ R ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ (m : RangeRespM) (σ : KVState), rangeRespMsg resp m ∗ rangeRespKeyCaps resp ∗
            □ Q σ ∗
            ⌜sint.Z (rangeWireOf (opGetModel key opts)).base.rev ≤ (σ.rev : Int) ∧
              txn.srvRangeOk (rangeWireOf (opGetModel key opts))
                (σ.at (σ.readRev (rangeWireOf (opGetModel key opts)).base.rev)).kvs m.kvs m.more ∧
              m.hdr.revision = W64 (σ.rev : Int) ∧ kvRevFits σ.rev ∧ kvLogOk σ⌝) ∨
          ⌜err ≠ GoInterface.nil⌝) }} := by
  iintro %Φ ⟨#Pc, Hlt, #Hkc, #Hctx, #Hce, #Hopts, HR, #Hsort, #Hau⟩ HΦ
  iunfold mirrorClient at Hkc
  icases Hkc with ⟨%api, #Hkvf, #Hkv⟩
  rw [go_etcd_io.etcd.client.v3.Client.TypeAssumptions.ptr_Get_unfold.method_unfold]
  wp_pures
  iapply wp_fupd
  wp_auto
  ihave #HkvW := isKv_W api γk none dup $$ Hkv
  wp_apply (wp_Get api γk none dup ctx cd key opts_sl opts R Q) $$ [Hlt HR]
    as %resp %err ⟨Hlt, HR, Hout⟩
  · iframe Hlt HR
    iframe #
    isplitl []
    · unfold sortNamesIf; split
      · iexact Hsort
      · itrivial
    isplitl []
    · ipureintro; exact hp
    isplitl []
    · imodintro
      iright
      isplitl []
      · ipureintro; exact hser
      iunfold kvReadAu at Hau
      iunfold kvAu at Hau
      iexact Hau
    ipureintro; exact hsz
  icases Hout with (⟨%Herr, %m, %σ, Hm, #HQ, %Hs⟩ | ⟨%Herr, -⟩)
  · have hser' : (opGetModel key opts).base.serializable = false := by
      first
      | exact hser
      | simpa [rangeWireOf] using hser
    try isimp only [hser, hser', Bool.false_eq_true, ↓reduceIte] at HQ
    imod rangeRespMsgO_freeze _ _ $$ Hm with ⟨#Hm, Hcaps⟩
    imodintro
    iapply HΦ
    iframe Hlt HR
    ileft
    isplitl []
    · ipureintro; exact Herr
    iexists m, σ
    iframe Hm Hcaps HQ
    ipureintro
    exact ⟨Hs.1, Hs.2.1, Hs.2.2.2.1, Hs.2.2.2.2.1, Hs.2.2.2.2.2⟩
  · imodintro
    iapply HΦ
    iframe Hlt HR
    iright
    ipureintro; exact Herr.1

end calls

end mirror
end EtcdGrove
end Perennial
