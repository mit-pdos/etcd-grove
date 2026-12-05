/-
**A decoded `InternalRaftRequest` holds its request** (#37 IRR step 2a-ii, 2026-12-05): the bridge from the decoded
message, before its final freeze (`irrDecSt`, `InternalRaftRequest.PbModelUnmarshal.specDec`'s post), to the apply
package's `internalRaftRequestIs` of its content read as the model (`irrOfC`), for a content the model holds
(`irrRepr`) whose unknown fields are as the decoder leaves them (`irrUfValid`): `irrDecSt_is`, which
`pbutil.MustUnmarshalMessage`'s `InternalRaftRequest` case applies.

Why from the decoding state and not from the frozen object (`irrOwnC`): three of the request predicates name an
invariant of their own on a sub-message's size cache (`txn.putRequestIs`, `auth.userOptsIs` inside
`authUserAddIs`, `auth.ownPermW` inside `authRoleGrantPermissionIs`), which protobuf's `pbMsg` invariant of a frozen
object cannot give; from the decoding state, where every sub-message is owned whole (`PutRequest`s inside a
transaction too), each such cache goes into the predicate's own invariant. The other cells are persisted.

An empty `RangeEnd` (and `Key`) of a decoded `RangeRequest`, `DeleteRangeRequest` or `Compare` is `nil`: its decoding
state holds the field as `bytesNilOwn` (`pbcodec.CopyBytesOrNil`), which gives the predicates' `esl = slice.nil ∨
e ≠ []` and, through `txn.rangeEndOf_ok`, the range end as decoded (`rangeOfC`, `delOfC`, `cmpOfC`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbInternalRaftRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace apply

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

/-! ## Pure facts -/

/-- A key the model holds (`keyFits`), held by a slice: the predicates' bound on the slice's length. -/
theorem keyLen_ok {s : GoSlice} {k : List w8} (h : k.length = sint.nat s.len ∧ 0 ≤ sint.Z s.len)
    (hk : keyFits k) : sint.Z s.len < 2 ^ 63 - 1 := by
  obtain ⟨h1, h2⟩ := h
  unfold keyFits at hk
  have e : sint.nat s.len = (sint.Z s.len).toNat := rfl
  rw [e] at h1
  generalize sint.Z s.len = n at h1 h2 ⊢
  omega

/-- A decoded `bytes` field: `nil`, or not empty. -/
theorem nil_or_ne {s : GoSlice} {xs : List w8} (h : xs = [] → s = slice.nil) :
    s = slice.nil ∨ xs ≠ [] := by
  by_cases hx : xs = []
  · exact Or.inl (h hx)
  · exact Or.inr hx

/-- The range end of a decoded `bytes` field, as the server reads it, is its contents. -/
theorem rangeEndOf_dec {s : GoSlice} {xs : List w8} (hl : xs.length = sint.nat s.len ∧ 0 ≤ sint.Z s.len)
    (h : xs = [] → s = slice.nil) : txn.rangeEndOf s xs = xs :=
  txn.rangeEndOf_ok s xs hl.1 (nil_or_ne h)

theorem cmpOpOfCode_code (n : w32) (h : uint.Z n < 4) : (cmpOpOfCode n).code = n := by
  unfold cmpOpOfCode
  by_cases h1 : n = W32 1
  · simp [h1, CmpOp.code]
  by_cases h2 : n = W32 2
  · simp [h2, CmpOp.code]
  by_cases h3 : n = W32 3
  · simp [h3, CmpOp.code]
  simp only [h1, h2, h3, ite_false, CmpOp.code]
  word

theorem cmpTargetOfCode_code (n : w32) (h : uint.Z n < 5) : (cmpTargetOfCode n).code = n := by
  unfold cmpTargetOfCode
  by_cases h1 : n = W32 1
  · simp [h1, CmpTarget.code]
  by_cases h2 : n = W32 2
  · simp [h2, CmpTarget.code]
  by_cases h3 : n = W32 3
  · simp [h3, CmpTarget.code]
  by_cases h4 : n = W32 4
  · simp [h4, CmpTarget.code]
  simp only [h1, h2, h3, h4, ite_false, CmpTarget.code]
  word

section bridge
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ## The KV requests -/

/-- **A decoded `RangeRequest` holds its get.** -/
theorem rangeReqDecSt_is (l : Loc) (r : RangeReqC) (hk : keyFits r.key) (E : CoPset) :
    rangeReqDecSt (GF := GF) l r ⊢ |={E}=> txn.rangeRequestIs l (rangeOfC r) := by
  unfold rangeReqDecSt bytesNilOwn txn.rangeRequestIs
  iintro ⟨%v, Hl, ⟨Hk, %Hn1⟩, ⟨Hv, %Hn2⟩, %Hvs, -, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  ihave %Hkl := ownSlice_len _ _ _ $$ Hk
  ihave %Hel := ownSlice_len _ _ _ $$ Hv
  rcases v with ⟨st, ks, rs, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, us, sc⟩
  obtain ⟨h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := Hvs
  simp only at h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 Hn1 Hn2 Hkl Hel ⊢
  subst h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  iStructNamed Hl
  ipersist Key
  ipersist RangeEnd
  ipersist Limit
  ipersist Revision
  ipersist SortOrder
  ipersist SortTarget
  ipersist Serializable
  ipersist KeysOnly
  ipersist CountOnly
  ipersist MinModRevision
  ipersist MaxModRevision
  ipersist MinCreateRevision
  ipersist MaxCreateRevision
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hv with #Hv
  imodintro
  isplitr
  · ipureintro; exact Hl0
  iexists ks, rs, r.key, r.rangeEnd, r.revision, r.limit, r.sortOrder, r.sortTarget, r.serializable,
    r.keysOnly, r.countOnly, r.minModRevision, r.maxModRevision, r.minCreateRevision, r.maxCreateRevision
  iframe Key Hk RangeEnd Hv Limit Revision SortOrder SortTarget Serializable KeysOnly CountOnly MinModRevision
    MaxModRevision MinCreateRevision MaxCreateRevision
  ipureintro
  refine ⟨?_, keyLen_ok Hkl hk, nil_or_ne Hn2⟩
  unfold rangeOfC
  rw [rangeEndOf_dec Hel Hn2]

/-- **A decoded `DeleteRangeRequest` holds its delete.** -/
theorem delRangeReqDecSt_is (l : Loc) (r : DelRangeReqC) (hk : keyFits r.key) (E : CoPset) :
    delRangeReqDecSt (GF := GF) l r ⊢ |={E}=> txn.deleteRangeRequestIs l (delOfC r) := by
  unfold delRangeReqDecSt bytesNilOwn txn.deleteRangeRequestIs
  iintro ⟨%v, Hl, ⟨Hk, %Hn1⟩, ⟨Hv, %Hn2⟩, %Hvs, -, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  ihave %Hkl := ownSlice_len _ _ _ $$ Hk
  ihave %Hel := ownSlice_len _ _ _ $$ Hv
  rcases v with ⟨st, ks, rs, a3, us, sc⟩
  simp only at Hvs Hn1 Hn2 Hkl Hel ⊢
  subst Hvs
  iStructNamed Hl
  ipersist Key
  ipersist RangeEnd
  ipersist PrevKv
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hv with #Hv
  imodintro
  isplitr
  · ipureintro; exact Hl0
  iexists ks, rs, r.key, r.rangeEnd, r.prevKv
  iframe Key Hk RangeEnd Hv PrevKv
  ipureintro
  refine ⟨?_, keyLen_ok Hkl hk, nil_or_ne Hn2⟩
  unfold delOfC
  rw [rangeEndOf_dec Hel Hn2]

/-- **A decoded `PutRequest` holds its put**, its size cache into the request predicate's own invariant. -/
theorem putReqDecSt_is (l : Loc) (r : PutReqC) (hk : keyFits r.key) (E : CoPset) :
    putReqDecSt (GF := GF) l r ⊢ |={E}=> txn.putRequestIs l (putOfC r) := by
  unfold putReqDecSt txn.putRequestIs
  iintro ⟨%v, Hl, Hk, Hv, %Hvs, -, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  ihave %Hkl := ownSlice_len _ _ _ $$ Hk
  rcases v with ⟨st, ks, vs, a3, a4, a5, a6, us, sc⟩
  obtain ⟨h3, h4, h5, h6⟩ := Hvs
  simp only at h3 h4 h5 h6 Hkl ⊢
  subst h3 h4 h5 h6
  iStructNamed Hl
  ipersist Key
  ipersist Value
  ipersist Lease
  ipersist PrevKv
  ipersist IgnoreValue
  ipersist IgnoreLease
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hv with #Hv
  imod inv_alloc (nroot .@ "txn.putSizeCache") E
    (iprop(∃ sc : w32, structFieldRef etcdserverpb.PutRequest go!"sizeCache" l ↦ sc)) $$ [sizeCache]
    with #Hi
  · inext; iexists sc; iexact sizeCache
  imodintro
  isplitr
  · ipureintro; exact Hl0
  iexists ks, vs, r.key, r.value, r.lease, r.prevKv, r.ignoreValue, r.ignoreLease
  iframe Key Hk Value Hv Lease PrevKv IgnoreValue IgnoreLease Hi
  ipureintro
  exact ⟨rfl, keyLen_ok Hkl hk⟩

/-! ## A transaction -/

/-- A decoded comparison's operand, as `txn.compareIs` reads it (its target in the enumeration, its member of its
target's kind). -/
theorem cmpTU_is (c : CmpC) (iv : GoInterface)
    (hm : ∀ t, cmpTUCode c.targetUnion = some t → t = c.target) :
    cmpTUAt (GF := GF) iv DFrac.discard DFrac.discard c.targetUnion ⊢
      compareUnionAt iv (cmpOfC c) ∗ ⌜∀ (T : go.GoType) (w : Loc), iv = interface.mkOk T #w → w ≠ null⌝ := by
  rcases htu : c.targetUnion with _ | (x | x | x | bs | x)
  · simp only [cmpTUAt]
    iintro %h
    subst h
    isplitl
    · unfold compareUnionAt
      simp only [cmpOfC, htu, cmpNumOf, cmpValOf]
      cases cmpTargetOfCode c.target <;> simp only
      all_goals first
        | (isplitr; · ipureintro; trivial
           ileft; ipureintro; trivial)
    · ipureintro; intro T w h; cases h
  all_goals
    have hc := hm _ (by rw [htu]; rfl)
    simp only [cmpTUAt]
  · iintro ⟨%p, ⟨%h, %hp⟩, #H⟩
    subst h
    have e : cmpTargetOfCode c.target = .version := by rw [← hc]; rfl
    isplitl
    · unfold compareUnionAt
      simp only [cmpOfC, htu, cmpNumOf, cmpValOf, e]
      isplitr
      · ipureintro; trivial
      iright; iexists p; iframe H; ipureintro; trivial
    · ipureintro; intro T w h; obtain ⟨-, rfl⟩ := mkOk_inj (sem := sem) h; exact hp
  · iintro ⟨%p, ⟨%h, %hp⟩, #H⟩
    subst h
    have e : cmpTargetOfCode c.target = .create := by rw [← hc]; rfl
    isplitl
    · unfold compareUnionAt
      simp only [cmpOfC, htu, cmpNumOf, cmpValOf, e]
      isplitr
      · ipureintro; trivial
      iright; iexists p; iframe H; ipureintro; trivial
    · ipureintro; intro T w h; obtain ⟨-, rfl⟩ := mkOk_inj (sem := sem) h; exact hp
  · iintro ⟨%p, ⟨%h, %hp⟩, #H⟩
    subst h
    have e : cmpTargetOfCode c.target = .mod := by rw [← hc]; rfl
    isplitl
    · unfold compareUnionAt
      simp only [cmpOfC, htu, cmpNumOf, cmpValOf, e]
      isplitr
      · ipureintro; trivial
      iright; iexists p; iframe H; ipureintro; trivial
    · ipureintro; intro T w h; obtain ⟨-, rfl⟩ := mkOk_inj (sem := sem) h; exact hp
  · iintro ⟨%p, %s, ⟨%h, %hp⟩, #H, #HB⟩
    subst h
    have e : cmpTargetOfCode c.target = .value := by rw [← hc]; rfl
    isplitl
    · unfold compareUnionAt
      simp only [cmpOfC, htu, cmpNumOf, cmpValOf, e]
      isplitr
      · ipureintro; trivial
      iright; iexists p, s; iframe H HB; ipureintro; trivial
    · ipureintro; intro T w h; obtain ⟨-, rfl⟩ := mkOk_inj (sem := sem) h; exact hp
  · iintro ⟨%p, ⟨%h, %hp⟩, #H⟩
    subst h
    have e : cmpTargetOfCode c.target = .lease := by rw [← hc]; rfl
    isplitl
    · unfold compareUnionAt
      simp only [cmpOfC, htu, cmpNumOf, cmpValOf, e]
      isplitr
      · ipureintro; trivial
      iright; iexists p; iframe H; ipureintro; trivial
    · ipureintro; intro T w h; obtain ⟨-, rfl⟩ := mkOk_inj (sem := sem) h; exact hp

/-- **A decoded `Compare` holds its comparison.** -/
theorem cmpDecSt_is (l : Loc) (c : CmpC) (hc : cmpCOk c) (E : CoPset) :
    cmpDecSt (GF := GF) l c ⊢ |={E}=> txn.compareIs l (cmpOfC c) := by
  obtain ⟨hr, ht, hm, hk⟩ := hc
  unfold cmpDecSt bytesNilOwn txn.compareIs
  iintro ⟨%v, Hl, ⟨Hk, %Hn1⟩, ⟨Hv, %Hn2⟩, %Hvs, HT, -, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  ihave %Hkl := ownSlice_len _ _ _ $$ Hk
  ihave %Hel := ownSlice_len _ _ _ $$ Hv
  rcases v with ⟨st, a1, a2, ks, tu, rs, us, sc⟩
  obtain ⟨h1, h2⟩ := Hvs
  simp only at h1 h2 Hn1 Hn2 Hkl Hel ⊢
  subst h1 h2
  iStructNamed Hl
  ipersist Result
  ipersist Target
  ipersist Key
  ipersist RangeEnd
  ipersist TargetUnion
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hv with #Hv
  imod cmpTUAt_persist _ _ $$ HT with #HT
  ihave ⟨#HU, %HU0⟩ := cmpTU_is c tu hm $$ HT
  imodintro
  isplitr
  · ipureintro; exact Hl0
  iexists ks, rs, c.rangeEnd, tu
  have e1 : (cmpOfC c).op.code = c.result := cmpOpOfCode_code _ hr
  have e2 : (cmpOfC c).target.code = c.target := cmpTargetOfCode_code _ ht
  have e3 : (cmpOfC c).key = c.key := rfl
  have e4 : (cmpOfC c).rangeEnd = c.rangeEnd := rfl
  rw [e1, e2, e3, e4]
  iframe Result Target Key Hk RangeEnd Hv TargetUnion HU
  ipureintro
  exact ⟨(rangeEndOf_dec Hel Hn2).symm, HU0, keyLen_ok Hkl hk, nil_or_ne Hn2⟩

/-- Decoded comparisons, each holding its comparison. -/
theorem cmpsDec_isL (E : CoPset) : ∀ (ps : List Loc) (cs : List CmpC), (∀ c ∈ cs, cmpCOk c) →
    ([∗list] p;c ∈ ps;cs, cmpDecSt (GF := GF) p c) ⊢
      |={E}=> [∗list] c;p ∈ cs.map cmpOfC;ps, txn.compareIs p c
  | [], cs, _ => by
    iintro H
    ihave %h := BigSepL2.bigSepL2_nil_inv_left $$ H
    subst h
    imodintro
    simp only [List.map_nil]
    iapply BigSepL2.bigSepL2_nil.2; itrivial
  | p :: ps, cs, hu => by
    iintro H
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H with ⟨%c, %cs', %e, H1, Hs⟩
    subst e
    imod (cmpDecSt_is p c (hu c (List.mem_cons_self ..)) E) $$ H1 with H1
    imod (cmpsDec_isL E ps cs' (fun c' hc' => hu c' (List.mem_cons_of_mem _ hc'))) $$ Hs with Hs
    imodintro
    simp only [List.map_cons]
    iapply BigSepL2.bigSepL2_cons.2
    iframe

/-- Comparisons held in order (`txn.comparesIs`), from each one held. -/
theorem comparesIs_of_sepL2' (cs : List CmpModel) (ps : List Loc) :
    ([∗list] c;p ∈ cs;ps, txn.compareIs (GF := GF) p c) ⊢ txn.comparesIs ps cs := by
  iintro #H
  ihave %Hl := BigSepL2.bigSepL2_length $$ H
  unfold txn.comparesIs
  isplitr
  · ipureintro; exact Hl.symm
  imodintro
  iintro %i %p %c %Hp %Hc
  iapply (BigSepL2.bigSepL2_lookup Hc Hp) $$ H

mutual
/-- **A decoded `RequestOp` holds its operation** (by structural recursion, as `reqOpDecSt_freezeRo`). -/
theorem reqOpDecSt_isW (l : Loc) (E : CoPset) : ∀ c : ReqOpC, reqOpUfOk c → reqOpCOk c →
    reqOpDecSt (GF := GF) l c ⊢ |={E}=> txn.requestOpIsW l (reqOpOfC c)
  | ⟨o, uf⟩, hu, hok => by
    have hu' := (reqOpUfOk_iff ⟨o, uf⟩).1 hu
    simp only [reqOpDecSt]
    iintro ⟨%v, Hl, HO, -, -⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    rcases v with ⟨st, rq, us, sc⟩
    simp only
    iStructNamed Hl
    ipersist Request
    iapply (reqOpUDec_isW rq E l uf o hu'.2 hok Hl0)
    iframe Request HO
/-- The member, holding its operation. -/
theorem reqOpUDec_isW (iv : GoInterface) (E : CoPset) (p : Loc) (uf : List w8) :
    ∀ o : Option ReqOpU, reqOpUUfOk o → reqOpCOk ⟨o, uf⟩ → p ≠ null →
    structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□ iv ∗ reqOpUDec (GF := GF) iv o ⊢
      |={E}=> txn.requestOpIsW p (reqOpOfC ⟨o, uf⟩)
  | none, _, hok, _ => by simp only [reqOpCOk] at hok
  | some (.range r), _, hok, hp => by
    simp only [reqOpCOk] at hok
    simp only [reqOpUDec, reqOpOfC, txn.requestOpIsW]
    iintro ⟨#HR, %w, %q, ⟨%h, -⟩, HW, HQ⟩
    subst h
    ipersist HW
    imod (rangeReqDecSt_is q r hok E) $$ HQ with #HQ
    imodintro
    imodintro
    isplitr
    · ipureintro; exact hp
    iexists w, q; iframe HR HW HQ
  | some (.put r), _, hok, hp => by
    simp only [reqOpCOk] at hok
    simp only [reqOpUDec, reqOpOfC, txn.requestOpIsW]
    iintro ⟨#HR, %w, %q, ⟨%h, -⟩, HW, HQ⟩
    subst h
    ipersist HW
    imod (putReqDecSt_is q r hok E) $$ HQ with #HQ
    imodintro
    imodintro
    isplitr
    · ipureintro; exact hp
    iexists w, q; iframe HR HW HQ
  | some (.delRange r), _, hok, hp => by
    simp only [reqOpCOk] at hok
    simp only [reqOpUDec, reqOpOfC, txn.requestOpIsW]
    iintro ⟨#HR, %w, %q, ⟨%h, -⟩, HW, HQ⟩
    subst h
    ipersist HW
    imod (delRangeReqDecSt_is q r hok E) $$ HQ with #HQ
    imodintro
    imodintro
    isplitr
    · ipureintro; exact hp
    iexists w, q; iframe HR HW HQ
  | some (.txn t), hu, hok, hp => by
    simp only [reqOpCOk] at hok
    simp only [reqOpUDec, reqOpOfC, txn.requestOpIsW]
    iintro ⟨#HR, %w, %q, ⟨%h, -⟩, HW, HQ⟩
    subst h
    ipersist HW
    imod (txnReqDecSt_isW q E t ((reqOpUUfOk_txn t).1 hu) hok) $$ HQ with #HQ
    iunfold txn.txnRequestIsW at HQ
    icases HQ with ⟨%hq, #HB⟩
    imodintro
    imodintro
    isplitr
    · ipureintro; exact hp
    iexists w, q
    iframe HR HW
    isplitr
    · ipureintro; exact hq
    iexact HB
/-- **A decoded `TxnRequest` holds its wire transaction.** -/
theorem txnReqDecSt_isW (l : Loc) (E : CoPset) : ∀ t : TxnReqC, txnReqUfOk t → txnReqCOk t →
    txnReqDecSt (GF := GF) l t ⊢ |={E}=> txn.txnRequestIsW l (txnOfC t)
  | .mk cs ss fs uf, hu, hok => by
    have hu' := (txnReqUfOk_iff (.mk cs ss fs uf)).1 hu
    simp only [txnReqCOk] at hok
    simp only [txnReqDecSt, txn.txnRequestIsW, txnOfC]
    iintro ⟨%v, Hl, ⟨%ps1, HS1, -, H1s⟩, ⟨%ps2, HS2, -, H2s⟩, ⟨%ps3, HS3, -, H3s⟩, -, -⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    rcases v with ⟨st, sl1, sl2, sl3, us, sc⟩
    simp only
    iStructNamed Hl
    ipersist Compare
    ipersist Success
    ipersist Failure
    imod ownSlice_persist _ _ _ $$ HS1 with #HS1
    imod ownSlice_persist _ _ _ $$ HS2 with #HS2
    imod ownSlice_persist _ _ _ $$ HS3 with #HS3
    imod (cmpsDec_isL E ps1 cs hok.1) $$ H1s with #H1s
    imod (reqOpsDec_isW ps2 E ss hu'.2.2.1 hok.2.1) $$ H2s with #H2s
    imod (reqOpsDec_isW ps3 E fs hu'.2.2.2 hok.2.2) $$ H3s with #H3s
    ihave #H1s := comparesIs_of_sepL2' _ _ $$ H1s
    imodintro
    isplitr
    · ipureintro; exact Hl0
    iexists sl1, sl2, sl3, ps1, ps2, ps3
    iframe Compare HS1 H1s Success HS2 H2s Failure HS3 H3s
/-- Decoded `RequestOp`s, each holding its operation. -/
theorem reqOpsDec_isW : ∀ (ps : List Loc) (E : CoPset) (cs : List ReqOpC), (∀ c ∈ cs, reqOpUfOk c) →
    reqOpsCOk cs → reqOpsDecSt (GF := GF) ps cs ⊢ |={E}=> txn.requestOpsIsW ps (reqOpsOfC cs)
  | [], _, [], _, _ => by
    simp only [reqOpsDecSt, reqOpsOfC, txn.requestOpsIsW]; iintro H; imodintro; iexact H
  | q :: qs, E, c :: cs, hu, hok => by
    simp only [reqOpsCOk] at hok
    simp only [reqOpsDecSt, reqOpsOfC, txn.requestOpsIsW]
    iintro ⟨A, B⟩
    imod (reqOpDecSt_isW q E c (reqOpsUfOk_cons hu).1 hok.1) $$ A with A
    imod (reqOpsDec_isW qs E cs (reqOpsUfOk_cons hu).2 hok.2) $$ B with B
    imodintro; iframe
  | [], _, _ :: _, _, _ => by
    simp only [reqOpsDecSt, reqOpsOfC, txn.requestOpsIsW]; iintro H; imodintro; iexact H
  | _ :: _, _, [], _, _ => by
    simp only [reqOpsDecSt, reqOpsOfC, txn.requestOpsIsW]; iintro H; imodintro; iexact H
end

/-! ## The other sub-messages -/

/-- An optional sub-message while decoded holds its request (`optReqIs`), if each present one does. -/
theorem optDecO_req {W : SubW} (S : SubO (GF := GF) W) (p : Loc) (o : Option W.C) {α : Type} (f : W.C → α)
    (P : Loc → α → IProp GF) (E : CoPset)
    (h : ∀ x, o = some x → p ≠ null → S.decSt p x ⊢ |={E}=> P p (f x)) :
    optDecO S p o ⊢ |={E}=> optReqIs p (o.map f) P := by
  cases o with
  | none => unfold optDecO; simp only [Option.map, optReqIs]; iintro H; imodintro; iexact H
  | some x =>
    unfold optDecO; simp only [Option.map, optReqIs]
    iintro ⟨%hp, H⟩
    iapply (h x rfl hp); iexact H

/-- As `optDecO_req`, each present one frozen first (`SubO.freeze`). -/
theorem optDecO_reqRo {W : SubW} (S : SubO (GF := GF) W) (p : Loc) (o : Option W.C) {α : Type}
    (f : W.C → α) (P : Loc → α → IProp GF) (E : CoPset) (hv : ∀ x, o = some x → lvOk (W.levels x))
    (h : ∀ x, S.roC p x ⊢ P p (f x)) :
    optDecO S p o ⊢ |={E}=> optReqIs p (o.map f) P :=
  optDecO_req S p o f P E (fun x hx _ => by
    iintro H
    imod (S.freeze p x E (hv x hx)) $$ H with H
    imodintro
    iapply (h x); iexact H)

/-- A request passed on unread: set iff present. -/
theorem optDecO_present {W : SubW} (S : SubO (GF := GF) W) (p : Loc) (o : Option W.C) :
    optDecO S p o ⊢ presentIs p o.isSome := by
  cases o with
  | none => unfold optDecO presentIs; iintro %h; ipureintro; simp [h]
  | some x => unfold optDecO presentIs; iintro ⟨%h, -⟩; ipureintro; simp [h]

theorem hdr_ro (p : Loc) (x : ReqHeaderC) : reqHeaderRoC (GF := GF) p x ⊢ headerIs p (headerOfC x) := by
  unfold reqHeaderRoC reqHeaderCells reqHeaderFields headerIs
  iintro ⟨%h, ⟨#A, #B, #C⟩, -, -⟩
  simp only [headerOfC]
  isplitr
  · ipureintro; exact h
  iframe A B C

theorem compact_ro (p : Loc) (x : CompactReqC) :
    compactReqRoC (GF := GF) p x ⊢ compactionIs p x.revision := by
  unfold compactReqRoC compactReqCells compactReqFields compactionIs
  iintro ⟨%h, ⟨#A, -⟩, -, -⟩
  isplitr
  · ipureintro; exact h
  iframe A

theorem leaseGrant_ro (p : Loc) (x : LeaseGrantReqC) :
    leaseGrantReqRoC (GF := GF) p x ⊢ leaseGrantIs p { id := x.id, ttl := x.ttl } := by
  unfold leaseGrantReqRoC leaseGrantReqCells leaseGrantReqFields leaseGrantIs
  iintro ⟨%h, ⟨#A, #B⟩, -, -⟩
  isplitr
  · ipureintro; exact h
  iframe A B

theorem leaseRevoke_ro (p : Loc) (x : LeaseRevokeReqC) :
    leaseRevokeReqRoC (GF := GF) p x ⊢ leaseRevokeIs p x.id := by
  unfold leaseRevokeReqRoC leaseRevokeReqCells leaseRevokeReqFields leaseRevokeIs
  iintro ⟨%h, #A, -, -⟩
  isplitr
  · ipureintro; exact h
  iframe A

theorem alarm_ro (p : Loc) (x : AlarmReqC) :
    alarmReqRoC (GF := GF) p x ⊢
      alarmRequestIs p { action := x.action, alarm := x.alarm, memberID := x.memberID } := by
  unfold alarmReqRoC alarmReqCells alarmReqFields alarmRequestIs
  iintro ⟨%h, ⟨#A, #B, #C⟩, -, -⟩
  isplitr
  · ipureintro; exact h
  iframe A B C

theorem checkpoints_is : ∀ (ps : List Loc) (ks : List LeaseCheckpointC),
    ([∗list] p;k ∈ ps;ks, leaseCheckpointRoC (GF := GF) p k) ⊢
      ⌜ps.length = (ks.map fun k => ({ id := k.id, remainingTTL := k.remainingTTL } : CheckpointModel)).length⌝ ∗
      [∗list] pc ∈ ps.zip (ks.map fun k => ({ id := k.id, remainingTTL := k.remainingTTL } : CheckpointModel)),
        checkpointIs pc.1 pc.2
  | [], ks => by
    iintro H
    ihave %h := BigSepL2.bigSepL2_nil_inv_left $$ H
    subst h
    simp only [List.map_nil, List.zip_nil_left]
    isplitr
    · ipureintro; rfl
    iapply BigSepL.bigSepL_nil.2; itrivial
  | p :: ps, ks => by
    iintro H
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H with ⟨%k, %ks', %e, H1, Hs⟩
    subst e
    icases checkpoints_is ps ks' $$ Hs with ⟨%hl, Hs⟩
    simp only [List.map_cons, List.zip_cons_cons, List.length_cons]
    isplitr
    · ipureintro; rw [hl]
    iapply BigSepL.bigSepL_cons.2
    iframe Hs
    unfold leaseCheckpointRoC leaseCheckpointCells leaseCheckpointFields checkpointIs
    icases H1 with ⟨%h, ⟨A, B⟩, -, -⟩
    isplitr
    · ipureintro; exact h
    iframe A B

theorem leaseCheckpoint_ro (p : Loc) (x : LeaseCheckpointReqC) :
    leaseCheckpointReqRoC (GF := GF) p x ⊢
      leaseCheckpointIs p (x.checkpoints.map fun k => { id := k.id, remainingTTL := k.remainingTTL }) := by
  unfold leaseCheckpointReqRoC leaseCheckpointReqSubs leaseCheckpointIs
  iintro ⟨%h, ⟨%ss, %ps, #A, #B, #C⟩, -, -⟩
  icases checkpoints_is ps x.checkpoints $$ C with ⟨%hl, #C⟩
  isplitr
  · ipureintro; exact h
  iexists ss, ps
  iframe A B C
  ipureintro; exact hl

theorem authenticate_ro (p : Loc) (x : InternalAuthReqC) :
    internalAuthReqRoC (GF := GF) p x ⊢
      authenticateIs p { name := x.name, password := x.password, simpleToken := x.simpleToken } := by
  unfold internalAuthReqRoC internalAuthReqCells internalAuthReqFields authenticateIs
  iintro ⟨%h, ⟨#A, #B, #C⟩, -, -⟩
  isplitr
  · ipureintro; exact h
  iframe A B C

theorem userDelete_ro (p : Loc) (x : AuthUserDeleteReqC) :
    authUserDeleteReqRoC (GF := GF) p x ⊢ authUserDeleteIs p x.name := by
  unfold authUserDeleteReqRoC authUserDeleteReqCells authUserDeleteReqFields authUserDeleteIs auth.userDeleteReqIs
  iintro ⟨%h, #A, -, -⟩
  isplitr
  · ipureintro; exact h
  iframe A

theorem userGet_ro (p : Loc) (x : AuthUserGetReqC) :
    authUserGetReqRoC (GF := GF) p x ⊢ authUserGetIs p x.name := by
  unfold authUserGetReqRoC authUserGetReqCells authUserGetReqFields authUserGetIs
  iintro ⟨%h, #A, -, -⟩
  isplitr
  · ipureintro; exact h
  iframe A

theorem changePassword_ro (p : Loc) (x : AuthUserChangePasswordReqC) :
    authUserChangePasswordReqRoC (GF := GF) p x ⊢
      authUserChangePasswordIs p { name := x.name, password := x.password, hashed := x.hashedPassword } := by
  unfold authUserChangePasswordReqRoC authUserChangePasswordReqCells authUserChangePasswordReqFields
    authUserChangePasswordIs
  iintro ⟨%h, ⟨#A, #B, #C⟩, -, -⟩
  isplitr
  · ipureintro; exact h
  iframe A B C

theorem grantRole_ro (p : Loc) (x : AuthUserGrantRoleReqC) :
    authUserGrantRoleReqRoC (GF := GF) p x ⊢ authUserGrantRoleIs p (x.user, x.role) := by
  unfold authUserGrantRoleReqRoC authUserGrantRoleReqCells authUserGrantRoleReqFields authUserGrantRoleIs
    auth.userGrantRoleReqIs
  iintro ⟨%h, ⟨#A, #B⟩, -, -⟩
  isplitr
  · ipureintro; exact h
  iframe A B

theorem revokeRole_ro (p : Loc) (x : AuthUserRevokeRoleReqC) :
    authUserRevokeRoleReqRoC (GF := GF) p x ⊢ authUserRevokeRoleIs p (x.name, x.role) := by
  unfold authUserRevokeRoleReqRoC authUserRevokeRoleReqCells authUserRevokeRoleReqFields authUserRevokeRoleIs
    auth.userRevokeRoleReqIs
  iintro ⟨%h, ⟨#A, #B⟩, -, -⟩
  isplitr
  · ipureintro; exact h
  iframe A B

theorem roleAdd_ro (p : Loc) (x : AuthRoleAddReqC) :
    authRoleAddReqRoC (GF := GF) p x ⊢ authRoleAddIs p x.name := by
  unfold authRoleAddReqRoC authRoleAddReqCells authRoleAddReqFields authRoleAddIs
  iintro ⟨%h, #A, -, -⟩
  isplitr
  · ipureintro; exact h
  iframe A

theorem roleDelete_ro (p : Loc) (x : AuthRoleDeleteReqC) :
    authRoleDeleteReqRoC (GF := GF) p x ⊢ authRoleDeleteIs p x.role := by
  unfold authRoleDeleteReqRoC authRoleDeleteReqCells authRoleDeleteReqFields authRoleDeleteIs auth.roleDeleteReqIs
  iintro ⟨%h, #A, -, -⟩
  isplitr
  · ipureintro; exact h
  iframe A

theorem roleGet_ro (p : Loc) (x : AuthRoleGetReqC) :
    authRoleGetReqRoC (GF := GF) p x ⊢ authRoleGetIs p x.role := by
  unfold authRoleGetReqRoC authRoleGetReqCells authRoleGetReqFields authRoleGetIs
  iintro ⟨%h, #A, -, -⟩
  isplitr
  · ipureintro; exact h
  iframe A

theorem revokePerm_ro (p : Loc) (x : AuthRoleRevokePermissionReqC) :
    authRoleRevokePermissionReqRoC (GF := GF) p x ⊢ authRoleRevokePermissionIs p (x.role, x.key, x.rangeEnd) := by
  unfold authRoleRevokePermissionReqRoC authRoleRevokePermissionReqCells authRoleRevokePermissionReqFields
    authRoleRevokePermissionIs auth.roleRevokePermissionReqIs
  iintro ⟨%h, ⟨%s2, %s3, ⟨#A, #B, #C⟩, #D, #F⟩, -, -⟩
  isplitr
  · ipureintro; exact h
  iframe A
  isplitr
  · iexists s2; iframe B D
  iexists s3; iframe C F

theorem clusterVersionSet_ro (p : Loc) (x : ClusterVersionSetReqC) :
    clusterVersionSetReqRoC (GF := GF) p x ⊢ clusterVersionSetIs p x.ver := by
  unfold clusterVersionSetReqRoC clusterVersionSetReqCells clusterVersionSetReqFields clusterVersionSetIs
  iintro ⟨%h, #A, -, -⟩
  isplitr
  · ipureintro; exact h
  iframe A

theorem downgradeInfoSet_ro (p : Loc) (x : DowngradeInfoSetReqC) :
    downgradeInfoSetReqRoC (GF := GF) p x ⊢ downgradeInfoSetIs p { enabled := x.enabled, ver := x.ver } := by
  unfold downgradeInfoSetReqRoC downgradeInfoSetReqCells downgradeInfoSetReqFields downgradeInfoSetIs
  iintro ⟨%h, ⟨#A, #B⟩, -, -⟩
  isplitr
  · ipureintro; exact h
  iframe A B

/-- **A decoded `ClusterMemberAttrSetRequest` holding attributes holds its request.** -/
theorem memberAttrSetDecSt_is (p : Loc) (x : ClusterMemberAttrSetReqC) (hu : clusterMemberAttrSetReqUfValid x)
    (ha : x.memberAttributes.isSome) (E : CoPset) :
    clusterMemberAttrSetReqDecSt (GF := GF) p x ⊢ |={E}=>
      memberAttrSetIs p
        { memberID := x.memberID, name := (x.memberAttributes.map AttrsC.name).getD [], clientURLs := (x.memberAttributes.map AttrsC.clientUrls).getD [] } := by
  iintro H
  imod (clusterMemberAttrSetReqDecSt_freezeRo p x hu E) $$ H with #H
  imodintro
  unfold clusterMemberAttrSetReqRoC clusterMemberAttrSetReqSubs memberAttrSetIs
  icases H with ⟨%h, ⟨%po, #A, #B, HO⟩, -, -⟩
  rcases hm : x.memberAttributes with _ | m
  · rw [hm] at ha; simp at ha
  simp only [optAttributes, Option.map, Option.getD]
  unfold attrsRoC attrsCells attrsFields
  icases HO with ⟨%hpo, ⟨%s1, ⟨#C, #D⟩, #F⟩, -, -⟩
  isplitr
  · ipureintro; exact h
  iexists po, s1
  iframe A B C D F
  ipureintro; exact hpo

/-- **A decoded `AuthUserAddRequest` holds its request**, its options' size cache into `auth.userOptsIs`'s own
invariant. -/
theorem authUserAddDecSt_is (p : Loc) (x : AuthUserAddReqC) (hu : authUserAddReqUfValid x) (hn : p ≠ null)
    (E : CoPset) :
    authUserAddReqDecSt (GF := GF) p x ⊢ |={E}=>
      authUserAddIs p
        { name := x.name, password := x.password, hashed := x.hashedPassword, noPassword := (x.options.map UserAddOptsC.noPassword).getD false } := by
  unfold authUserAddReqDecSt authUserAddIs auth.userOptsAt
  iintro ⟨%v, Hl, HO, %Hvs, -, -⟩
  rcases v with ⟨st, nm, pw, op, hp, us, sc⟩
  obtain ⟨h1, h2, h3⟩ := Hvs
  simp only at h1 h2 h3 ⊢
  subst h1 h2 h3
  iStructNamed Hl
  ipersist Name
  ipersist Password
  ipersist HashedPassword
  ipersist Options
  rcases ho : x.options with _ | o
  · simp only [optUaoDec, Option.map, Option.getD]
    icases HO with %hop
    imodintro
    isplitr
    · ipureintro; exact hn
    iframe Name Password HashedPassword
    iexists op
    iframe Options
    iexists none
    isplitr
    · ipureintro; exact auth.userOptsUfOk_none
    unfold auth.userOptsIs
    ileft; ipureintro; exact ⟨hop, rfl, rfl⟩
  · simp only [optUaoDec, Option.map, Option.getD]
    unfold userAddOptsDecSt
    icases HO with ⟨%w, Hw, %hw, HU, -⟩
    rcases w with ⟨st', np, uf, sc'⟩
    simp only at hw ⊢
    subst hw
    imod ownSlice_persist _ _ _ $$ HU with #HU
    imod (auth.userOptsIs_freeze E op st' o.noPassword uf o.uf sc') $$ [Hw HU] with #HO
    · iframe Hw HU
    imodintro
    isplitr
    · ipureintro; exact hn
    iframe Name Password HashedPassword
    iexists op
    iframe Options
    iexists (some o.uf)
    iframe HO
    ipureintro
    intro u hu'
    cases hu'
    exact hu.2 o ho

/-- **A decoded `AuthRoleGrantPermissionRequest` holds its request**, its permission's size cache into
`auth.ownPermW`'s own invariant. -/
theorem grantPermDecSt_is (p : Loc) (x : AuthRoleGrantPermissionReqC) (hu : authRoleGrantPermissionReqUfValid x)
    (hk : ∀ q, x.perm = some q → keyFits q.key) (hn : p ≠ null) (E : CoPset) :
    authRoleGrantPermissionReqDecSt (GF := GF) p x ⊢ |={E}=>
      authRoleGrantPermissionIs p (x.name, x.perm.map permOfC) := by
  unfold authRoleGrantPermissionReqDecSt authRoleGrantPermissionIs auth.roleGrantPermissionReqIs
  iintro ⟨%v, Hl, HO, %Hvs, -, -⟩
  rcases v with ⟨st, nm, pq, us, sc⟩
  simp only at Hvs ⊢
  subst Hvs
  iStructNamed Hl
  ipersist Name
  ipersist Perm
  rcases ho : x.perm with _ | o
  · simp only [optGrPermDec, Option.map]
    icases HO with %hop
    imodintro
    isplitr
    · ipureintro; exact hn
    iframe Name
    iexists pq
    iframe Perm
    ipureintro; exact hop
  · simp only [optGrPermDec, Option.map]
    unfold permDecSt
    icases HO with ⟨%w, Hw, Hk, Hre, %hw, HU, -⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hw with ⟨Hw, %hq⟩
    rcases w with ⟨st', pt, k, re, uf, sc'⟩
    simp only at hw ⊢
    subst hw
    imod ownSlice_persist _ _ _ $$ HU with #HU
    imod ownSlice_persist _ _ _ $$ Hk with #Hk
    imod ownSlice_persist _ _ _ $$ Hre with #Hre
    imod (auth.ownPermW_freeze E pq (permOfC o) st' k re uf o.uf sc') $$ [Hw HU Hk Hre] with #HO
    · simp only [permOfC]
      isplitr
      · ipureintro; exact ⟨hq, hk o ho⟩
      iframe Hw HU Hk Hre
      ipureintro; exact hu.2 o ho
    imodintro
    isplitr
    · ipureintro; exact hn
    iframe Name
    iexists pq
    iframe Perm HO

/-! ## The request -/

set_option maxHeartbeats 4000000 in
/-- **A decoded `InternalRaftRequest` holds its request** (see the file header): the decoded message before its
final freeze, for a content the model holds whose unknown fields are as the decoder leaves them. -/
theorem irrDecSt_is (l : Loc) (c : IrrC) (hr : irrRepr c) (hu : irrUfValid c) (E : CoPset) :
    irrDecSt (GF := GF) l c ⊢ |={E}=> internalRaftRequestIs l (irrOfC c) := by
  obtain ⟨hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13, hu14, hu15, hu16, hu17, hu18, hu19, hu20, hu21, hu22, hu23, hu24, hu25, hu26, hu27, hu28, hu29, hu30, hu31⟩ := hu
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := hr
  unfold irrDecSt irrOptsDec
  iintro ⟨%v, Hl, %Hid, ⟨DRange, DPut, DDeleteRange, DTxn, DCompaction, DLeaseGrant, DLeaseRevoke, DAlarm, DLeaseCheckpoint, DHeader, DAuthEnable, DAuthDisable, DAuthenticate, DAuthStatus, DAuthUserAdd, DAuthUserDelete, DAuthUserGet, DAuthUserChangePassword, DAuthUserGrantRole, DAuthUserRevokeRole, DAuthUserList, DAuthRoleList, DAuthRoleAdd, DAuthRoleDelete, DAuthRoleGet, DAuthRoleGrantPermission, DAuthRoleRevokePermission, DClusterVersionSet, DClusterMemberAttrSet, DDowngradeInfoSet, DDowngradeVersionTest⟩, -, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, fHeader, fID, fRange, fPut, fDeleteRange, fTxn, fCompaction, fLeaseGrant, fLeaseRevoke, fAlarm, fLeaseCheckpoint, fAuthEnable, fAuthDisable, fAuthStatus, fAuthenticate, fAuthUserAdd, fAuthUserDelete, fAuthUserGet, fAuthUserChangePassword, fAuthUserGrantRole, fAuthUserRevokeRole, fAuthUserList, fAuthRoleList, fAuthRoleAdd, fAuthRoleDelete, fAuthRoleGet, fAuthRoleGrantPermission, fAuthRoleRevokePermission, fClusterVersionSet, fClusterMemberAttrSet, fDowngradeInfoSet, fDowngradeVersionTest, us, sc⟩
  simp only at Hid ⊢
  subst Hid
  iStructNamed Hl
  ipersist Header
  ipersist ID
  ipersist Range
  ipersist Put
  ipersist DeleteRange
  ipersist Txn
  ipersist Compaction
  ipersist LeaseGrant
  ipersist LeaseRevoke
  ipersist Alarm
  ipersist LeaseCheckpoint
  ipersist AuthEnable
  ipersist AuthDisable
  ipersist AuthStatus
  ipersist Authenticate
  ipersist AuthUserAdd
  ipersist AuthUserDelete
  ipersist AuthUserGet
  ipersist AuthUserChangePassword
  ipersist AuthUserGrantRole
  ipersist AuthUserRevokeRole
  ipersist AuthUserList
  ipersist AuthRoleList
  ipersist AuthRoleAdd
  ipersist AuthRoleDelete
  ipersist AuthRoleGet
  ipersist AuthRoleGrantPermission
  ipersist AuthRoleRevokePermission
  ipersist ClusterVersionSet
  ipersist ClusterMemberAttrSet
  ipersist DowngradeInfoSet
  ipersist DowngradeVersionTest
  imod (optDecO_req irrORange fRange c.range rangeOfC _ E (fun x hx hn => rangeReqDecSt_is fRange x (hr1 x hx) E)) $$ DRange with #DRange
  imod (optDecO_req irrOPut fPut c.put putOfC _ E (fun x hx hn => putReqDecSt_is fPut x (hr2 x hx) E)) $$ DPut with #DPut
  imod (optDecO_req irrODeleteRange fDeleteRange c.deleteRange delOfC _ E (fun x hx hn => delRangeReqDecSt_is fDeleteRange x (hr3 x hx) E)) $$ DDeleteRange with #DDeleteRange
  imod (optDecO_req irrOTxn fTxn c.txn txnOfC _ E (fun x hx hn => txnReqDecSt_isW fTxn E x (hu4 x hx) (hr4 x hx))) $$ DTxn with #DTxn
  imod (optDecO_reqRo irrOCompaction fCompaction c.compaction CompactReqC.revision _ E hu5 (fun x => compact_ro fCompaction x)) $$ DCompaction with #DCompaction
  imod (optDecO_reqRo irrOLeaseGrant fLeaseGrant c.leaseGrant _ _ E hu6 (fun x => leaseGrant_ro fLeaseGrant x)) $$ DLeaseGrant with #DLeaseGrant
  imod (optDecO_reqRo irrOLeaseRevoke fLeaseRevoke c.leaseRevoke LeaseRevokeReqC.id _ E hu7 (fun x => leaseRevoke_ro fLeaseRevoke x)) $$ DLeaseRevoke with #DLeaseRevoke
  imod (optDecO_reqRo irrOAlarm fAlarm c.alarm _ _ E hu8 (fun x => alarm_ro fAlarm x)) $$ DAlarm with #DAlarm
  imod (optDecO_reqRo irrOLeaseCheckpoint fLeaseCheckpoint c.leaseCheckpoint _ _ E hu9 (fun x => leaseCheckpoint_ro fLeaseCheckpoint x)) $$ DLeaseCheckpoint with #DLeaseCheckpoint
  imod (optDecO_reqRo irrOHeader fHeader c.header headerOfC _ E hu10 (fun x => hdr_ro fHeader x)) $$ DHeader with #DHeader
  ihave #DAuthEnable := optDecO_present irrOAuthEnable fAuthEnable c.authEnable $$ DAuthEnable
  ihave #DAuthDisable := optDecO_present irrOAuthDisable fAuthDisable c.authDisable $$ DAuthDisable
  imod (optDecO_reqRo irrOAuthenticate fAuthenticate c.authenticate _ _ E hu13 (fun x => authenticate_ro fAuthenticate x)) $$ DAuthenticate with #DAuthenticate
  ihave #DAuthStatus := optDecO_present irrOAuthStatus fAuthStatus c.authStatus $$ DAuthStatus
  imod (optDecO_req irrOAuthUserAdd fAuthUserAdd c.authUserAdd _ _ E (fun x hx hn => authUserAddDecSt_is fAuthUserAdd x ((authUserAddReqLevels_valid x).1 (hu15 x hx)) hn E)) $$ DAuthUserAdd with #DAuthUserAdd
  imod (optDecO_reqRo irrOAuthUserDelete fAuthUserDelete c.authUserDelete AuthUserDeleteReqC.name _ E hu16 (fun x => userDelete_ro fAuthUserDelete x)) $$ DAuthUserDelete with #DAuthUserDelete
  imod (optDecO_reqRo irrOAuthUserGet fAuthUserGet c.authUserGet AuthUserGetReqC.name _ E hu17 (fun x => userGet_ro fAuthUserGet x)) $$ DAuthUserGet with #DAuthUserGet
  imod (optDecO_reqRo irrOAuthUserChangePassword fAuthUserChangePassword c.authUserChangePassword _ _ E hu18 (fun x => changePassword_ro fAuthUserChangePassword x)) $$ DAuthUserChangePassword with #DAuthUserChangePassword
  imod (optDecO_reqRo irrOAuthUserGrantRole fAuthUserGrantRole c.authUserGrantRole _ _ E hu19 (fun x => grantRole_ro fAuthUserGrantRole x)) $$ DAuthUserGrantRole with #DAuthUserGrantRole
  imod (optDecO_reqRo irrOAuthUserRevokeRole fAuthUserRevokeRole c.authUserRevokeRole _ _ E hu20 (fun x => revokeRole_ro fAuthUserRevokeRole x)) $$ DAuthUserRevokeRole with #DAuthUserRevokeRole
  ihave #DAuthUserList := optDecO_present irrOAuthUserList fAuthUserList c.authUserList $$ DAuthUserList
  ihave #DAuthRoleList := optDecO_present irrOAuthRoleList fAuthRoleList c.authRoleList $$ DAuthRoleList
  imod (optDecO_reqRo irrOAuthRoleAdd fAuthRoleAdd c.authRoleAdd AuthRoleAddReqC.name _ E hu23 (fun x => roleAdd_ro fAuthRoleAdd x)) $$ DAuthRoleAdd with #DAuthRoleAdd
  imod (optDecO_reqRo irrOAuthRoleDelete fAuthRoleDelete c.authRoleDelete AuthRoleDeleteReqC.role _ E hu24 (fun x => roleDelete_ro fAuthRoleDelete x)) $$ DAuthRoleDelete with #DAuthRoleDelete
  imod (optDecO_reqRo irrOAuthRoleGet fAuthRoleGet c.authRoleGet AuthRoleGetReqC.role _ E hu25 (fun x => roleGet_ro fAuthRoleGet x)) $$ DAuthRoleGet with #DAuthRoleGet
  imod (optDecO_req irrOAuthRoleGrantPermission fAuthRoleGrantPermission c.authRoleGrantPermission _ _ E (fun x hx hn => grantPermDecSt_is fAuthRoleGrantPermission x ((authRoleGrantPermissionReqLevels_valid x).1 (hu26 x hx)) (fun p hp => hr6 x p hx hp) hn E)) $$ DAuthRoleGrantPermission with #DAuthRoleGrantPermission
  imod (optDecO_reqRo irrOAuthRoleRevokePermission fAuthRoleRevokePermission c.authRoleRevokePermission _ _ E hu27 (fun x => revokePerm_ro fAuthRoleRevokePermission x)) $$ DAuthRoleRevokePermission with #DAuthRoleRevokePermission
  imod (optDecO_reqRo irrOClusterVersionSet fClusterVersionSet c.clusterVersionSet ClusterVersionSetReqC.ver _ E hu28 (fun x => clusterVersionSet_ro fClusterVersionSet x)) $$ DClusterVersionSet with #DClusterVersionSet
  imod (optDecO_req irrOClusterMemberAttrSet fClusterMemberAttrSet c.clusterMemberAttrSet _ _ E (fun x hx hn => memberAttrSetDecSt_is fClusterMemberAttrSet x ((clusterMemberAttrSetReqLevels_valid x).1 (hu29 x hx)) (hr5 x hx) E)) $$ DClusterMemberAttrSet with #DClusterMemberAttrSet
  imod (optDecO_reqRo irrODowngradeInfoSet fDowngradeInfoSet c.downgradeInfoSet _ _ E hu30 (fun x => downgradeInfoSet_ro fDowngradeInfoSet x)) $$ DDowngradeInfoSet with #DDowngradeInfoSet
  ihave #DDowngradeVersionTest := optDecO_present irrODowngradeVersionTest fDowngradeVersionTest c.downgradeVersionTest $$ DDowngradeVersionTest
  imodintro
  unfold internalRaftRequestIs
  simp only [irrOfC]
  dsimp only [irrWRange, irrWPut, irrWDeleteRange, irrWTxn, irrWCompaction, irrWLeaseRevoke, irrWHeader, irrWAuthUserDelete, irrWAuthUserGet, irrWAuthRoleAdd, irrWAuthRoleDelete, irrWAuthRoleGet, irrWClusterVersionSet]
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexact ID
  isplitr
  · iexists fHeader; iframe Header; try simp only []
    iexact DHeader
  isplitr
  · iexists fRange; iframe Range; try simp only []
    iexact DRange
  isplitr
  · iexists fPut; iframe Put; try simp only []
    iexact DPut
  isplitr
  · iexists fDeleteRange; iframe DeleteRange; try simp only []
    iexact DDeleteRange
  isplitr
  · iexists fTxn; iframe Txn; try simp only []
    iexact DTxn
  isplitr
  · iexists fCompaction; iframe Compaction; try simp only []
    iexact DCompaction
  isplitr
  · iexists fLeaseGrant; iframe LeaseGrant; try simp only []
    iexact DLeaseGrant
  isplitr
  · iexists fLeaseRevoke; iframe LeaseRevoke; try simp only []
    iexact DLeaseRevoke
  isplitr
  · iexists fAlarm; iframe Alarm; try simp only []
    iexact DAlarm
  isplitr
  · iexists fLeaseCheckpoint; iframe LeaseCheckpoint; try simp only []
    iexact DLeaseCheckpoint
  isplitr
  · iexists fAuthEnable; iframe AuthEnable; try simp only []
    iexact DAuthEnable
  isplitr
  · iexists fAuthDisable; iframe AuthDisable; try simp only []
    iexact DAuthDisable
  isplitr
  · iexists fAuthStatus; iframe AuthStatus; try simp only []
    iexact DAuthStatus
  isplitr
  · iexists fAuthenticate; iframe Authenticate; try simp only []
    iexact DAuthenticate
  isplitr
  · iexists fAuthUserAdd; iframe AuthUserAdd; try simp only []
    iexact DAuthUserAdd
  isplitr
  · iexists fAuthUserDelete; iframe AuthUserDelete; try simp only []
    iexact DAuthUserDelete
  isplitr
  · iexists fAuthUserGet; iframe AuthUserGet; try simp only []
    iexact DAuthUserGet
  isplitr
  · iexists fAuthUserChangePassword; iframe AuthUserChangePassword; try simp only []
    iexact DAuthUserChangePassword
  isplitr
  · iexists fAuthUserGrantRole; iframe AuthUserGrantRole; try simp only []
    iexact DAuthUserGrantRole
  isplitr
  · iexists fAuthUserRevokeRole; iframe AuthUserRevokeRole; try simp only []
    iexact DAuthUserRevokeRole
  isplitr
  · iexists fAuthUserList; iframe AuthUserList; try simp only []
    iexact DAuthUserList
  isplitr
  · iexists fAuthRoleList; iframe AuthRoleList; try simp only []
    iexact DAuthRoleList
  isplitr
  · iexists fAuthRoleAdd; iframe AuthRoleAdd; try simp only []
    iexact DAuthRoleAdd
  isplitr
  · iexists fAuthRoleDelete; iframe AuthRoleDelete; try simp only []
    iexact DAuthRoleDelete
  isplitr
  · iexists fAuthRoleGet; iframe AuthRoleGet; try simp only []
    iexact DAuthRoleGet
  isplitr
  · iexists fAuthRoleGrantPermission; iframe AuthRoleGrantPermission; try simp only []
    iexact DAuthRoleGrantPermission
  isplitr
  · iexists fAuthRoleRevokePermission; iframe AuthRoleRevokePermission; try simp only []
    iexact DAuthRoleRevokePermission
  isplitr
  · iexists fClusterVersionSet; iframe ClusterVersionSet; try simp only []
    iexact DClusterVersionSet
  isplitr
  · iexists fClusterMemberAttrSet; iframe ClusterMemberAttrSet; try simp only []
    iexact DClusterMemberAttrSet
  isplitr
  · iexists fDowngradeInfoSet; iframe DowngradeInfoSet; try simp only []
    iexact DDowngradeInfoSet
  iexists fDowngradeVersionTest; iframe DowngradeVersionTest; try simp only []
  iexact DDowngradeVersionTest


end bridge

end apply
end EtcdGrove
end Perennial
