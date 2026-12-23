/-
**A decoded `InternalRaftRequest` holds its request** (#37 IRR step 2a-ii, 2026-12-05): the bridge from the decoded
message, before its final freeze (`irrDecSt`, `InternalRaftRequest.PbModelUnmarshal.specDec`'s post), to the apply
package's `internalRaftRequestFullIs` (kvscw-r1: with `Physical` and `Ver`) of its content read as the model (`irrOfC`), for a content the model holds
(`irrRepr`) whose unknown fields are as the decoder leaves them (`irrUfValid`): `irrDecSt_is`, which
`pbutil.MustUnmarshalMessage`'s `InternalRaftRequest` case applies.

Why from the decoding state and not from the frozen object (`irrOwnC`): three of the request predicates name an
invariant of their own on a sub-message's size cache (`txn.putRequestIs`, `auth.userOptsIs` inside
`authUserAddIs`, `auth.ownPermW` inside `authRoleGrantPermissionIs`), which protobuf's `pbMsg` invariant of a frozen
object cannot give; from the decoding state, where every sub-message is owned whole (`PutRequest`s inside a
transaction too), each such cache goes into the predicate's own invariant. The other cells are persisted.

An empty `RangeEnd` (and `Key`) of a decoded `RangeRequest`, `DeleteRangeRequest` or `Compare` is `nil`: its decoding
state's elimination law says so, which gives the predicates' `esl = slice.nil ∨ e ≠ []` and, through
`txn.rangeEndOf_ok`, the range end as decoded (`rangeOfC`, `delOfC`, `cmpOfC`).

**Laws only** (#37 "(B): laws first", 2026-12-05, pb37-h-irrlaws): the proof reads the decoded messages through
their instances' elimination laws (`etcdserverpb/PbIrrElim.lean`, `membershippb/PbElim.lean`, `authpb/PbElim.lean`)
and builds the request predicates through their packages' introduction laws (`txn/RequestsIntro.lean`,
`auth/RequestsIntro.lean`, `client/v3/InvCmpIntro.lean`, `apply/InvRequestIntro.lean`) and the model's equations
(`apply/IrrModelEqs.lean`); it unfolds no definition of another module.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvRequestIntro
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.IrrModelEqs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.RequestsIntro
public import Proof.go_etcd_io.etcd.server.v3.auth.RequestsIntro
public import Proof.go_etcd_io.etcd.client.v3.InvCmpIntro
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbIrrElim
public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbElim
public import Proof.go_etcd_io.etcd.api.v3.authpb.PbElim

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
  rw [keyFits_iff] at hk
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

section bridge
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ## The KV requests -/

/-- **A decoded `RangeRequest` holds its get.** -/
theorem rangeReqDecSt_is (l : Loc) (r : RangeReqC) (hk : keyFits r.key) (E : CoPset) :
    rangeReqDecSt (GF := GF) l r ⊢ |={E}=> txn.rangeRequestIs l (rangeOfC r) ∗
      pbLvRo etcdserverpb.RangeRequest l r.uf := by
  iintro H
  imod (rangeReqDecSt_elim l r E) $$ H with ⟨%Hl0, -, #HUf, %ks, %rs, #Key, #Hk, #RangeEnd, #Hv, #Limit, #Revision,
    #SortOrder, #SortTarget, #Serializable, #KeysOnly, #CountOnly, #MinModRevision, #MaxModRevision,
    #MinCreateRevision, #MaxCreateRevision, %Hn⟩
  ihave %Hkl := ownSlice_len _ _ _ $$ Hk
  ihave %Hel := ownSlice_len _ _ _ $$ Hv
  imodintro
  iframe HUf
  iapply txn.rangeRequestIs_intro
  isplitr
  · ipureintro; exact Hl0
  iexists ks, rs, r.key, r.rangeEnd, r.revision, r.limit, r.sortOrder, r.sortTarget, r.serializable,
    r.keysOnly, r.countOnly, r.minModRevision, r.maxModRevision, r.minCreateRevision, r.maxCreateRevision
  iframe Key Hk RangeEnd Hv Limit Revision SortOrder SortTarget Serializable KeysOnly CountOnly MinModRevision
    MaxModRevision MinCreateRevision MaxCreateRevision
  ipureintro
  refine ⟨?_, keyLen_ok Hkl hk, nil_or_ne Hn.2⟩
  rw [rangeOfC_eq, rangeEndOf_dec Hel Hn.2]

/-- **A decoded `DeleteRangeRequest` holds its delete.** -/
theorem delRangeReqDecSt_is (l : Loc) (r : DelRangeReqC) (hk : keyFits r.key) (E : CoPset) :
    delRangeReqDecSt (GF := GF) l r ⊢ |={E}=> txn.deleteRangeRequestIs l (delOfC r) ∗
      pbLvRo etcdserverpb.DeleteRangeRequest l r.uf := by
  iintro H
  imod (delRangeReqDecSt_elim l r E) $$ H with ⟨%Hl0, -, #HUf, %ks, %rs, #Key, #Hk, #RangeEnd, #Hv, #PrevKv, %Hn⟩
  ihave %Hkl := ownSlice_len _ _ _ $$ Hk
  ihave %Hel := ownSlice_len _ _ _ $$ Hv
  imodintro
  iframe HUf
  iapply txn.deleteRangeRequestIs_intro
  isplitr
  · ipureintro; exact Hl0
  iexists ks, rs, r.key, r.rangeEnd, r.prevKv
  iframe Key Hk RangeEnd Hv PrevKv
  ipureintro
  refine ⟨?_, keyLen_ok Hkl hk, nil_or_ne Hn.2⟩
  rw [delOfC_eq, rangeEndOf_dec Hel Hn.2]

/-- A request's put has its `state` cell shared, in the request predicate's own invariant. -/
theorem putRequestIs_state (l : Loc) (o : OpFull) :
    txn.putRequestIs (GF := GF) l o ⊢ pbStateInv etcdserverpb.PutRequest l := by
  unfold txn.putRequestIs
  iintro ⟨-, %ks, %vs, %k, %v, %lease, %pk, %iv, %il, -, -, -, -, -, -, -, -, ⟨%uf, ⟨%γ, #Hinv⟩, -⟩, -, -⟩
  iapply (pbStateInv_of_cacheInv _ _ uf γ)
  iexact Hinv

/-- **A decoded `PutRequest` holds its put**, its size cache into the request predicate's own invariant
(`txn.putRequestIs_alloc`). -/
theorem putReqDecSt_is (l : Loc) (r : PutReqC) (hk : keyFits r.key) (E : CoPset) :
    putReqDecSt (GF := GF) l r ⊢ |={E}=> txn.putRequestIs l (putOfC r) ∗
      pbLvRo etcdserverpb.PutRequest l r.uf := by
  iintro H
  imod (putReqDecSt_elim l r E) $$ H with ⟨%Hl0, Hsc, #HUf, %ks, %vs, #Key, #Hk, #Value, #Hv, #Lease, #PrevKv,
    #IgnoreValue, #IgnoreLease⟩
  ihave %Hkl := ownSlice_len _ _ _ $$ Hk
  imod (txn.putRequestIs_alloc E l (putOfC r) ks vs r.key r.value r.lease r.prevKv r.ignoreValue r.ignoreLease
    r.uf Hl0 (putOfC_eq r) (keyLen_ok Hkl hk)) $$ [Hsc] with HP
  · iframe Key Hk Value Hv Lease PrevKv IgnoreValue IgnoreLease Hsc HUf
  ihave #HP := HP
  ihave #HSt := putRequestIs_state _ _ $$ HP
  imodintro
  unfold pbLvRo
  iframe HP HUf HSt

/-! ## A transaction -/

/-- A decoded comparison's operand, as `txn.compareIs` reads it (its target in the enumeration, its member of its
target's kind). -/
theorem cmpTU_is (c : CmpC) (iv : GoInterface)
    (hm : ∀ t, cmpTUCode c.targetUnion = some t → t = c.target) :
    cmpTUAt (GF := GF) iv DFrac.discard DFrac.discard c.targetUnion ⊢
      compareUnionAt iv (cmpOfC c) ∗ ⌜∀ (T : go.GoType) (w : Loc), iv = interface.mkOk T #w → w ≠ null⌝ := by
  rcases htu : c.targetUnion with _ | (x | x | x | bs | x)
  · iintro H
    ihave %h := cmpTUAt_none_elim _ _ _ $$ H
    subst h
    isplitl
    · iapply (compareUnionAt_nil (cmpOfC c) (by rw [cmpOfC_num, htu, cmpNumOf_none])
        (by rw [cmpOfC_val, htu, cmpValOf_none]))
    · ipureintro; intro T w h; cases h
  · iintro H
    icases cmpTUAt_version_elim _ _ _ _ $$ H with ⟨%p, ⟨%h, %hp⟩, #H⟩
    subst h
    have hc := hm (W32 0) (by rw [htu, cmpTUCode_version])
    have e : (cmpOfC c).target = .version := by rw [cmpOfC_target, ← hc, cmpTargetOfCode_zero]
    isplitl
    · iapply (compareUnionAt_version (cmpOfC c) p e (by rw [cmpOfC_val, htu, cmpValOf_version]))
      rw [cmpOfC_num, htu, cmpNumOf_version]
      iexact H
    · ipureintro; intro T w h; obtain ⟨-, rfl⟩ := mkOk_inj (sem := sem) h; exact hp
  · iintro H
    icases cmpTUAt_createRevision_elim _ _ _ _ $$ H with ⟨%p, ⟨%h, %hp⟩, #H⟩
    subst h
    have hc := hm (W32 1) (by rw [htu, cmpTUCode_createRevision])
    have e : (cmpOfC c).target = .create := by rw [cmpOfC_target, ← hc, cmpTargetOfCode_one]
    isplitl
    · iapply (compareUnionAt_create (cmpOfC c) p e (by rw [cmpOfC_val, htu, cmpValOf_createRevision]))
      rw [cmpOfC_num, htu, cmpNumOf_createRevision]
      iexact H
    · ipureintro; intro T w h; obtain ⟨-, rfl⟩ := mkOk_inj (sem := sem) h; exact hp
  · iintro H
    icases cmpTUAt_modRevision_elim _ _ _ _ $$ H with ⟨%p, ⟨%h, %hp⟩, #H⟩
    subst h
    have hc := hm (W32 2) (by rw [htu, cmpTUCode_modRevision])
    have e : (cmpOfC c).target = .mod := by rw [cmpOfC_target, ← hc, cmpTargetOfCode_two]
    isplitl
    · iapply (compareUnionAt_mod (cmpOfC c) p e (by rw [cmpOfC_val, htu, cmpValOf_modRevision]))
      rw [cmpOfC_num, htu, cmpNumOf_modRevision]
      iexact H
    · ipureintro; intro T w h; obtain ⟨-, rfl⟩ := mkOk_inj (sem := sem) h; exact hp
  · iintro H
    icases cmpTUAt_value_elim _ _ _ _ $$ H with ⟨%p, %s, ⟨%h, %hp⟩, #H, #HB⟩
    subst h
    have hc := hm (W32 3) (by rw [htu, cmpTUCode_value])
    have e : (cmpOfC c).target = .value := by rw [cmpOfC_target, ← hc, cmpTargetOfCode_three]
    isplitl
    · iapply (compareUnionAt_value (cmpOfC c) p s e (by rw [cmpOfC_num, htu, cmpNumOf_value]))
      rw [cmpOfC_val, htu, cmpValOf_value]
      iframe H HB
    · ipureintro; intro T w h; obtain ⟨-, rfl⟩ := mkOk_inj (sem := sem) h; exact hp
  · iintro H
    icases cmpTUAt_lease_elim _ _ _ _ $$ H with ⟨%p, ⟨%h, %hp⟩, #H⟩
    subst h
    have hc := hm (W32 4) (by rw [htu, cmpTUCode_lease])
    have e : (cmpOfC c).target = .lease := by rw [cmpOfC_target, ← hc, cmpTargetOfCode_four]
    isplitl
    · iapply (compareUnionAt_lease (cmpOfC c) p e (by rw [cmpOfC_val, htu, cmpValOf_lease]))
      rw [cmpOfC_num, htu, cmpNumOf_lease]
      iexact H
    · ipureintro; intro T w h; obtain ⟨-, rfl⟩ := mkOk_inj (sem := sem) h; exact hp

/-- A frozen `RangeRequest` whose empty `bytes` fields are `nil` (as decoded) holds its get. -/
theorem rangeReqRoC_isC (l : Loc) (r : RangeReqC) (hk : keyFits r.key) :
    rangeReqRoC (GF := GF) l r ∗ rangeReqBytesNil l r ⊢ txn.rangeRequestIs l (rangeOfC r) ∗
      pbUfRo etcdserverpb.RangeRequest l r.uf := by
  unfold rangeReqRoC rangeReqCells rangeReqFields rangeReqBytesNil
  iintro ⟨⟨%Hl0, ⟨%s1, %s2, ⟨#F1, #F2, #F3, #F4, #F5, #F6, #F7, #F8, #F9, #F10, #F11, #F12, #F13⟩, #HK, #HE⟩, #HM, -⟩,
    %t1, %t2, #N1, #N2, %Hn⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ F2 N2
  subst h1
  ihave %Hkl := ownSlice_len _ _ _ $$ HK
  ihave %Hel := ownSlice_len _ _ _ $$ HE
  isplitl
  · iapply txn.rangeRequestIs_intro
    isplitr
    · ipureintro; exact Hl0
    iexists s1, s2, r.key, r.rangeEnd, r.revision, r.limit, r.sortOrder, r.sortTarget, r.serializable,
      r.keysOnly, r.countOnly, r.minModRevision, r.maxModRevision, r.minCreateRevision, r.maxCreateRevision
    iframe F1 HK F2 HE F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13
    ipureintro
    refine ⟨?_, keyLen_ok Hkl hk, nil_or_ne Hn.2⟩
    rw [rangeOfC_eq, rangeEndOf_dec Hel Hn.2]
  · iapply pbMsg_ufRo; iexact HM

/-- A frozen `DeleteRangeRequest` whose empty `bytes` fields are `nil` (as decoded) holds its delete. -/
theorem delRangeReqRoC_isC (l : Loc) (r : DelRangeReqC) (hk : keyFits r.key) :
    delRangeReqRoC (GF := GF) l r ∗ delRangeReqBytesNil l r ⊢ txn.deleteRangeRequestIs l (delOfC r) ∗
      pbUfRo etcdserverpb.DeleteRangeRequest l r.uf := by
  unfold delRangeReqRoC delRangeReqCells delRangeReqFields delRangeReqBytesNil
  iintro ⟨⟨%Hl0, ⟨%s1, %s2, ⟨#F1, #F2, #F3⟩, #HK, #HE⟩, #HM, -⟩, %t1, %t2, #N1, #N2, %Hn⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ F2 N2
  subst h1
  ihave %Hkl := ownSlice_len _ _ _ $$ HK
  ihave %Hel := ownSlice_len _ _ _ $$ HE
  isplitl
  · iapply txn.deleteRangeRequestIs_intro
    isplitr
    · ipureintro; exact Hl0
    iexists s1, s2, r.key, r.rangeEnd, r.prevKv
    iframe F1 HK F2 HE F3
    ipureintro
    refine ⟨?_, keyLen_ok Hkl hk, nil_or_ne Hn.2⟩
    rw [delOfC_eq, rangeEndOf_dec Hel Hn.2]
  · iapply pbMsg_ufRo; iexact HM

/-- A frozen `PutRequest` holds its put. -/
theorem putReqRoC_isC (l : Loc) (r : PutReqC) (hk : keyFits r.key) :
    putReqRoC (GF := GF) l r ⊢ txn.putRequestIs l (putOfC r) ∗ pbUfRo etcdserverpb.PutRequest l r.uf := by
  iintro #H
  isplitl
  · rw [putOfC_eq]
    iapply txn.putRequestIs_of_roC l r (by rw [keyFits_iff] at hk; omega)
    iexact H
  · iunfold putReqRoC at H
    icases H with ⟨-, -, #HM, -⟩
    iapply pbMsg_ufRo; iexact HM

/-- **A frozen `Compare` whose empty `bytes` fields are `nil` (as decoded) holds its comparison.** -/
theorem cmpRoC_isC (l : Loc) (c : CmpC) (hc : cmpCOk c) :
    cmpRoC (GF := GF) l c ∗ cmpBytesNil l c ⊢ txn.compareIs l (cmpOfC c) ∗ pbUfRo etcdserverpb.Compare l c.uf := by
  obtain ⟨hr, ht, hm, hk⟩ := (cmpCOk_iff c).1 hc
  unfold cmpRoC cmpCells cmpFields cmpBytesNil
  iintro ⟨⟨%Hl0, ⟨%ks, %rs, %tu, ⟨#Result, #Target, #Key, #RangeEnd, #TargetUnion⟩, #Hk, #Hv, #HT⟩, #HM, -⟩,
    %t1, %t2, #N1, #N2, %Hn⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ RangeEnd N2
  subst h1
  ihave %Hkl := ownSlice_len _ _ _ $$ Hk
  ihave %Hel := ownSlice_len _ _ _ $$ Hv
  ihave ⟨#HU, %HU0⟩ := cmpTU_is c tu hm $$ HT
  isplitl
  · iapply txn.compareIs_intro
    isplitr
    · ipureintro; exact Hl0
    iexists ks, rs, c.rangeEnd, tu
    have e1 : (cmpOfC c).op.code = c.result := by rw [cmpOfC_op]; exact cmpOpOfCode_code _ hr
    have e2 : (cmpOfC c).target.code = c.target := by rw [cmpOfC_target]; exact cmpTargetOfCode_code _ ht
    rw [e1, e2, cmpOfC_key, cmpOfC_rangeEnd]
    iframe Result Target Key Hk RangeEnd Hv TargetUnion HU
    ipureintro
    exact ⟨(rangeEndOf_dec Hel Hn.2).symm, HU0, keyLen_ok Hkl hk, nil_or_ne Hn.2⟩
  · iapply pbMsg_ufRo; iexact HM

/-- Frozen comparisons, each holding its comparison. -/
theorem cmpsRoC_isL : ∀ (ps : List Loc) (cs : List CmpC), (∀ c ∈ cs, cmpCOk c) →
    ([∗list] p;c ∈ ps;cs, cmpRoC (GF := GF) p c) ∗ ([∗list] p;c ∈ ps;cs, cmpBytesNil p c) ⊢
      ([∗list] c;p ∈ cs.map cmpOfC;ps, txn.compareIs p c) ∗
        [∗list] p;c ∈ ps;cs, pbUfRo etcdserverpb.Compare p c.uf
  | [], cs, _ => by
    iintro ⟨H, -⟩
    ihave %h := BigSepL2.bigSepL2_nil_inv_left $$ H
    subst h
    rw [List.map_nil]
    isplitl
    · iapply BigSepL2.bigSepL2_nil.2; itrivial
    · iapply BigSepL2.bigSepL2_nil.2; itrivial
  | p :: ps, cs, hu => by
    iintro ⟨H, N⟩
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H with ⟨%c, %cs', %e, H1, Hs⟩
    subst e
    icases BigSepL2.bigSepL2_cons.1 $$ N with ⟨N1, Ns⟩
    ihave ⟨H1, U1⟩ := cmpRoC_isC p c (hu c (List.mem_cons_self ..)) $$ [$H1 $N1]
    ihave ⟨Hs, Us⟩ := cmpsRoC_isL ps cs' (fun c' hc' => hu c' (List.mem_cons_of_mem _ hc')) $$ [$Hs $Ns]
    rw [List.map_cons]
    isplitl [H1 Hs]
    · iapply BigSepL2.bigSepL2_cons.2
      iframe H1 Hs
    · iapply BigSepL2.bigSepL2_cons.2
      iframe U1 Us

mutual
/-- **A frozen `RequestOp` whose empty `bytes` fields are `nil` (as decoded) holds its operation** (by structural
recursion). -/
theorem reqOpRoC_isW (l : Loc) : ∀ c : ReqOpC, reqOpCOk c →
    reqOpRoC (GF := GF) l c ∗ reqOpBytesNil l c ⊢ txn.requestOpIsW l (reqOpOfC c) ∗ reqOpUfRo l c
  | ⟨none, uf⟩, hok => absurd hok (reqOpCOk_none uf)
  | ⟨some (.range r), uf⟩, hok => by
    rw [reqOpOfC_range]
    simp only [reqOpRoC, reqOpURo, reqOpBytesNil, reqOpUBytesNil, reqOpUfRo, reqOpUUfRo]
    iintro ⟨⟨%hp, ⟨%iv, #HR, %w, %q, %hiv, #HW, #HQ⟩, #HM, -⟩, %iv', #HR', %w', %q', %hiv', #HW', #HN⟩
    ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HR HR'
    subst h1
    obtain ⟨hiv, -⟩ := hiv
    obtain ⟨-, rfl⟩ := mkOk_inj (sem := sem) (hiv.symm.trans hiv'.1)
    ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
    subst hiv h2
    ihave ⟨#HI, #HU⟩ := rangeReqRoC_isC q r ((reqOpCOk_range r uf).1 hok) $$ [$HQ $HN]
    ihave #HMu := pbMsg_ufRo etcdserverpb.RequestOp l uf $$ HM
    isplitl
    · iapply (txn.requestOpIsW_get_intro l w q _ hp)
      iframe HR HW HI
    · iframe HMu
      iexists _; iframe HR
      iexists w, q
      iframe HW HU
      ipureintro; rfl
  | ⟨some (.put r), uf⟩, hok => by
    rw [reqOpOfC_put]
    simp only [reqOpRoC, reqOpURo, reqOpUfRo, reqOpUUfRo]
    iintro ⟨⟨%hp, ⟨%iv, #HR, %w, %q, %hiv, #HW, #HQ⟩, #HM, -⟩, -⟩
    obtain ⟨hiv, -⟩ := hiv
    subst hiv
    ihave ⟨#HI, #HU⟩ := putReqRoC_isC q r ((reqOpCOk_put r uf).1 hok) $$ HQ
    ihave #HMu := pbMsg_ufRo etcdserverpb.RequestOp l uf $$ HM
    isplitl
    · iapply (txn.requestOpIsW_put_intro l w q _ hp)
      iframe HR HW HI
    · iframe HMu
      iexists _; iframe HR
      iexists w, q
      iframe HW HU
      ipureintro; rfl
  | ⟨some (.delRange r), uf⟩, hok => by
    rw [reqOpOfC_delRange]
    simp only [reqOpRoC, reqOpURo, reqOpBytesNil, reqOpUBytesNil, reqOpUfRo, reqOpUUfRo]
    iintro ⟨⟨%hp, ⟨%iv, #HR, %w, %q, %hiv, #HW, #HQ⟩, #HM, -⟩, %iv', #HR', %w', %q', %hiv', #HW', #HN⟩
    ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HR HR'
    subst h1
    obtain ⟨hiv, -⟩ := hiv
    obtain ⟨-, rfl⟩ := mkOk_inj (sem := sem) (hiv.symm.trans hiv'.1)
    ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
    subst hiv h2
    ihave ⟨#HI, #HU⟩ := delRangeReqRoC_isC q r ((reqOpCOk_delRange r uf).1 hok) $$ [$HQ $HN]
    ihave #HMu := pbMsg_ufRo etcdserverpb.RequestOp l uf $$ HM
    isplitl
    · iapply (txn.requestOpIsW_delete_intro l w q _ hp)
      iframe HR HW HI
    · iframe HMu
      iexists _; iframe HR
      iexists w, q
      iframe HW HU
      ipureintro; rfl
  | ⟨some (.txn t), uf⟩, hok => by
    rw [reqOpOfC_txn]
    simp only [reqOpRoC, reqOpURo, reqOpBytesNil, reqOpUBytesNil, reqOpUfRo, reqOpUUfRo]
    iintro ⟨⟨%hp, ⟨%iv, #HR, %w, %q, %hiv, #HW, HQ⟩, #HM, -⟩, %iv', #HR', %w', %q', %hiv', #HW', #HN⟩
    ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HR HR'
    subst h1
    obtain ⟨hiv, -⟩ := hiv
    obtain ⟨-, rfl⟩ := mkOk_inj (sem := sem) (hiv.symm.trans hiv'.1)
    ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
    subst hiv h2
    ihave ⟨#HI, #HU⟩ := txnReqRoC_isW q t ((reqOpCOk_txn t uf).1 hok) $$ [$HQ $HN]
    ihave #HMu := pbMsg_ufRo etcdserverpb.RequestOp l uf $$ HM
    isplitl
    · iapply (txn.requestOpIsW_txn_intro l w q (txnOfC t) hp)
      iframe HR HW HI
    · iframe HMu
      iexists _; iframe HR
      iexists w, q
      iframe HW HU
      ipureintro; rfl
/-- **A frozen `TxnRequest` whose empty `bytes` fields are `nil` (as decoded) holds its wire transaction.** -/
theorem txnReqRoC_isW (l : Loc) : ∀ t : TxnReqC, txnReqCOk t →
    txnReqRoC (GF := GF) l t ∗ txnReqBytesNil l t ⊢ txn.txnRequestIsW l (txnOfC t) ∗ txnReqUfRo l t
  | .mk cs ss fs uf, hok => by
    have hok' := (txnReqCOk_mk cs ss fs uf).1 hok
    rw [txnOfC_mk]
    simp only [txnReqRoC, txnReqBytesNil, txnReqUfRo]
    iintro ⟨⟨%Hl0, ⟨⟨%s1, %ps1, #A1, #A2, A3⟩, ⟨%s2, %ps2, #B1, #B2, B3⟩, ⟨%s3, %ps3, #C1, #C2, C3⟩⟩, #HM, -⟩,
      ⟨%s1', %ps1', #A1', #A2', #A3'⟩, ⟨%s2', %ps2', #B1', #B2', #B3'⟩, ⟨%s3', %ps3', #C1', #C2', #C3'⟩⟩
    ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ A1 A1'
    ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ B1 B1'
    ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ C1 C1'
    subst h1 h2 h3
    ihave %h1 := ownSlice_agree _ _ _ _ _ $$ A2 A2'
    ihave %h2 := ownSlice_agree _ _ _ _ _ $$ B2 B2'
    ihave %h3 := ownSlice_agree _ _ _ _ _ $$ C2 C2'
    subst h1 h2 h3
    ihave ⟨#A, #UA⟩ := cmpsRoC_isL ps1 cs hok'.1 $$ [$A3 $A3']
    ihave ⟨#B, #UB⟩ := reqOpsRoC_isW ps2 ss hok'.2.1 $$ [$B3 $B3']
    ihave ⟨#C, #UC⟩ := reqOpsRoC_isW ps3 fs hok'.2.2 $$ [$C3 $C3']
    ihave #A := txn.comparesIs_of_sepL2 _ _ $$ A
    ihave #HMu := pbMsg_ufRo etcdserverpb.TxnRequest l uf $$ HM
    isplitl
    · iapply txn.txnRequestIsW_intro
      isplitr
      · ipureintro; exact Hl0
      iexists s1, s2, s3, ps1, ps2, ps3
      iframe A1 A2 A B1 B2 B C1 C2 C
    · iframe HMu
      isplitr
      · iexists s1, ps1; iframe A1 A2 UA
      isplitr
      · iexists s2, ps2; iframe B1 B2 UB
      · iexists s3, ps3; iframe C1 C2 UC
/-- Frozen `RequestOp`s, each holding its operation. -/
theorem reqOpsRoC_isW : ∀ (ps : List Loc) (cs : List ReqOpC), reqOpsCOk cs →
    reqOpsRoC (GF := GF) ps cs ∗ reqOpsBytesNil ps cs ⊢
      txn.requestOpsIsW ps (reqOpsOfC cs) ∗ reqOpsUfRo ps cs
  | [], [], _ => by
    rw [reqOpsOfC_nil]
    iintro -
    isplitl
    · iapply txn.requestOpsIsW_nil_intro
    · simp only [reqOpsUfRo]; itrivial
  | q :: qs, c :: cs, hok => by
    have hok' := (reqOpsCOk_cons c cs).1 hok
    rw [reqOpsOfC_cons]
    simp only [reqOpsRoC, reqOpsBytesNil, reqOpsUfRo]
    iintro ⟨⟨A, B⟩, #NA, #NB⟩
    ihave ⟨#A, #UA⟩ := reqOpRoC_isW q c hok'.1 $$ [$A $NA]
    ihave ⟨#B, #UB⟩ := reqOpsRoC_isW qs cs hok'.2 $$ [$B $NB]
    isplitl
    · iapply txn.requestOpsIsW_cons_intro
      iframe A B
    · iframe UA UB
  | [], _ :: _, _ => by simp only [reqOpsRoC]; iintro ⟨%h, -⟩; exact h.elim
  | _ :: _, [], _ => by simp only [reqOpsRoC]; iintro ⟨%h, -⟩; exact h.elim
end

/-- **A decoded `TxnRequest`, frozen, holds its wire transaction**; the frozen message itself (`txnReqRoC`) is what
the redacting stringer needs (`NewLoggableTxnRequest`; as-warnof, 2026-12-23). -/
theorem txnReqDecSt_isW (l : Loc) (E : CoPset) (t : TxnReqC) (hu : txnReqUfOk t) (hok : txnReqCOk t) :
    txnReqDecSt (GF := GF) l t ⊢ |={E}=> txn.txnRequestIsW l (txnOfC t) ∗ txnReqUfRo l t ∗ txnReqRoC l t := by
  iintro H
  imod (txnReqDecSt_freezeNil l E t hu) $$ H with ⟨#H, #N⟩
  ihave ⟨#HI, #HU⟩ := txnReqRoC_isW l t hok $$ [$H $N]
  imodintro
  iframe HI HU H

/-! ## The other sub-messages -/

/-- `optUfRo` of a pair of predicates, split. -/
theorem optUfRo_sep {C : Type} (U V : Loc → C → IProp GF) (p : Loc) (o : Option C) :
    optUfRo (fun q x => iprop(U q x ∗ V q x)) p o ⊢ optUfRo U p o ∗ optUfRo V p o := by
  cases o with
  | none => simp only [optUfRo]; iintro %h; isplitl <;> (ipureintro; exact h)
  | some x => simp only [optUfRo]; iintro H; iexact H

/-- An optional sub-message while decoded holds its request (`optReqIs`), and its levels' unknown fields
(`optUfRo U`), if each present one does. -/
theorem optDecO_req {W : SubW} (S : SubO (GF := GF) W) (p : Loc) (o : Option W.C) {α : Type} (f : W.C → α)
    (P : Loc → α → IProp GF) (U : Loc → W.C → IProp GF) (E : CoPset)
    (h : ∀ x, o = some x → p ≠ null → S.decSt p x ⊢ |={E}=> P p (f x) ∗ U p x) :
    optDecO S p o ⊢ |={E}=> optReqIs p (o.map f) P ∗ optUfRo U p o := by
  iintro H
  icases optDecO_cases S p o $$ H with (⟨%e, %hp⟩ | ⟨%x, ⟨%e, %hp⟩, H⟩)
  · subst e
    imodintro
    rw [Option.map_none]
    isplitl
    · iapply optReqIs_none_intro
      ipureintro; exact hp
    · simp only [optUfRo]; ipureintro; exact hp
  · subst e
    imod (h x rfl hp) $$ H with ⟨H, HU⟩
    imodintro
    rw [Option.map_some]
    isplitl [H]
    · iapply optReqIs_some_intro
      iexact H
    · simp only [optUfRo]; iexact HU

/-- As `optDecO_req`, each present one frozen first (`SubO.freeze`). -/
theorem optDecO_reqRoB {W : SubW} (S : SubO (GF := GF) W) (p : Loc) (o : Option W.C) {α : Type}
    (f : W.C → α) (P : Loc → α → IProp GF) (U : Loc → W.C → IProp GF) (E : CoPset)
    (hv : ∀ x, o = some x → lvOk (W.levels x))
    (h : ∀ x, o = some x → S.roC p x ⊢ P p (f x)) (hU : ∀ x, S.roC p x ⊢ U p x) :
    optDecO S p o ⊢ |={E}=> optReqIs p (o.map f) P ∗ optUfRo U p o :=
  optDecO_req S p o f P U E (fun x hx _ => by
    iintro H
    imod (S.freeze p x E (hv x hx)) $$ H with #H
    imodintro
    isplitr
    · iapply (h x hx); iexact H
    · iapply (hU x); iexact H)

/-- `optDecO_reqRoB` where the predicate needs nothing of the content. -/
theorem optDecO_reqRo {W : SubW} (S : SubO (GF := GF) W) (p : Loc) (o : Option W.C) {α : Type}
    (f : W.C → α) (P : Loc → α → IProp GF) (U : Loc → W.C → IProp GF) (E : CoPset)
    (hv : ∀ x, o = some x → lvOk (W.levels x))
    (h : ∀ x, S.roC p x ⊢ P p (f x)) (hU : ∀ x, S.roC p x ⊢ U p x) :
    optDecO S p o ⊢ |={E}=> optReqIs p (o.map f) P ∗ optUfRo U p o :=
  optDecO_reqRoB S p o f P U E hv (fun x _ => h x) hU

/-- A request passed on unread: set iff present; each present one frozen (`SubO.freeze`) for its unknown fields. -/
theorem optDecO_present {W : SubW} (S : SubO (GF := GF) W) (p : Loc) (o : Option W.C)
    (U : Loc → W.C → IProp GF) (E : CoPset) (hv : ∀ x, o = some x → lvOk (W.levels x))
    (hU : ∀ x, S.roC p x ⊢ U p x) :
    optDecO S p o ⊢ |={E}=> presentIs p o.isSome ∗ optUfRo U p o := by
  iintro H
  icases optDecO_cases S p o $$ H with (⟨%e, %hp⟩ | ⟨%x, ⟨%e, %hp⟩, H⟩)
  · subst e
    imodintro
    isplitl
    · iapply presentIs_intro
      ipureintro; simp [hp]
    · simp only [optUfRo]; ipureintro; exact hp
  · subst e
    imod (S.freeze p x E (hv x rfl)) $$ H with #H
    imodintro
    isplitr
    · iapply presentIs_intro
      ipureintro; simp [hp]
    · simp only [optUfRo]; iapply (hU x); iexact H

/-- As `optDecO_present`, for the `DowngradeVersionTest` field (kvscw-r1): a present one's `Ver`, read-only. -/
theorem optDecO_dvt {W : SubW} (S : SubO (GF := GF) W) (p : Loc) (o : Option W.C)
    (U : Loc → W.C → IProp GF) (E : CoPset) (hv : ∀ x, o = some x → lvOk (W.levels x))
    (hU : ∀ x, S.roC p x ⊢ U p x)
    (hV : ∀ x, S.roC p x ⊢
      ∃ v : GoString, structFieldRef etcdserverpb.DowngradeVersionTestRequest go!"Ver" p ↦□ v) :
    optDecO S p o ⊢ |={E}=> downgradeVersionTestIs p o.isSome ∗ optUfRo U p o := by
  iintro H
  icases optDecO_cases S p o $$ H with (⟨%e, %hp⟩ | ⟨%x, ⟨%e, %hp⟩, H⟩)
  · subst e
    imodintro
    isplitl
    · simp only [Option.isSome, downgradeVersionTestIs]
      ipureintro; exact hp
    · simp only [optUfRo]; ipureintro; exact hp
  · subst e
    imod (S.freeze p x E (hv x rfl)) $$ H with #H
    imodintro
    isplitr
    · simp only [Option.isSome, downgradeVersionTestIs]
      isplitr
      · ipureintro; exact hp
      · iapply (hV x); iexact H
    · simp only [optUfRo]; iapply (hU x); iexact H

/-- As `optDecO_present`, for a presence-only field (kvscw-r1a): a present one's `unknownFields`, read-only
(`presentUfIs`). -/
theorem optDecO_presentUf (T : Type) {W : SubW} (S : SubO (GF := GF) W) (p : Loc) (o : Option W.C)
    (U : Loc → W.C → IProp GF) (E : CoPset) (hv : ∀ x, o = some x → lvOk (W.levels x))
    (hU : ∀ x, S.roC p x ⊢ U p x) (hV : ∀ x, S.roC p x ⊢ ufRoIs T p) :
    optDecO S p o ⊢ |={E}=> presentUfIs T p o.isSome ∗ optUfRo U p o := by
  iintro H
  icases optDecO_cases S p o $$ H with (⟨%e, %hp⟩ | ⟨%x, ⟨%e, %hp⟩, H⟩)
  · subst e
    imodintro
    isplitl
    · simp only [Option.isSome, presentUfIs]
      ipureintro; exact hp
    · simp only [optUfRo]; ipureintro; exact hp
  · subst e
    imod (S.freeze p x E (hv x rfl)) $$ H with #H
    imodintro
    isplitr
    · simp only [Option.isSome, presentUfIs]
      isplitr
      · ipureintro; exact hp
      · iapply (hV x); iexact H
    · simp only [optUfRo]; iapply (hU x); iexact H

theorem dvt_ro (p : Loc) (x : DowngradeVersionTestReqC) :
    downgradeVersionTestReqRoC (GF := GF) p x ⊢
      ∃ v : GoString, structFieldRef etcdserverpb.DowngradeVersionTestRequest go!"Ver" p ↦□ v := by
  unfold downgradeVersionTestReqRoC downgradeVersionTestReqCells downgradeVersionTestReqFields
  iintro ⟨-, #H, -, -⟩
  iexists x.ver
  iexact H

theorem hdr_ro (p : Loc) (x : ReqHeaderC) : reqHeaderRoC (GF := GF) p x ⊢ headerIs p (headerOfC x) := by
  iintro H
  icases reqHeaderRoC_elim p x $$ H with ⟨%h, ⟨#A, #B, #C⟩⟩
  iapply headerIs_intro
  simp only [headerOfC_eq]
  isplitr
  · ipureintro; exact h
  iframe A B C

theorem compact_ro (p : Loc) (x : CompactReqC) :
    compactReqRoC (GF := GF) p x ⊢ compactionIs p x.revision := by
  iintro H
  icases compactReqRoC_elim p x $$ H with ⟨%h, ⟨#A, -⟩⟩
  iapply compactionIs_intro
  isplitr
  · ipureintro; exact h
  iframe A

/-- The compaction's `compactionIs` and its `Physical` (`compactionPhysIs`, kvscw-r1: `internalRaftRequestFullIs`). -/
theorem compact_ro_full (p : Loc) (x : CompactReqC) :
    compactReqRoC (GF := GF) p x ⊢ iprop(compactionIs p x.revision ∗ compactionPhysIs p) := by
  iintro H
  icases compactReqRoC_elim p x $$ H with ⟨%h, ⟨#A, #B⟩⟩
  isplitr
  · iapply compactionIs_intro
    isplitr
    · ipureintro; exact h
    iframe A
  iunfold compactionPhysIs
  iexists x.physical
  iexact B

theorem leaseGrant_ro (p : Loc) (x : LeaseGrantReqC) :
    leaseGrantReqRoC (GF := GF) p x ⊢ leaseGrantIs p { id := x.id, ttl := x.ttl } := by
  iintro H
  icases leaseGrantReqRoC_elim p x $$ H with ⟨%h, ⟨#A, #B⟩⟩
  iapply leaseGrantIs_intro
  isplitr
  · ipureintro; exact h
  iframe A B

theorem leaseRevoke_ro (p : Loc) (x : LeaseRevokeReqC) :
    leaseRevokeReqRoC (GF := GF) p x ⊢ leaseRevokeIs p x.id := by
  iintro H
  icases leaseRevokeReqRoC_elim p x $$ H with ⟨%h, #A⟩
  iapply leaseRevokeIs_intro
  isplitr
  · ipureintro; exact h
  iframe A

theorem leasePrimary_ro (p : Loc) (x : LeasePrimaryReqC) :
    leasePrimaryReqRoC (GF := GF) p x ⊢ leasePrimaryIs p x.id := by
  iintro H
  icases leasePrimaryReqRoC_elim p x $$ H with ⟨%h, #A⟩
  iapply leasePrimaryIs_intro
  isplitr
  · ipureintro; exact h
  iframe A

theorem alarm_ro (p : Loc) (x : AlarmReqC) :
    alarmReqRoC (GF := GF) p x ⊢
      alarmRequestIs p { action := x.action, alarm := x.alarm, memberID := x.memberID } := by
  iintro H
  icases alarmReqRoC_elim p x $$ H with ⟨%h, ⟨#A, #B, #C⟩⟩
  iapply alarmRequestIs_intro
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
    rw [List.map_nil, List.zip_nil_left]
    isplitr
    · ipureintro; rfl
    iapply BigSepL.bigSepL_nil.2; itrivial
  | p :: ps, ks => by
    iintro H
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H with ⟨%k, %ks', %e, H1, Hs⟩
    subst e
    icases checkpoints_is ps ks' $$ Hs with ⟨%hl, Hs⟩
    rw [List.map_cons, List.zip_cons_cons, List.length_cons, List.length_cons]
    isplitr
    · ipureintro; rw [hl]
    iapply BigSepL.bigSepL_cons.2
    iframe Hs
    icases leaseCheckpointRoC_elim _ _ $$ H1 with ⟨%h, ⟨A, B⟩⟩
    iapply checkpointIs_intro
    isplitr
    · ipureintro; exact h
    iframe A B

theorem leaseCheckpoint_ro (p : Loc) (x : LeaseCheckpointReqC) :
    leaseCheckpointReqRoC (GF := GF) p x ⊢
      leaseCheckpointIs p (x.checkpoints.map fun k => { id := k.id, remainingTTL := k.remainingTTL }) := by
  iintro #H
  icases leaseCheckpointReqRoC_elim p x $$ H with ⟨%h, %ss, %ps, #A, #B, #C⟩
  icases checkpoints_is ps x.checkpoints $$ C with ⟨%hl, #C⟩
  iapply leaseCheckpointIs_intro
  isplitr
  · ipureintro; exact h
  iexists ss, ps
  iframe A B C
  ipureintro; exact hl

theorem authenticate_ro (p : Loc) (x : InternalAuthReqC) :
    internalAuthReqRoC (GF := GF) p x ⊢
      authenticateIs p { name := x.name, password := x.password, simpleToken := x.simpleToken } := by
  iintro H
  icases internalAuthReqRoC_elim p x $$ H with ⟨%h, ⟨#A, #B, #C⟩⟩
  iapply authenticateIs_intro
  isplitr
  · ipureintro; exact h
  iframe A B C

theorem userDelete_ro (p : Loc) (x : AuthUserDeleteReqC) :
    authUserDeleteReqRoC (GF := GF) p x ⊢ authUserDeleteIs p x.name := by
  iintro H
  icases authUserDeleteReqRoC_elim p x $$ H with ⟨%h, #A⟩
  iapply authUserDeleteIs_intro
  iapply auth.userDeleteReqIs_intro
  isplitr
  · ipureintro; exact h
  iframe A

/-! ### A request's fields within its size (B2, 2026-12-23) -/

theorem le_lenSize_req (bs : List w8) : bs.length ≤ EtcdPb.lenSize bs := by
  unfold EtcdPb.lenSize
  split
  · rename_i h; subst h; simp
  · omega

theorem changePasswordReq_fields (x : AuthUserChangePasswordReqC) (n : Nat)
    (h : authUserChangePasswordReqSize x ≤ n) : x.hashedPassword.length ≤ n := by
  unfold authUserChangePasswordReqSize at h
  have := le_lenSize_req x.hashedPassword
  omega

theorem authUserAddReq_fields (x : AuthUserAddReqC) (n : Nat) (h : authUserAddReqSize x ≤ n) :
    x.hashedPassword.length ≤ n ∧ ∀ o, x.options = some o → o.uf.length ≤ n := by
  unfold authUserAddReqSize at h
  have := le_lenSize_req x.hashedPassword
  refine ⟨by omega, fun o ho => ?_⟩
  rw [ho] at h
  simp only [Option.map_some, EtcdPb.optLenSize, userAddOptsSize] at h
  omega

theorem grantPermReq_fields (x : AuthRoleGrantPermissionReqC) (o : PermC) (n : Nat) (ho : x.perm = some o)
    (h : authRoleGrantPermissionReqSize x ≤ n) :
    (permOfC o).key.length ≤ n ∧ (permOfC o).rangeEnd.length ≤ n := by
  unfold authRoleGrantPermissionReqSize at h
  rw [ho] at h
  simp only [Option.map_some, EtcdPb.optLenSize, permSize] at h
  have h1 := le_lenSize_req o.key
  have h2 := le_lenSize_req o.rangeEnd
  rw [permOfC_eq]
  simp only
  omega

theorem optLenSizeT_ge (t : Nat) (n : Nat) : n ≤ optLenSizeT t (some n) := by
  simp only [optLenSizeT]; omega

theorem irrSize_authUserAdd (c : IrrC) (x : irrWAuthUserAdd.C) (hx : c.authUserAdd = some x) :
    authUserAddReqSize x ≤ irrSize c := by
  have h := optLenSizeT_ge 2 (irrWAuthUserAdd.size x)
  have e : irrWAuthUserAdd.size x = authUserAddReqSize x := rfl
  unfold irrSize
  rw [hx, Option.map_some]
  omega

theorem irrSize_authUserChangePassword (c : IrrC) (x : irrWAuthUserChangePassword.C)
    (hx : c.authUserChangePassword = some x) : authUserChangePasswordReqSize x ≤ irrSize c := by
  have h := optLenSizeT_ge 2 (irrWAuthUserChangePassword.size x)
  have e : irrWAuthUserChangePassword.size x = authUserChangePasswordReqSize x := rfl
  unfold irrSize
  rw [hx, Option.map_some]
  omega

theorem irrSize_authRoleGrantPermission (c : IrrC) (x : irrWAuthRoleGrantPermission.C)
    (hx : c.authRoleGrantPermission = some x) : authRoleGrantPermissionReqSize x ≤ irrSize c := by
  have h := optLenSizeT_ge 2 (irrWAuthRoleGrantPermission.size x)
  have e : irrWAuthRoleGrantPermission.size x = authRoleGrantPermissionReqSize x := rfl
  unfold irrSize
  rw [hx, Option.map_some]
  omega

theorem userGet_ro (p : Loc) (x : AuthUserGetReqC) :
    authUserGetReqRoC (GF := GF) p x ⊢ authUserGetIs p x.name := by
  iintro H
  icases authUserGetReqRoC_elim p x $$ H with ⟨%h, #A⟩
  iapply authUserGetIs_intro
  isplitr
  · ipureintro; exact h
  iframe A

theorem changePassword_ro (p : Loc) (x : AuthUserChangePasswordReqC)
    (hsz : authUserChangePasswordReqSize x ≤ auth.reqFieldMax) :
    authUserChangePasswordReqRoC (GF := GF) p x ⊢
      authUserChangePasswordIs p { name := x.name, password := x.password, hashed := x.hashedPassword } := by
  iintro H
  icases authUserChangePasswordReqRoC_elim p x $$ H with ⟨%h, ⟨#A, #B, #C⟩⟩
  iapply authUserChangePasswordIs_intro
  isplitr
  · ipureintro; exact h
  iframe A B C
  ipureintro; exact changePasswordReq_fields x _ hsz

theorem grantRole_ro (p : Loc) (x : AuthUserGrantRoleReqC) :
    authUserGrantRoleReqRoC (GF := GF) p x ⊢ authUserGrantRoleIs p (x.user, x.role) := by
  iintro H
  icases authUserGrantRoleReqRoC_elim p x $$ H with ⟨%h, ⟨#A, #B⟩⟩
  iapply authUserGrantRoleIs_intro
  iapply auth.userGrantRoleReqIs_intro
  isplitr
  · ipureintro; exact h
  iframe A B

theorem revokeRole_ro (p : Loc) (x : AuthUserRevokeRoleReqC) :
    authUserRevokeRoleReqRoC (GF := GF) p x ⊢ authUserRevokeRoleIs p (x.name, x.role) := by
  iintro H
  icases authUserRevokeRoleReqRoC_elim p x $$ H with ⟨%h, ⟨#A, #B⟩⟩
  iapply authUserRevokeRoleIs_intro
  iapply auth.userRevokeRoleReqIs_intro
  isplitr
  · ipureintro; exact h
  iframe A B

theorem roleAdd_ro (p : Loc) (x : AuthRoleAddReqC) :
    authRoleAddReqRoC (GF := GF) p x ⊢ authRoleAddIs p x.name := by
  iintro H
  icases authRoleAddReqRoC_elim p x $$ H with ⟨%h, #A⟩
  iapply authRoleAddIs_intro
  isplitr
  · ipureintro; exact h
  iframe A

theorem roleDelete_ro (p : Loc) (x : AuthRoleDeleteReqC) :
    authRoleDeleteReqRoC (GF := GF) p x ⊢ authRoleDeleteIs p x.role := by
  iintro H
  icases authRoleDeleteReqRoC_elim p x $$ H with ⟨%h, #A⟩
  iapply authRoleDeleteIs_intro
  iapply auth.roleDeleteReqIs_intro
  isplitr
  · ipureintro; exact h
  iframe A

theorem roleGet_ro (p : Loc) (x : AuthRoleGetReqC) :
    authRoleGetReqRoC (GF := GF) p x ⊢ authRoleGetIs p x.role := by
  iintro H
  icases authRoleGetReqRoC_elim p x $$ H with ⟨%h, #A⟩
  iapply authRoleGetIs_intro
  isplitr
  · ipureintro; exact h
  iframe A

theorem revokePerm_ro (p : Loc) (x : AuthRoleRevokePermissionReqC) :
    authRoleRevokePermissionReqRoC (GF := GF) p x ⊢ authRoleRevokePermissionIs p (x.role, x.key, x.rangeEnd) := by
  iintro H
  icases authRoleRevokePermissionReqRoC_elim p x $$ H with ⟨%h, %s2, %s3, ⟨#A, #B, #C⟩, #D, #F⟩
  iapply authRoleRevokePermissionIs_intro
  iapply auth.roleRevokePermissionReqIs_intro
  isplitr
  · ipureintro; exact h
  iframe A
  isplitr
  · iexists s2; iframe B D
  iexists s3; iframe C F

theorem clusterVersionSet_ro (p : Loc) (x : ClusterVersionSetReqC) :
    clusterVersionSetReqRoC (GF := GF) p x ⊢ clusterVersionSetIs p x.ver := by
  iintro H
  icases clusterVersionSetReqRoC_elim p x $$ H with ⟨%h, #A⟩
  iapply clusterVersionSetIs_intro
  isplitr
  · ipureintro; exact h
  iframe A

theorem downgradeInfoSet_ro (p : Loc) (x : DowngradeInfoSetReqC) :
    downgradeInfoSetReqRoC (GF := GF) p x ⊢ downgradeInfoSetIs p { enabled := x.enabled, ver := x.ver } := by
  iintro H
  icases downgradeInfoSetReqRoC_elim p x $$ H with ⟨%h, ⟨#A, #B⟩⟩
  iapply downgradeInfoSetIs_intro
  isplitr
  · ipureintro; exact h
  iframe A B

/-- **A decoded `ClusterMemberAttrSetRequest` holding attributes holds its request.** -/
theorem memberAttrSetDecSt_is (p : Loc) (x : ClusterMemberAttrSetReqC) (hu : clusterMemberAttrSetReqUfValid x)
    (ha : x.memberAttributes.isSome) (E : CoPset) :
    clusterMemberAttrSetReqDecSt (GF := GF) p x ⊢ |={E}=>
      memberAttrSetIs p
        { memberID := x.memberID, name := (x.memberAttributes.map AttrsC.name).getD [], clientURLs := (x.memberAttributes.map AttrsC.clientUrls).getD [] } ∗
      memberAttrSetReqUfRo p x := by
  iintro H
  imod (clusterMemberAttrSetReqDecSt_freezeRo p x hu E) $$ H with #H
  imodintro
  ihave #HUf := clusterMemberAttrSetReqRoC_ufRo p x $$ H
  iframe HUf
  icases clusterMemberAttrSetReqRoC_elim p x $$ H with ⟨%h, %po, #A, #B, #HO⟩
  rcases hm : x.memberAttributes with _ | m
  · rw [hm] at ha; simp at ha
  rw [optAttributes_some]
  icases attrsRoC_elim po m $$ HO with ⟨%hpo, %s1, ⟨#C, #D⟩, #F⟩
  iapply memberAttrSetIs_intro
  simp only [Option.map_some, Option.getD_some]
  isplitr
  · ipureintro; exact h
  iexists po, s1
  iframe A B C D F
  ipureintro; exact hpo

/-- A request's user options have their `state` cell shared, in the predicate's own invariant. -/
theorem userOptsIs_state (o : Loc) (b : Bool) (u : GoString) :
    auth.userOptsIs (GF := GF) o b (some u) ⊢ pbStateInv authpb.UserAddOptions o := by
  unfold auth.userOptsIs
  iintro (%h | ⟨-, %uf, %u', -, -, -, -, %γ, #H⟩)
  · exact absurd h.2.2 (by simp)
  · iapply (pbStateInv_of_cacheInv _ _ u' γ); iexact H

/-- A request's permission has its `state` cell shared, in the predicate's own invariant. -/
theorem ownPermW_state (p : Loc) (w : auth.PermW) :
    auth.ownPermW (GF := GF) p w ⊢ pbStateInv authpb.Permission p := by
  unfold auth.ownPermW
  iintro ⟨-, %k, %re, %uf, %ub, -, -, -, -, -, ⟨%γ, #H⟩, -⟩
  iapply (pbStateInv_of_cacheInv _ _ ub γ); iexact H

/-- **A decoded `AuthUserAddRequest` holds its request**, its options' size cache into `auth.userOptsIs`'s own
invariant. -/
theorem authUserAddDecSt_is (p : Loc) (x : AuthUserAddReqC) (hu : authUserAddReqUfValid x) (hn : p ≠ null)
    (hsz : authUserAddReqSize x ≤ auth.reqFieldMax)
    (E : CoPset) :
    authUserAddReqDecSt (GF := GF) p x ⊢ |={E}=>
      authUserAddIs p
        { name := x.name, password := x.password, hashed := x.hashedPassword, noPassword := (x.options.map UserAddOptsC.noPassword).getD false } ∗
      authUserAddReqUfRo p x := by
  iintro H
  imod (authUserAddReqDecSt_elim p x E) $$ H with ⟨-, -, #HUf, #Name, #Password, #HashedPassword, %op, #Options, HO⟩
  rcases ho : x.options with _ | o
  · rw [optUaoDec_none]
    icases HO with %hop
    imodintro
    isplitr
    rotate_left
    · unfold authUserAddReqUfRo
      iframe HUf
      iexists op
      iframe Options
      rw [ho]; simp only [optUfRo]; ipureintro; exact hop
    iapply authUserAddIs_intro
    simp only [Option.map_none, Option.getD_none]
    isplitr
    · ipureintro; exact hn
    iframe Name Password HashedPassword
    isplitr
    · ipureintro; exact (authUserAddReq_fields x _ hsz).1
    iexists op
    iframe Options
    iapply auth.userOptsLe_intro
    iexists none
    isplitr
    · ipureintro; exact ⟨auth.userOptsUfOk_none, nofun⟩
    iapply auth.userOptsIs_intro
    ileft; ipureintro; exact ⟨hop, rfl, rfl⟩
  · rw [optUaoDec_some]
    icases userAddOptsDecSt_elim op o $$ HO with ⟨%st', %uf, %sc', Hw, HU⟩
    imod ownSlice_persist _ _ _ $$ HU with #HU
    imod (auth.userOptsIs_freeze E op st' o.noPassword uf o.uf sc') $$ [Hw HU] with #HO
    · iframe Hw HU
    ihave #HUo := auth.userOptsIs_ufRo _ _ _ $$ HO
    ihave #HSo := userOptsIs_state _ _ _ $$ HO
    imodintro
    isplitr
    rotate_left
    · unfold authUserAddReqUfRo
      iframe HUf
      iexists op
      iframe Options
      rw [ho]; simp only [optUfRo]
      unfold pbLvRo pbUfRo; iframe HSo; iexact HUo
    iapply authUserAddIs_intro
    simp only [Option.map_some, Option.getD_some]
    isplitr
    · ipureintro; exact hn
    iframe Name Password HashedPassword
    isplitr
    · ipureintro; exact (authUserAddReq_fields x _ hsz).1
    iexists op
    iframe Options
    iapply auth.userOptsLe_intro
    iexists (some o.uf)
    iframe HO
    ipureintro
    exact ⟨auth.userOptsUfOk_some _ (authUserAddReqUfValid_options hu o ho),
      fun u hu' => by cases hu'; exact (authUserAddReq_fields x _ hsz).2 o ho⟩

/-- **A decoded `AuthRoleGrantPermissionRequest` holds its request**, its permission's size cache into
`auth.ownPermW`'s own invariant. -/
theorem grantPermDecSt_is (p : Loc) (x : AuthRoleGrantPermissionReqC) (hu : authRoleGrantPermissionReqUfValid x)
    (hk : ∀ q, x.perm = some q → keyFits q.key) (hn : p ≠ null)
    (hsz : authRoleGrantPermissionReqSize x ≤ auth.reqFieldMax) (E : CoPset) :
    authRoleGrantPermissionReqDecSt (GF := GF) p x ⊢ |={E}=>
      authRoleGrantPermissionIs p (x.name, x.perm.map permOfC) ∗ grantPermReqUfRo p x := by
  iintro H
  imod (authRoleGrantPermissionReqDecSt_elim p x E) $$ H with ⟨-, -, #HUf, #Name, %pq, #Perm, HO⟩
  rcases ho : x.perm with _ | o
  · rw [optGrPermDec_none]
    icases HO with %hop
    imodintro
    isplitr
    rotate_left
    · unfold grantPermReqUfRo
      iframe HUf
      iexists pq
      iframe Perm
      rw [ho]; simp only [optUfRo]; ipureintro; exact hop
    iapply authRoleGrantPermissionIs_intro
    simp only [Option.map_none]
    iapply auth.roleGrantPermissionReqIs_none_intro
    isplitr
    · ipureintro; exact hn
    iframe Name
    iexists pq
    iframe Perm
    ipureintro; exact hop
  · rw [optGrPermDec_some]
    icases permDecSt_elim pq o $$ HO with ⟨%st', %k, %re, %uf, %sc', Hw, Hk, Hre, HU⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hw with ⟨Hw, %hq⟩
    imod ownSlice_persist _ _ _ $$ HU with #HU
    imod ownSlice_persist _ _ _ $$ Hk with #Hk
    imod ownSlice_persist _ _ _ $$ Hre with #Hre
    imod (auth.ownPermW_freeze_uf E pq (permOfC o) st' k re uf o.uf sc') $$ [Hw HU Hk Hre] with ⟨#HO, #HF⟩
    · simp only [permOfC_eq]
      isplitr
      · ipureintro; exact ⟨hq, (keyFits_iff _).1 (hk o ho)⟩
      iframe Hw HU Hk Hre
      ipureintro; exact authRoleGrantPermissionReqUfValid_perm hu o ho
    imodintro
    isplitr
    rotate_left
    · unfold grantPermReqUfRo
      iframe HUf
      iexists pq
      iframe Perm
      rw [ho]; simp only [optUfRo]
      ihave #HSo := ownPermW_state _ _ $$ HO
      unfold pbLvRo pbUfRo; iframe HSo; iexists uf; iframe HF HU
    iapply authRoleGrantPermissionIs_intro
    simp only [Option.map_some]
    iapply auth.roleGrantPermissionReqIs_some_intro
    isplitr
    · ipureintro; exact hn
    iframe Name
    iexists pq
    iframe Perm HO
    ipureintro; exact grantPermReq_fields x o _ ho hsz

/-! ## The request -/

/-! ## The request's unknown fields as `proto.MarshalIRR`'s precondition reads them -/

/-- An optional sub-message's own unknown fields give its field's `optReqIs` (F1's fix). -/
theorem optUfRo_pbReq {C α : Type} (T : Type) (uf : C → List w8) (q : Loc) (o : Option C) {o' : Option α}
    (h : o'.isSome = o.isSome) :
    optUfRo (GF := GF) (fun q x => pbLvRo T q (uf x)) q o ⊢
      optReqIs q o' (fun q _ => ufRoIs T q) := by
  cases o with
  | none =>
    cases o' with
    | none => exact .rfl
    | some _ => simp at h
  | some x =>
    cases o' with
    | none => simp at h
    | some _ =>
      exact (pbLvRo_ufRo T q (uf x)).trans (ufRoIs_intro T q (uf x))

/-- An optional sub-message's tree gives its field's `optReqIs` at some content (F1's fix). -/
theorem optUfRo_exReq {C α : Type} (U : Loc → C → IProp GF) (q : Loc) (o : Option C) {o' : Option α}
    (h : o'.isSome = o.isSome) :
    optUfRo U q o ⊢
      optReqIs q o' (fun q _ => iprop(∃ x : C, U q x)) := by
  cases o with
  | none =>
    cases o' with
    | none => exact .rfl
    | some _ => simp at h
  | some x =>
    cases o' with
    | none => simp at h
    | some _ =>
      simp only [optUfRo, optReqIs]
      iintro H
      iexists x
      iexact H

/-- A `LeaseCheckpointRequest`'s levels give its unknown fields' tree. -/
theorem leaseCheckpointReqLvRo_ufRo (l : Loc) (x : LeaseCheckpointReqC) :
    leaseCheckpointReqLvRo (GF := GF) l x ⊢ leaseCheckpointReqUfRo l x := by
  unfold leaseCheckpointReqLvRo leaseCheckpointReqUfRo
  iintro ⟨H, %s, %ps, #HS, #HB, Hs⟩
  isplitl [H]
  · iapply pbLvRo_ufRo; iexact H
  iexists s, ps
  iframe HS HB
  iapply (BigSepL2.bigSepL2_mono (fun _ _ => pbLvRo_ufRo _ _ _))
  iexact Hs

/-- A `LeaseCheckpointRequest`'s levels give its field's `optReqIs` at some content. -/
theorem optUfRo_leaseCheckpointReq {α : Type} (q : Loc) (o : Option LeaseCheckpointReqC) {o' : Option α}
    (h : o'.isSome = o.isSome) :
    optUfRo (GF := GF) (fun q (x : LeaseCheckpointReqC) => leaseCheckpointReqLvRo q x) q o ⊢
      optReqIs q o' (fun q _ => iprop(∃ x : LeaseCheckpointReqC, leaseCheckpointReqUfRo q x)) := by
  cases o with
  | none =>
    cases o' with
    | none => exact .rfl
    | some _ => simp at h
  | some x =>
    cases o' with
    | none => simp at h
    | some _ =>
      simp only [optUfRo, optReqIs]
      iintro H
      iexists x
      iapply leaseCheckpointReqLvRo_ufRo; iexact H

/-- An `AuthUserAddRequest`'s tree gives its own unknown fields (F1's fix). -/
theorem optUfRo_authUserAddReq {α : Type} (q : Loc) (o : Option AuthUserAddReqC) {o' : Option α}
    (h : o'.isSome = o.isSome) :
    optUfRo (GF := GF) (fun q (x : AuthUserAddReqC) => authUserAddReqUfRo q x) q o ⊢
      optReqIs q o' (fun q _ => ufRoIs etcdserverpb.AuthUserAddRequest q) := by
  cases o with
  | none =>
    cases o' with
    | none => exact .rfl
    | some _ => simp at h
  | some x =>
    cases o' with
    | none => simp at h
    | some _ =>
      simp only [optUfRo, optReqIs, authUserAddReqUfRo]
      iintro ⟨H, -⟩
      ihave R := (pbLvRo_ufRo etcdserverpb.AuthUserAddRequest q x.uf).trans (ufRoIs_intro etcdserverpb.AuthUserAddRequest q x.uf) $$ H
      iexact R

/-- An `AuthRoleGrantPermissionRequest`'s tree gives its own unknown fields (F1's fix). -/
theorem optUfRo_grantPermReq {α : Type} (q : Loc) (o : Option AuthRoleGrantPermissionReqC) {o' : Option α}
    (h : o'.isSome = o.isSome) :
    optUfRo (GF := GF) (fun q (x : AuthRoleGrantPermissionReqC) => grantPermReqUfRo q x) q o ⊢
      optReqIs q o' (fun q _ => ufRoIs etcdserverpb.AuthRoleGrantPermissionRequest q) := by
  cases o with
  | none =>
    cases o' with
    | none => exact .rfl
    | some _ => simp at h
  | some x =>
    cases o' with
    | none => simp at h
    | some _ =>
      simp only [optUfRo, optReqIs, grantPermReqUfRo]
      iintro ⟨H, -⟩
      ihave R := (pbLvRo_ufRo etcdserverpb.AuthRoleGrantPermissionRequest q x.uf).trans (ufRoIs_intro etcdserverpb.AuthRoleGrantPermissionRequest q x.uf) $$ H
      iexact R

/-- A `ClusterMemberAttrSetRequest`'s tree, its attributes set, gives `memberAttrUfIs` (F1's fix). -/
theorem optUfRo_memberAttrReq {α : Type} (q : Loc) (o : Option ClusterMemberAttrSetReqC) {o' : Option α}
    (h : o'.isSome = o.isSome) (ha : ∀ m, o = some m → m.memberAttributes.isSome) :
    optUfRo (GF := GF) (fun q (x : ClusterMemberAttrSetReqC) => memberAttrSetReqUfRo q x) q o ⊢
      optReqIs q o' (fun q _ => memberAttrUfIs q) := by
  cases o with
  | none =>
    cases o' with
    | none => exact .rfl
    | some _ => simp at h
  | some x =>
    cases o' with
    | none => simp at h
    | some _ =>
      obtain ⟨a, hx⟩ := Option.isSome_iff_exists.mp (ha x rfl)
      simp only [optUfRo, optReqIs, memberAttrSetReqUfRo, memberAttrUfIs, hx]
      iintro ⟨H, %qa, #Hqa, Ha⟩
      ihave R := (pbLvRo_ufRo membershippb.ClusterMemberAttrSetRequest q x.uf).trans (ufRoIs_intro membershippb.ClusterMemberAttrSetRequest q x.uf) $$ H
      iframe R
      iexists qa
      iframe Hqa
      ihave R2 := (pbLvRo_ufRo membershippb.Attributes qa a.uf).trans (ufRoIs_intro membershippb.Attributes qa a.uf) $$ Ha
      iexact R2

/-- A presence-only sub-message's own unknown fields give `presentUfIs`, its presence known (F1's fix). -/
theorem optUfRo_presentUf {C : Type} (T : Type) (uf : C → List w8) (q : Loc) (o : Option C) (b : Bool)
    (hb : b = o.isSome) (hp : q ≠ null ↔ o.isSome = true) :
    optUfRo (GF := GF) (fun q x => pbLvRo T q (uf x)) q o ⊢ presentUfIs T q b := by
  subst hb
  cases o with
  | none => exact .rfl
  | some x =>
    simp only [optUfRo, presentUfIs, Option.isSome_some]
    iintro H
    isplitr
    · ipureintro; exact hp.2 rfl
    ihave R := (pbLvRo_ufRo T q (uf x)).trans (ufRoIs_intro T q (uf x)) $$ H
    iexact R

set_option maxHeartbeats 1000000 in
/-- **A decoded request's unknown-field trees give what `proto.MarshalIRR` reads of them** (F1's fix, 2026-12-06):
`irrUfNoHdrIs` and the header's, from `irrUfRo` and the presence of its `DowngradeVersionTest`. -/
theorem irrUfNoHdrIs_of_ufRo (l : Loc) (c : IrrC) (hr : irrRepr c) :
    irrUfRo (GF := GF) l c ⊢ irrField l go!"DowngradeVersionTest" (fun q => presentIs q c.downgradeVersionTest.isSome) -∗
      irrUfNoHdrIs l (irrOfC c) ∗
        irrField l go!"Header" (fun q => optReqIs q (irrOfC c).header (fun q _ => ufRoIs etcdserverpb.RequestHeader q)) := by
  unfold irrUfRo irrUfField irrUfNoHdrIs presentIs
  dsimp only [irrWHeader_C, irrWRange_C, irrWPut_C, irrWDeleteRange_C, irrWTxn_C, irrWCompaction_C, irrWLeaseGrant_C, irrWLeaseRevoke_C, irrWAlarm_C, irrWLeaseCheckpoint_C, irrWLeasePrimary_C, irrWAuthEnable_C, irrWAuthDisable_C, irrWAuthStatus_C, irrWAuthenticate_C, irrWAuthUserAdd_C, irrWAuthUserDelete_C, irrWAuthUserGet_C, irrWAuthUserChangePassword_C, irrWAuthUserGrantRole_C, irrWAuthUserRevokeRole_C, irrWAuthUserList_C, irrWAuthRoleList_C, irrWAuthRoleAdd_C, irrWAuthRoleDelete_C, irrWAuthRoleGet_C, irrWAuthRoleGrantPermission_C, irrWAuthRoleRevokePermission_C, irrWClusterVersionSet_C, irrWClusterMemberAttrSet_C, irrWDowngradeInfoSet_C, irrWDowngradeVersionTest_C]
  iintro ⟨Hown, ⟨%qH, #HqH, VH⟩, ⟨%qR, #HqR, VR⟩, ⟨%qP, #HqP, VP⟩, ⟨%qD, #HqD, VD⟩, ⟨%qT, #HqT, VT⟩, ⟨%qC, #HqC, VC⟩, ⟨%qLG, #HqLG, VLG⟩, ⟨%qLR, #HqLR, VLR⟩, ⟨%qA, #HqA, VA⟩, ⟨%qLC, #HqLC, VLC⟩, ⟨%qLP, #HqLP, VLP⟩, -, -, -, ⟨%qAu, #HqAu, VAu⟩, ⟨%qUA, #HqUA, VUA⟩, ⟨%qUD, #HqUD, VUD⟩, ⟨%qUG, #HqUG, VUG⟩, ⟨%qUC, #HqUC, VUC⟩, ⟨%qUGR, #HqUGR, VUGR⟩, ⟨%qURR, #HqURR, VURR⟩, -, -, ⟨%qRA, #HqRA, VRA⟩, ⟨%qRD, #HqRD, VRD⟩, ⟨%qRG, #HqRG, VRG⟩, ⟨%qGP, #HqGP, VGP⟩, ⟨%qRP, #HqRP, VRP⟩, ⟨%qCV, #HqCV, VCV⟩, ⟨%qMA, #HqMA, VMA⟩, ⟨%qDI, #HqDI, VDI⟩, ⟨%qV, #HqV, VV⟩⟩ ⟨%qd, #Hqd, %Hpd⟩
  ihave %Hag := typedPointsto_agree_wand _ _ _ _ _ $$ HqV Hqd
  subst Hag
  isplitl [Hown VR VP VD VT VC VLG VLR VA VLC VLP VAu VUA VUD VUG VUC VUGR VURR VRA VRD VRG VGP VRP VCV VMA VDI VV]
  · isplitl [Hown]
    · ihave R := (pbLvRo_ufRo etcdserverpb.InternalRaftRequest l c.uf).trans (ufRoIs_intro etcdserverpb.InternalRaftRequest l c.uf) $$ Hown; iexact R
    isplitl [VR]
    · iexists qR; iframe HqR; ihave R := optUfRo_pbReq etcdserverpb.RangeRequest RangeReqC.uf qR c.range (o' := (irrOfC c).range) (by simp only [irrOfC]; cases c.range <;> rfl) $$ VR; iexact R
    isplitl [VP]
    · iexists qP; iframe HqP; ihave R := optUfRo_pbReq etcdserverpb.PutRequest PutReqC.uf qP c.put (o' := (irrOfC c).put) (by simp only [irrOfC]; cases c.put <;> rfl) $$ VP; iexact R
    isplitl [VD]
    · iexists qD; iframe HqD; ihave R := optUfRo_pbReq etcdserverpb.DeleteRangeRequest DelRangeReqC.uf qD c.deleteRange (o' := (irrOfC c).deleteRange) (by simp only [irrOfC]; cases c.deleteRange <;> rfl) $$ VD; iexact R
    isplitl [VT]
    · iexists qT; iframe HqT; ihave R := optUfRo_exReq (fun q (x : TxnReqC) => txnReqUfRo q x) qT c.txn (o' := (irrOfC c).txnW) (by simp only [irrOfC]; cases c.txn <;> rfl) $$ VT; iexact R
    isplitl [VC]
    · iexists qC; iframe HqC; ihave R := optUfRo_pbReq etcdserverpb.CompactionRequest CompactReqC.uf qC c.compaction (o' := (irrOfC c).compaction) (by simp only [irrOfC]; cases c.compaction <;> rfl) $$ VC; iexact R
    isplitl [VLG]
    · iexists qLG; iframe HqLG; ihave R := optUfRo_pbReq etcdserverpb.LeaseGrantRequest LeaseGrantReqC.uf qLG c.leaseGrant (o' := (irrOfC c).leaseGrant) (by simp only [irrOfC]; cases c.leaseGrant <;> rfl) $$ VLG; iexact R
    isplitl [VLR]
    · iexists qLR; iframe HqLR; ihave R := optUfRo_pbReq etcdserverpb.LeaseRevokeRequest LeaseRevokeReqC.uf qLR c.leaseRevoke (o' := (irrOfC c).leaseRevoke) (by simp only [irrOfC]; cases c.leaseRevoke <;> rfl) $$ VLR; iexact R
    isplitl [VA]
    · iexists qA; iframe HqA; ihave R := optUfRo_pbReq etcdserverpb.AlarmRequest AlarmReqC.uf qA c.alarm (o' := (irrOfC c).alarm) (by simp only [irrOfC]; cases c.alarm <;> rfl) $$ VA; iexact R
    isplitl [VLC]
    · iexists qLC; iframe HqLC; ihave R := optUfRo_leaseCheckpointReq qLC c.leaseCheckpoint (o' := (irrOfC c).leaseCheckpoint) (by simp only [irrOfC]; cases c.leaseCheckpoint <;> rfl) $$ VLC; iexact R
    isplitl [VLP]
    · iexists qLP; iframe HqLP; ihave R := optUfRo_pbReq etcdserverpb.LeasePrimaryRequest LeasePrimaryReqC.uf qLP c.leasePrimary (o' := (irrOfC c).leasePrimary) (by simp only [irrOfC]; cases c.leasePrimary <;> rfl) $$ VLP; iexact R
    isplitl [VAu]
    · iexists qAu; iframe HqAu; ihave R := optUfRo_pbReq etcdserverpb.InternalAuthenticateRequest InternalAuthReqC.uf qAu c.authenticate (o' := (irrOfC c).authenticate) (by simp only [irrOfC]; cases c.authenticate <;> rfl) $$ VAu; iexact R
    isplitl [VUA]
    · iexists qUA; iframe HqUA; ihave R := optUfRo_authUserAddReq qUA c.authUserAdd (o' := (irrOfC c).authUserAdd) (by simp only [irrOfC]; cases c.authUserAdd <;> rfl) $$ VUA; iexact R
    isplitl [VUD]
    · iexists qUD; iframe HqUD; ihave R := optUfRo_pbReq etcdserverpb.AuthUserDeleteRequest AuthUserDeleteReqC.uf qUD c.authUserDelete (o' := (irrOfC c).authUserDelete) (by simp only [irrOfC]; cases c.authUserDelete <;> rfl) $$ VUD; iexact R
    isplitl [VUG]
    · iexists qUG; iframe HqUG; ihave R := optUfRo_pbReq etcdserverpb.AuthUserGetRequest AuthUserGetReqC.uf qUG c.authUserGet (o' := (irrOfC c).authUserGet) (by simp only [irrOfC]; cases c.authUserGet <;> rfl) $$ VUG; iexact R
    isplitl [VUC]
    · iexists qUC; iframe HqUC; ihave R := optUfRo_pbReq etcdserverpb.AuthUserChangePasswordRequest AuthUserChangePasswordReqC.uf qUC c.authUserChangePassword (o' := (irrOfC c).authUserChangePassword) (by simp only [irrOfC]; cases c.authUserChangePassword <;> rfl) $$ VUC; iexact R
    isplitl [VUGR]
    · iexists qUGR; iframe HqUGR; ihave R := optUfRo_pbReq etcdserverpb.AuthUserGrantRoleRequest AuthUserGrantRoleReqC.uf qUGR c.authUserGrantRole (o' := (irrOfC c).authUserGrantRole) (by simp only [irrOfC]; cases c.authUserGrantRole <;> rfl) $$ VUGR; iexact R
    isplitl [VURR]
    · iexists qURR; iframe HqURR; ihave R := optUfRo_pbReq etcdserverpb.AuthUserRevokeRoleRequest AuthUserRevokeRoleReqC.uf qURR c.authUserRevokeRole (o' := (irrOfC c).authUserRevokeRole) (by simp only [irrOfC]; cases c.authUserRevokeRole <;> rfl) $$ VURR; iexact R
    isplitl [VRA]
    · iexists qRA; iframe HqRA; ihave R := optUfRo_pbReq etcdserverpb.AuthRoleAddRequest AuthRoleAddReqC.uf qRA c.authRoleAdd (o' := (irrOfC c).authRoleAdd) (by simp only [irrOfC]; cases c.authRoleAdd <;> rfl) $$ VRA; iexact R
    isplitl [VRD]
    · iexists qRD; iframe HqRD; ihave R := optUfRo_pbReq etcdserverpb.AuthRoleDeleteRequest AuthRoleDeleteReqC.uf qRD c.authRoleDelete (o' := (irrOfC c).authRoleDelete) (by simp only [irrOfC]; cases c.authRoleDelete <;> rfl) $$ VRD; iexact R
    isplitl [VRG]
    · iexists qRG; iframe HqRG; ihave R := optUfRo_pbReq etcdserverpb.AuthRoleGetRequest AuthRoleGetReqC.uf qRG c.authRoleGet (o' := (irrOfC c).authRoleGet) (by simp only [irrOfC]; cases c.authRoleGet <;> rfl) $$ VRG; iexact R
    isplitl [VGP]
    · iexists qGP; iframe HqGP; ihave R := optUfRo_grantPermReq qGP c.authRoleGrantPermission (o' := (irrOfC c).authRoleGrantPermission) (by simp only [irrOfC]; cases c.authRoleGrantPermission <;> rfl) $$ VGP; iexact R
    isplitl [VRP]
    · iexists qRP; iframe HqRP; ihave R := optUfRo_pbReq etcdserverpb.AuthRoleRevokePermissionRequest AuthRoleRevokePermissionReqC.uf qRP c.authRoleRevokePermission (o' := (irrOfC c).authRoleRevokePermission) (by simp only [irrOfC]; cases c.authRoleRevokePermission <;> rfl) $$ VRP; iexact R
    isplitl [VCV]
    · iexists qCV; iframe HqCV; ihave R := optUfRo_pbReq membershippb.ClusterVersionSetRequest ClusterVersionSetReqC.uf qCV c.clusterVersionSet (o' := (irrOfC c).clusterVersionSet) (by simp only [irrOfC]; cases c.clusterVersionSet <;> rfl) $$ VCV; iexact R
    isplitl [VMA]
    · iexists qMA; iframe HqMA; ihave R := optUfRo_memberAttrReq qMA c.clusterMemberAttrSet (o' := (irrOfC c).clusterMemberAttrSet) (by simp only [irrOfC]; cases c.clusterMemberAttrSet <;> rfl) (irrRepr_clusterMemberAttrSet hr) $$ VMA; iexact R
    isplitl [VDI]
    · iexists qDI; iframe HqDI; ihave R := optUfRo_pbReq membershippb.DowngradeInfoSetRequest DowngradeInfoSetReqC.uf qDI c.downgradeInfoSet (o' := (irrOfC c).downgradeInfoSet) (by simp only [irrOfC]; cases c.downgradeInfoSet <;> rfl) $$ VDI; iexact R
    iexists qV; iframe HqV; ihave R := optUfRo_presentUf etcdserverpb.DowngradeVersionTestRequest DowngradeVersionTestReqC.uf qV c.downgradeVersionTest (irrOfC c).downgradeVersionTest rfl Hpd $$ VV; iexact R
  iexists qH; iframe HqH; ihave R := optUfRo_pbReq etcdserverpb.RequestHeader ReqHeaderC.uf qH c.header (o' := (irrOfC c).header) (by simp only [irrOfC]; cases c.header <;> rfl) $$ VH; iexact R

set_option maxHeartbeats 4000000 in
/-- **A decoded `InternalRaftRequest` holds its request** (see the file header): the decoded message before its
final freeze, for a content the model holds whose unknown fields are as the decoder leaves them. -/
theorem irrDecSt_is (l : Loc) (c : IrrC) (hr : irrRepr c) (hu : irrUfValid c)
    (hsz : irrSize c ≤ auth.reqFieldMax) (E : CoPset) :
    irrDecSt (GF := GF) l c ⊢ |={E}=> internalRaftRequestFullIs l (irrOfC c) ∗ irrUfRo l c ∗ irrTxnRo l c := by
  iintro H
  imod (irrDecSt_elim l c E) $$ H with ⟨%Hl0, -, #HUf, #ID, ⟨%fHeader, #Header, DHeader⟩, ⟨%fRange, #Range, DRange⟩, ⟨%fPut, #Put, DPut⟩, ⟨%fDeleteRange, #DeleteRange, DDeleteRange⟩, ⟨%fTxn, #Txn, DTxn⟩, ⟨%fCompaction, #Compaction, DCompaction⟩, ⟨%fLeaseGrant, #LeaseGrant, DLeaseGrant⟩, ⟨%fLeaseRevoke, #LeaseRevoke, DLeaseRevoke⟩, ⟨%fAlarm, #Alarm, DAlarm⟩, ⟨%fLeaseCheckpoint, #LeaseCheckpoint, DLeaseCheckpoint⟩, #LeaseRevokeClaim, ⟨%fLeasePrimary, #LeasePrimary, DLeasePrimary⟩, ⟨%fAuthEnable, #AuthEnable, DAuthEnable⟩, ⟨%fAuthDisable, #AuthDisable, DAuthDisable⟩, ⟨%fAuthStatus, #AuthStatus, DAuthStatus⟩, ⟨%fAuthenticate, #Authenticate, DAuthenticate⟩, ⟨%fAuthUserAdd, #AuthUserAdd, DAuthUserAdd⟩, ⟨%fAuthUserDelete, #AuthUserDelete, DAuthUserDelete⟩, ⟨%fAuthUserGet, #AuthUserGet, DAuthUserGet⟩, ⟨%fAuthUserChangePassword, #AuthUserChangePassword, DAuthUserChangePassword⟩, ⟨%fAuthUserGrantRole, #AuthUserGrantRole, DAuthUserGrantRole⟩, ⟨%fAuthUserRevokeRole, #AuthUserRevokeRole, DAuthUserRevokeRole⟩, ⟨%fAuthUserList, #AuthUserList, DAuthUserList⟩, ⟨%fAuthRoleList, #AuthRoleList, DAuthRoleList⟩, ⟨%fAuthRoleAdd, #AuthRoleAdd, DAuthRoleAdd⟩, ⟨%fAuthRoleDelete, #AuthRoleDelete, DAuthRoleDelete⟩, ⟨%fAuthRoleGet, #AuthRoleGet, DAuthRoleGet⟩, ⟨%fAuthRoleGrantPermission, #AuthRoleGrantPermission, DAuthRoleGrantPermission⟩, ⟨%fAuthRoleRevokePermission, #AuthRoleRevokePermission, DAuthRoleRevokePermission⟩, ⟨%fClusterVersionSet, #ClusterVersionSet, DClusterVersionSet⟩, ⟨%fClusterMemberAttrSet, #ClusterMemberAttrSet, DClusterMemberAttrSet⟩, ⟨%fDowngradeInfoSet, #DowngradeInfoSet, DDowngradeInfoSet⟩, ⟨%fDowngradeVersionTest, #DowngradeVersionTest, DDowngradeVersionTest⟩⟩
  imod (optDecO_reqRo irrOHeader fHeader c.header headerOfC headerIs (fun q (x : irrWHeader.C) => pbLvRo etcdserverpb.RequestHeader q (ReqHeaderC.uf x)) E (irrUfValid_header hu) (fun x => by
    rw [irrOHeader_roC]; exact hdr_ro fHeader x) (fun x => by rw [irrOHeader_roC]; exact reqHeaderRoC_ufRo fHeader x)) $$ DHeader with ⟨#DHeader, UHeader⟩
  imod (optDecO_req irrORange fRange c.range rangeOfC txn.rangeRequestIs (fun q (x : irrWRange.C) => pbLvRo etcdserverpb.RangeRequest q (RangeReqC.uf x)) E (fun x hx _ => by
    rw [irrORange_decSt]; exact rangeReqDecSt_is fRange x (irrRepr_range hr x hx) E)) $$ DRange with ⟨#DRange, URange⟩
  imod (optDecO_req irrOPut fPut c.put putOfC txn.putRequestIs (fun q (x : irrWPut.C) => pbLvRo etcdserverpb.PutRequest q (PutReqC.uf x)) E (fun x hx _ => by
    rw [irrOPut_decSt]; exact putReqDecSt_is fPut x (irrRepr_put hr x hx) E)) $$ DPut with ⟨#DPut, UPut⟩
  imod (optDecO_req irrODeleteRange fDeleteRange c.deleteRange delOfC txn.deleteRangeRequestIs (fun q (x : irrWDeleteRange.C) => pbLvRo etcdserverpb.DeleteRangeRequest q (DelRangeReqC.uf x)) E (fun x hx _ => by
    rw [irrODeleteRange_decSt]; exact delRangeReqDecSt_is fDeleteRange x (irrRepr_deleteRange hr x hx) E)) $$ DDeleteRange with ⟨#DDeleteRange, UDeleteRange⟩
  imod (optDecO_req irrOTxn fTxn c.txn txnOfC txn.txnRequestIsW (fun q (x : irrWTxn.C) => iprop(txnReqUfRo q x ∗ txnReqRoC q x)) E (fun x hx _ => by
    rw [irrOTxn_decSt]; exact txnReqDecSt_isW fTxn E x (irrUfValid_txnOk hu x hx) (irrRepr_txn hr x hx))) $$ DTxn with ⟨#DTxn, UTxn⟩
  ihave ⟨UTxn, RTxn⟩ := optUfRo_sep (fun q (x : irrWTxn.C) => txnReqUfRo q x) (fun q (x : irrWTxn.C) => txnReqRoC q x) fTxn c.txn $$ UTxn
  imod (optDecO_reqRo irrOCompaction fCompaction c.compaction CompactReqC.revision (fun l r => iprop(compactionIs l r ∗ compactionPhysIs l)) (fun q (x : irrWCompaction.C) => pbLvRo etcdserverpb.CompactionRequest q (CompactReqC.uf x)) E (irrUfValid_compaction hu) (fun x => by
    rw [irrOCompaction_roC]; exact compact_ro_full fCompaction x) (fun x => by rw [irrOCompaction_roC]; exact compactReqRoC_ufRo fCompaction x)) $$ DCompaction with ⟨#DCompaction, UCompaction⟩
  ihave ⟨#DCompaction, #DCompactionP⟩ := optReqIs_sep _ _ _ _ $$ DCompaction
  imod (optDecO_reqRo irrOLeaseGrant fLeaseGrant c.leaseGrant _ _ (fun q (x : irrWLeaseGrant.C) => pbLvRo etcdserverpb.LeaseGrantRequest q (LeaseGrantReqC.uf x)) E (irrUfValid_leaseGrant hu) (fun x => by
    rw [irrOLeaseGrant_roC]; exact leaseGrant_ro fLeaseGrant x) (fun x => by rw [irrOLeaseGrant_roC]; exact leaseGrantReqRoC_ufRo fLeaseGrant x)) $$ DLeaseGrant with ⟨#DLeaseGrant, ULeaseGrant⟩
  imod (optDecO_reqRo irrOLeaseRevoke fLeaseRevoke c.leaseRevoke LeaseRevokeReqC.id leaseRevokeIs (fun q (x : irrWLeaseRevoke.C) => pbLvRo etcdserverpb.LeaseRevokeRequest q (LeaseRevokeReqC.uf x)) E (irrUfValid_leaseRevoke hu) (fun x => by
    rw [irrOLeaseRevoke_roC]; exact leaseRevoke_ro fLeaseRevoke x) (fun x => by rw [irrOLeaseRevoke_roC]; exact leaseRevokeReqRoC_ufRo fLeaseRevoke x)) $$ DLeaseRevoke with ⟨#DLeaseRevoke, ULeaseRevoke⟩
  imod (optDecO_reqRo irrOAlarm fAlarm c.alarm _ _ (fun q (x : irrWAlarm.C) => pbLvRo etcdserverpb.AlarmRequest q (AlarmReqC.uf x)) E (irrUfValid_alarm hu) (fun x => by
    rw [irrOAlarm_roC]; exact alarm_ro fAlarm x) (fun x => by rw [irrOAlarm_roC]; exact alarmReqRoC_ufRo fAlarm x)) $$ DAlarm with ⟨#DAlarm, UAlarm⟩
  imod (optDecO_reqRo irrOLeaseCheckpoint fLeaseCheckpoint c.leaseCheckpoint _ _ (fun q (x : irrWLeaseCheckpoint.C) => leaseCheckpointReqLvRo q x) E (irrUfValid_leaseCheckpoint hu) (fun x => by
    rw [irrOLeaseCheckpoint_roC]; exact leaseCheckpoint_ro fLeaseCheckpoint x) (fun x => by rw [irrOLeaseCheckpoint_roC]; exact leaseCheckpointReqRoC_ufRo fLeaseCheckpoint x)) $$ DLeaseCheckpoint with ⟨#DLeaseCheckpoint, ULeaseCheckpoint⟩
  imod (optDecO_reqRo irrOLeasePrimary fLeasePrimary c.leasePrimary LeasePrimaryReqC.id leasePrimaryIs (fun q (x : irrWLeasePrimary.C) => pbLvRo etcdserverpb.LeasePrimaryRequest q (LeasePrimaryReqC.uf x)) E (irrUfValid_leasePrimary hu) (fun x => by
    rw [irrOLeasePrimary_roC]; exact leasePrimary_ro fLeasePrimary x) (fun x => by rw [irrOLeasePrimary_roC]; exact leasePrimaryReqRoC_ufRo fLeasePrimary x)) $$ DLeasePrimary with ⟨#DLeasePrimary, ULeasePrimary⟩
  imod (optDecO_presentUf etcdserverpb.AuthEnableRequest irrOAuthEnable fAuthEnable c.authEnable (fun q (x : irrWAuthEnable.C) => pbLvRo etcdserverpb.AuthEnableRequest q (AuthEnableReqC.uf x)) E (irrUfValid_authEnable hu) (fun x => by rw [irrOAuthEnable_roC]; exact authEnableReqRoC_ufRo fAuthEnable x) (fun x => by rw [irrOAuthEnable_roC]; iintro H; iunfold ufRoIs; iexists (AuthEnableReqC.uf x); iapply pbLvRo_ufRo; iapply authEnableReqRoC_ufRo fAuthEnable x; iexact H)) $$ DAuthEnable with ⟨#DAuthEnable, UAuthEnable⟩
  imod (optDecO_presentUf etcdserverpb.AuthDisableRequest irrOAuthDisable fAuthDisable c.authDisable (fun q (x : irrWAuthDisable.C) => pbLvRo etcdserverpb.AuthDisableRequest q (AuthDisableReqC.uf x)) E (irrUfValid_authDisable hu) (fun x => by rw [irrOAuthDisable_roC]; exact authDisableReqRoC_ufRo fAuthDisable x) (fun x => by rw [irrOAuthDisable_roC]; iintro H; iunfold ufRoIs; iexists (AuthDisableReqC.uf x); iapply pbLvRo_ufRo; iapply authDisableReqRoC_ufRo fAuthDisable x; iexact H)) $$ DAuthDisable with ⟨#DAuthDisable, UAuthDisable⟩
  imod (optDecO_presentUf etcdserverpb.AuthStatusRequest irrOAuthStatus fAuthStatus c.authStatus (fun q (x : irrWAuthStatus.C) => pbLvRo etcdserverpb.AuthStatusRequest q (AuthStatusReqC.uf x)) E (irrUfValid_authStatus hu) (fun x => by rw [irrOAuthStatus_roC]; exact authStatusReqRoC_ufRo fAuthStatus x) (fun x => by rw [irrOAuthStatus_roC]; iintro H; iunfold ufRoIs; iexists (AuthStatusReqC.uf x); iapply pbLvRo_ufRo; iapply authStatusReqRoC_ufRo fAuthStatus x; iexact H)) $$ DAuthStatus with ⟨#DAuthStatus, UAuthStatus⟩
  imod (optDecO_reqRo irrOAuthenticate fAuthenticate c.authenticate _ _ (fun q (x : irrWAuthenticate.C) => pbLvRo etcdserverpb.InternalAuthenticateRequest q (InternalAuthReqC.uf x)) E (irrUfValid_authenticate hu) (fun x => by
    rw [irrOAuthenticate_roC]; exact authenticate_ro fAuthenticate x) (fun x => by rw [irrOAuthenticate_roC]; exact internalAuthReqRoC_ufRo fAuthenticate x)) $$ DAuthenticate with ⟨#DAuthenticate, UAuthenticate⟩
  imod (optDecO_req irrOAuthUserAdd fAuthUserAdd c.authUserAdd _ _ (fun q (x : irrWAuthUserAdd.C) => authUserAddReqUfRo q x) E (fun x hx hn => by
    rw [irrOAuthUserAdd_decSt]; exact authUserAddDecSt_is fAuthUserAdd x ((authUserAddReqLevels_valid x).1 (irrUfValid_authUserAdd hu x hx)) hn (Nat.le_trans (irrSize_authUserAdd c x hx) hsz) E)) $$ DAuthUserAdd with ⟨#DAuthUserAdd, UAuthUserAdd⟩
  imod (optDecO_reqRo irrOAuthUserDelete fAuthUserDelete c.authUserDelete AuthUserDeleteReqC.name authUserDeleteIs (fun q (x : irrWAuthUserDelete.C) => pbLvRo etcdserverpb.AuthUserDeleteRequest q (AuthUserDeleteReqC.uf x)) E (irrUfValid_authUserDelete hu) (fun x => by
    rw [irrOAuthUserDelete_roC]; exact userDelete_ro fAuthUserDelete x) (fun x => by rw [irrOAuthUserDelete_roC]; exact authUserDeleteReqRoC_ufRo fAuthUserDelete x)) $$ DAuthUserDelete with ⟨#DAuthUserDelete, UAuthUserDelete⟩
  imod (optDecO_reqRo irrOAuthUserGet fAuthUserGet c.authUserGet AuthUserGetReqC.name authUserGetIs (fun q (x : irrWAuthUserGet.C) => pbLvRo etcdserverpb.AuthUserGetRequest q (AuthUserGetReqC.uf x)) E (irrUfValid_authUserGet hu) (fun x => by
    rw [irrOAuthUserGet_roC]; exact userGet_ro fAuthUserGet x) (fun x => by rw [irrOAuthUserGet_roC]; exact authUserGetReqRoC_ufRo fAuthUserGet x)) $$ DAuthUserGet with ⟨#DAuthUserGet, UAuthUserGet⟩
  imod (optDecO_reqRoB irrOAuthUserChangePassword fAuthUserChangePassword c.authUserChangePassword _ _ (fun q (x : irrWAuthUserChangePassword.C) => pbLvRo etcdserverpb.AuthUserChangePasswordRequest q (AuthUserChangePasswordReqC.uf x)) E (irrUfValid_authUserChangePassword hu) (fun x hx => by
    rw [irrOAuthUserChangePassword_roC]; exact changePassword_ro fAuthUserChangePassword x (Nat.le_trans (irrSize_authUserChangePassword c x hx) hsz)) (fun x => by rw [irrOAuthUserChangePassword_roC]; exact authUserChangePasswordReqRoC_ufRo fAuthUserChangePassword x)) $$ DAuthUserChangePassword with ⟨#DAuthUserChangePassword, UAuthUserChangePassword⟩
  imod (optDecO_reqRo irrOAuthUserGrantRole fAuthUserGrantRole c.authUserGrantRole _ _ (fun q (x : irrWAuthUserGrantRole.C) => pbLvRo etcdserverpb.AuthUserGrantRoleRequest q (AuthUserGrantRoleReqC.uf x)) E (irrUfValid_authUserGrantRole hu) (fun x => by
    rw [irrOAuthUserGrantRole_roC]; exact grantRole_ro fAuthUserGrantRole x) (fun x => by rw [irrOAuthUserGrantRole_roC]; exact authUserGrantRoleReqRoC_ufRo fAuthUserGrantRole x)) $$ DAuthUserGrantRole with ⟨#DAuthUserGrantRole, UAuthUserGrantRole⟩
  imod (optDecO_reqRo irrOAuthUserRevokeRole fAuthUserRevokeRole c.authUserRevokeRole _ _ (fun q (x : irrWAuthUserRevokeRole.C) => pbLvRo etcdserverpb.AuthUserRevokeRoleRequest q (AuthUserRevokeRoleReqC.uf x)) E (irrUfValid_authUserRevokeRole hu) (fun x => by
    rw [irrOAuthUserRevokeRole_roC]; exact revokeRole_ro fAuthUserRevokeRole x) (fun x => by rw [irrOAuthUserRevokeRole_roC]; exact authUserRevokeRoleReqRoC_ufRo fAuthUserRevokeRole x)) $$ DAuthUserRevokeRole with ⟨#DAuthUserRevokeRole, UAuthUserRevokeRole⟩
  imod (optDecO_presentUf etcdserverpb.AuthUserListRequest irrOAuthUserList fAuthUserList c.authUserList (fun q (x : irrWAuthUserList.C) => pbLvRo etcdserverpb.AuthUserListRequest q (AuthUserListReqC.uf x)) E (irrUfValid_authUserList hu) (fun x => by rw [irrOAuthUserList_roC]; exact authUserListReqRoC_ufRo fAuthUserList x) (fun x => by rw [irrOAuthUserList_roC]; iintro H; iunfold ufRoIs; iexists (AuthUserListReqC.uf x); iapply pbLvRo_ufRo; iapply authUserListReqRoC_ufRo fAuthUserList x; iexact H)) $$ DAuthUserList with ⟨#DAuthUserList, UAuthUserList⟩
  imod (optDecO_presentUf etcdserverpb.AuthRoleListRequest irrOAuthRoleList fAuthRoleList c.authRoleList (fun q (x : irrWAuthRoleList.C) => pbLvRo etcdserverpb.AuthRoleListRequest q (AuthRoleListReqC.uf x)) E (irrUfValid_authRoleList hu) (fun x => by rw [irrOAuthRoleList_roC]; exact authRoleListReqRoC_ufRo fAuthRoleList x) (fun x => by rw [irrOAuthRoleList_roC]; iintro H; iunfold ufRoIs; iexists (AuthRoleListReqC.uf x); iapply pbLvRo_ufRo; iapply authRoleListReqRoC_ufRo fAuthRoleList x; iexact H)) $$ DAuthRoleList with ⟨#DAuthRoleList, UAuthRoleList⟩
  imod (optDecO_reqRo irrOAuthRoleAdd fAuthRoleAdd c.authRoleAdd AuthRoleAddReqC.name authRoleAddIs (fun q (x : irrWAuthRoleAdd.C) => pbLvRo etcdserverpb.AuthRoleAddRequest q (AuthRoleAddReqC.uf x)) E (irrUfValid_authRoleAdd hu) (fun x => by
    rw [irrOAuthRoleAdd_roC]; exact roleAdd_ro fAuthRoleAdd x) (fun x => by rw [irrOAuthRoleAdd_roC]; exact authRoleAddReqRoC_ufRo fAuthRoleAdd x)) $$ DAuthRoleAdd with ⟨#DAuthRoleAdd, UAuthRoleAdd⟩
  imod (optDecO_reqRo irrOAuthRoleDelete fAuthRoleDelete c.authRoleDelete AuthRoleDeleteReqC.role authRoleDeleteIs (fun q (x : irrWAuthRoleDelete.C) => pbLvRo etcdserverpb.AuthRoleDeleteRequest q (AuthRoleDeleteReqC.uf x)) E (irrUfValid_authRoleDelete hu) (fun x => by
    rw [irrOAuthRoleDelete_roC]; exact roleDelete_ro fAuthRoleDelete x) (fun x => by rw [irrOAuthRoleDelete_roC]; exact authRoleDeleteReqRoC_ufRo fAuthRoleDelete x)) $$ DAuthRoleDelete with ⟨#DAuthRoleDelete, UAuthRoleDelete⟩
  imod (optDecO_reqRo irrOAuthRoleGet fAuthRoleGet c.authRoleGet AuthRoleGetReqC.role authRoleGetIs (fun q (x : irrWAuthRoleGet.C) => pbLvRo etcdserverpb.AuthRoleGetRequest q (AuthRoleGetReqC.uf x)) E (irrUfValid_authRoleGet hu) (fun x => by
    rw [irrOAuthRoleGet_roC]; exact roleGet_ro fAuthRoleGet x) (fun x => by rw [irrOAuthRoleGet_roC]; exact authRoleGetReqRoC_ufRo fAuthRoleGet x)) $$ DAuthRoleGet with ⟨#DAuthRoleGet, UAuthRoleGet⟩
  imod (optDecO_req irrOAuthRoleGrantPermission fAuthRoleGrantPermission c.authRoleGrantPermission _ _ (fun q (x : irrWAuthRoleGrantPermission.C) => grantPermReqUfRo q x) E (fun x hx hn => by
    rw [irrOAuthRoleGrantPermission_decSt]; exact grantPermDecSt_is fAuthRoleGrantPermission x ((authRoleGrantPermissionReqLevels_valid x).1 (irrUfValid_authRoleGrantPermission hu x hx)) (fun p hp => irrRepr_authRoleGrantPermission hr x p hx hp) hn (Nat.le_trans (irrSize_authRoleGrantPermission c x hx) hsz) E)) $$ DAuthRoleGrantPermission with ⟨#DAuthRoleGrantPermission, UAuthRoleGrantPermission⟩
  imod (optDecO_reqRo irrOAuthRoleRevokePermission fAuthRoleRevokePermission c.authRoleRevokePermission _ _ (fun q (x : irrWAuthRoleRevokePermission.C) => pbLvRo etcdserverpb.AuthRoleRevokePermissionRequest q (AuthRoleRevokePermissionReqC.uf x)) E (irrUfValid_authRoleRevokePermission hu) (fun x => by
    rw [irrOAuthRoleRevokePermission_roC]; exact revokePerm_ro fAuthRoleRevokePermission x) (fun x => by rw [irrOAuthRoleRevokePermission_roC]; exact authRoleRevokePermissionReqRoC_ufRo fAuthRoleRevokePermission x)) $$ DAuthRoleRevokePermission with ⟨#DAuthRoleRevokePermission, UAuthRoleRevokePermission⟩
  imod (optDecO_reqRo irrOClusterVersionSet fClusterVersionSet c.clusterVersionSet ClusterVersionSetReqC.ver clusterVersionSetIs (fun q (x : irrWClusterVersionSet.C) => pbLvRo membershippb.ClusterVersionSetRequest q (ClusterVersionSetReqC.uf x)) E (irrUfValid_clusterVersionSet hu) (fun x => by
    rw [irrOClusterVersionSet_roC]; exact clusterVersionSet_ro fClusterVersionSet x) (fun x => by rw [irrOClusterVersionSet_roC]; exact clusterVersionSetReqRoC_ufRo fClusterVersionSet x)) $$ DClusterVersionSet with ⟨#DClusterVersionSet, UClusterVersionSet⟩
  imod (optDecO_req irrOClusterMemberAttrSet fClusterMemberAttrSet c.clusterMemberAttrSet _ _ (fun q (x : irrWClusterMemberAttrSet.C) => memberAttrSetReqUfRo q x) E (fun x hx _ => by
    rw [irrOClusterMemberAttrSet_decSt]; exact memberAttrSetDecSt_is fClusterMemberAttrSet x ((clusterMemberAttrSetReqLevels_valid x).1 (irrUfValid_clusterMemberAttrSet hu x hx)) (irrRepr_clusterMemberAttrSet hr x hx) E)) $$ DClusterMemberAttrSet with ⟨#DClusterMemberAttrSet, UClusterMemberAttrSet⟩
  imod (optDecO_reqRo irrODowngradeInfoSet fDowngradeInfoSet c.downgradeInfoSet _ _ (fun q (x : irrWDowngradeInfoSet.C) => pbLvRo membershippb.DowngradeInfoSetRequest q (DowngradeInfoSetReqC.uf x)) E (irrUfValid_downgradeInfoSet hu) (fun x => by
    rw [irrODowngradeInfoSet_roC]; exact downgradeInfoSet_ro fDowngradeInfoSet x) (fun x => by rw [irrODowngradeInfoSet_roC]; exact downgradeInfoSetReqRoC_ufRo fDowngradeInfoSet x)) $$ DDowngradeInfoSet with ⟨#DDowngradeInfoSet, UDowngradeInfoSet⟩
  imod (optDecO_dvt irrODowngradeVersionTest fDowngradeVersionTest c.downgradeVersionTest (fun q (x : irrWDowngradeVersionTest.C) => pbLvRo etcdserverpb.DowngradeVersionTestRequest q (DowngradeVersionTestReqC.uf x)) E (irrUfValid_downgradeVersionTest hu) (fun x => by rw [irrODowngradeVersionTest_roC]; exact downgradeVersionTestReqRoC_ufRo fDowngradeVersionTest x) (fun x => by rw [irrODowngradeVersionTest_roC]; exact dvt_ro fDowngradeVersionTest x)) $$ DDowngradeVersionTest with ⟨#DDowngradeVersionTest, UDowngradeVersionTest⟩
  ihave #Huf : iprop(irrUfRo (GF := GF) l c) $$ [UHeader URange UPut UDeleteRange UTxn UCompaction ULeaseGrant ULeaseRevoke UAlarm ULeaseCheckpoint ULeasePrimary UAuthEnable UAuthDisable UAuthStatus UAuthenticate UAuthUserAdd UAuthUserDelete UAuthUserGet UAuthUserChangePassword UAuthUserGrantRole UAuthUserRevokeRole UAuthUserList UAuthRoleList UAuthRoleAdd UAuthRoleDelete UAuthRoleGet UAuthRoleGrantPermission UAuthRoleRevokePermission UClusterVersionSet UClusterMemberAttrSet UDowngradeInfoSet UDowngradeVersionTest]
  · unfold irrUfRo irrUfField
    dsimp only
    iframe HUf
    isplitl [UHeader]
    · iexists fHeader; iframe Header; iexact UHeader
    isplitl [URange]
    · iexists fRange; iframe Range; iexact URange
    isplitl [UPut]
    · iexists fPut; iframe Put; iexact UPut
    isplitl [UDeleteRange]
    · iexists fDeleteRange; iframe DeleteRange; iexact UDeleteRange
    isplitl [UTxn]
    · iexists fTxn; iframe Txn; iexact UTxn
    isplitl [UCompaction]
    · iexists fCompaction; iframe Compaction; iexact UCompaction
    isplitl [ULeaseGrant]
    · iexists fLeaseGrant; iframe LeaseGrant; iexact ULeaseGrant
    isplitl [ULeaseRevoke]
    · iexists fLeaseRevoke; iframe LeaseRevoke; iexact ULeaseRevoke
    isplitl [UAlarm]
    · iexists fAlarm; iframe Alarm; iexact UAlarm
    isplitl [ULeaseCheckpoint]
    · iexists fLeaseCheckpoint; iframe LeaseCheckpoint; iexact ULeaseCheckpoint
    isplitl [ULeasePrimary]
    · iexists fLeasePrimary; iframe LeasePrimary; iexact ULeasePrimary
    isplitl [UAuthEnable]
    · iexists fAuthEnable; iframe AuthEnable; iexact UAuthEnable
    isplitl [UAuthDisable]
    · iexists fAuthDisable; iframe AuthDisable; iexact UAuthDisable
    isplitl [UAuthStatus]
    · iexists fAuthStatus; iframe AuthStatus; iexact UAuthStatus
    isplitl [UAuthenticate]
    · iexists fAuthenticate; iframe Authenticate; iexact UAuthenticate
    isplitl [UAuthUserAdd]
    · iexists fAuthUserAdd; iframe AuthUserAdd; iexact UAuthUserAdd
    isplitl [UAuthUserDelete]
    · iexists fAuthUserDelete; iframe AuthUserDelete; iexact UAuthUserDelete
    isplitl [UAuthUserGet]
    · iexists fAuthUserGet; iframe AuthUserGet; iexact UAuthUserGet
    isplitl [UAuthUserChangePassword]
    · iexists fAuthUserChangePassword; iframe AuthUserChangePassword; iexact UAuthUserChangePassword
    isplitl [UAuthUserGrantRole]
    · iexists fAuthUserGrantRole; iframe AuthUserGrantRole; iexact UAuthUserGrantRole
    isplitl [UAuthUserRevokeRole]
    · iexists fAuthUserRevokeRole; iframe AuthUserRevokeRole; iexact UAuthUserRevokeRole
    isplitl [UAuthUserList]
    · iexists fAuthUserList; iframe AuthUserList; iexact UAuthUserList
    isplitl [UAuthRoleList]
    · iexists fAuthRoleList; iframe AuthRoleList; iexact UAuthRoleList
    isplitl [UAuthRoleAdd]
    · iexists fAuthRoleAdd; iframe AuthRoleAdd; iexact UAuthRoleAdd
    isplitl [UAuthRoleDelete]
    · iexists fAuthRoleDelete; iframe AuthRoleDelete; iexact UAuthRoleDelete
    isplitl [UAuthRoleGet]
    · iexists fAuthRoleGet; iframe AuthRoleGet; iexact UAuthRoleGet
    isplitl [UAuthRoleGrantPermission]
    · iexists fAuthRoleGrantPermission; iframe AuthRoleGrantPermission; iexact UAuthRoleGrantPermission
    isplitl [UAuthRoleRevokePermission]
    · iexists fAuthRoleRevokePermission; iframe AuthRoleRevokePermission; iexact UAuthRoleRevokePermission
    isplitl [UClusterVersionSet]
    · iexists fClusterVersionSet; iframe ClusterVersionSet; iexact UClusterVersionSet
    isplitl [UClusterMemberAttrSet]
    · iexists fClusterMemberAttrSet; iframe ClusterMemberAttrSet; iexact UClusterMemberAttrSet
    isplitl [UDowngradeInfoSet]
    · iexists fDowngradeInfoSet; iframe DowngradeInfoSet; iexact UDowngradeInfoSet
    iexists fDowngradeVersionTest; iframe DowngradeVersionTest; iexact UDowngradeVersionTest
  ihave #Hdvp : irrField l go!"DowngradeVersionTest" (fun q => presentIs q c.downgradeVersionTest.isSome) $$ []
  · iexists fDowngradeVersionTest; iframe DowngradeVersionTest; iapply downgradeVersionTestIs_present; iexact DDowngradeVersionTest
  ihave #Hnh := irrUfNoHdrIs_of_ufRo l c hr $$ Huf Hdvp
  icases Hnh with ⟨#Hnh1, #Hnh2⟩
  ihave #Htx : iprop(irrTxnRo (GF := GF) l c) $$ [RTxn]
  · unfold irrTxnRo irrUfField
    iexists fTxn; iframe Txn; iexact RTxn
  imodintro
  iframe Huf Htx
  iunfold internalRaftRequestFullIs
  isplitr
  · iapply internalRaftRequestIs_intro
    simp only [irrOfC_id, irrOfC_header, irrOfC_range, irrOfC_put, irrOfC_deleteRange, irrOfC_txnW, irrOfC_compaction, irrOfC_leaseGrant, irrOfC_leaseRevoke, irrOfC_alarm, irrOfC_leaseCheckpoint, irrOfC_leaseRevokeClaim, irrOfC_leasePrimary, irrOfC_authEnable, irrOfC_authDisable, irrOfC_authStatus, irrOfC_authenticate, irrOfC_authUserAdd, irrOfC_authUserDelete, irrOfC_authUserGet, irrOfC_authUserChangePassword, irrOfC_authUserGrantRole, irrOfC_authUserRevokeRole, irrOfC_authUserList, irrOfC_authRoleList, irrOfC_authRoleAdd, irrOfC_authRoleDelete, irrOfC_authRoleGet, irrOfC_authRoleGrantPermission, irrOfC_authRoleRevokePermission, irrOfC_clusterVersionSet, irrOfC_clusterMemberAttrSet, irrOfC_downgradeInfoSet, irrOfC_downgradeVersionTest]
    dsimp only [irrWRange_C, irrWPut_C, irrWDeleteRange_C, irrWTxn_C, irrWHeader_C, irrWCompaction_C, irrWLeaseRevoke_C, irrWLeasePrimary_C, irrWAuthUserDelete_C, irrWAuthUserGet_C, irrWAuthRoleAdd_C, irrWAuthRoleDelete_C, irrWAuthRoleGet_C, irrWClusterVersionSet_C]
    isplitr
    · ipureintro; exact Hl0
    isplitr
    · iexact ID
    isplitr
    · iexists fHeader; iframe Header; iexact DHeader
    isplitr
    · iexists fRange; iframe Range; iexact DRange
    isplitr
    · iexists fPut; iframe Put; iexact DPut
    isplitr
    · iexists fDeleteRange; iframe DeleteRange; iexact DDeleteRange
    isplitr
    · iexists fTxn; iframe Txn; iexact DTxn
    isplitr
    · iexists fCompaction; iframe Compaction; iexact DCompaction
    isplitr
    · iexists fLeaseGrant; iframe LeaseGrant; iexact DLeaseGrant
    isplitr
    · iexists fLeaseRevoke; iframe LeaseRevoke; iexact DLeaseRevoke
    isplitr
    · iexists fAlarm; iframe Alarm; iexact DAlarm
    isplitr
    · iexists fLeaseCheckpoint; iframe LeaseCheckpoint; iexact DLeaseCheckpoint
    isplitr
    · iexact LeaseRevokeClaim
    isplitr
    · iexists fLeasePrimary; iframe LeasePrimary; iexact DLeasePrimary
    isplitr
    · iexists fAuthEnable; iframe AuthEnable; iapply presentUfIs_present; iexact DAuthEnable
    isplitr
    · iexists fAuthDisable; iframe AuthDisable; iapply presentUfIs_present; iexact DAuthDisable
    isplitr
    · iexists fAuthStatus; iframe AuthStatus; iapply presentUfIs_present; iexact DAuthStatus
    isplitr
    · iexists fAuthenticate; iframe Authenticate; iexact DAuthenticate
    isplitr
    · iexists fAuthUserAdd; iframe AuthUserAdd; iexact DAuthUserAdd
    isplitr
    · iexists fAuthUserDelete; iframe AuthUserDelete; iexact DAuthUserDelete
    isplitr
    · iexists fAuthUserGet; iframe AuthUserGet; iexact DAuthUserGet
    isplitr
    · iexists fAuthUserChangePassword; iframe AuthUserChangePassword; iexact DAuthUserChangePassword
    isplitr
    · iexists fAuthUserGrantRole; iframe AuthUserGrantRole; iexact DAuthUserGrantRole
    isplitr
    · iexists fAuthUserRevokeRole; iframe AuthUserRevokeRole; iexact DAuthUserRevokeRole
    isplitr
    · iexists fAuthUserList; iframe AuthUserList; iapply presentUfIs_present; iexact DAuthUserList
    isplitr
    · iexists fAuthRoleList; iframe AuthRoleList; iapply presentUfIs_present; iexact DAuthRoleList
    isplitr
    · iexists fAuthRoleAdd; iframe AuthRoleAdd; iexact DAuthRoleAdd
    isplitr
    · iexists fAuthRoleDelete; iframe AuthRoleDelete; iexact DAuthRoleDelete
    isplitr
    · iexists fAuthRoleGet; iframe AuthRoleGet; iexact DAuthRoleGet
    isplitr
    · iexists fAuthRoleGrantPermission; iframe AuthRoleGrantPermission; iexact DAuthRoleGrantPermission
    isplitr
    · iexists fAuthRoleRevokePermission; iframe AuthRoleRevokePermission; iexact DAuthRoleRevokePermission
    isplitr
    · iexists fClusterVersionSet; iframe ClusterVersionSet; iexact DClusterVersionSet
    isplitr
    · iexists fClusterMemberAttrSet; iframe ClusterMemberAttrSet; iexact DClusterMemberAttrSet
    isplitr
    · iexists fDowngradeInfoSet; iframe DowngradeInfoSet; iexact DDowngradeInfoSet
    iexists fDowngradeVersionTest; iframe DowngradeVersionTest
    iapply downgradeVersionTestIs_present; iexact DDowngradeVersionTest
  iunfold irrMarshalExtraIs
  simp only [irrOfC_compaction, irrOfC_authEnable, irrOfC_authDisable, irrOfC_authStatus, irrOfC_authUserList, irrOfC_authRoleList, irrOfC_downgradeVersionTest]
  dsimp only [irrWCompaction_C]
  isplitr
  · iexists fCompaction; iframe Compaction; iexact DCompactionP
  isplitr
  · iexists fAuthEnable; iframe AuthEnable; iexact DAuthEnable
  isplitr
  · iexists fAuthDisable; iframe AuthDisable; iexact DAuthDisable
  isplitr
  · iexists fAuthStatus; iframe AuthStatus; iexact DAuthStatus
  isplitr
  · iexists fAuthUserList; iframe AuthUserList; iexact DAuthUserList
  isplitr
  · iexists fAuthRoleList; iframe AuthRoleList; iexact DAuthRoleList
  isplitr
  · iexists fDowngradeVersionTest; iframe DowngradeVersionTest; iexact DDowngradeVersionTest
  isplitr
  · iexact Hnh1
  iexact Hnh2

end bridge

end apply
end EtcdGrove
end Perennial
