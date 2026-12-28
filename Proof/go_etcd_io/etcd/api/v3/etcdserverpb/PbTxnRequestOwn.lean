/-
**`etcdserverpb.RequestOp` and `etcdserverpb.TxnRequest`: their witnesses, owned and decoded objects, and
their `PbTypeC`/`PbOwned` instances** (#37 S4.3 batch E, 2026-12-03), over `PbTxnRequest.lean`'s carrier and
frozen objects. Mutually recursive predicates, by structural recursion on the content; each list-valued one
(`reqOpsFresh`, `reqOpsDecSt`) is a `[∗list]` (`_to`/`_of`).

- **The witness** (`reqOpFresh`, `txnReqFresh`): the level's flag (`pbFresh`) and its sub-messages' witnesses,
  through the frozen fields that reach them (`↦□`).
- **Owned** (`reqOpOwnP`, `txnReqOwnP`): the struct at `1`, its sub-messages frozen (`reqOpURo`, the elements'
  `roC`), its slices and unknown fields at some fraction (s4-design amendment 1, as `RangeResponse`'s).
- **Decoded** (`reqOpDecSt`, `txnReqDecSt`): the struct, the member's wrapper field and the member (decoded in
  place), the slices with their capacity and every element, all owned whole and recursively; frozen at the end
  (`reqOpDecSt_freeze`: the sub-messages' `roC`, recursively, then the owned object).
- **The model** (`pbReqOpM`, `pbTxnReqM`): the content; `marshals` is the nesting within protobuf-go's
  recursion limit (`reqOpDepth c ≤ pbRecursionLimit`): Go's `Marshal` writes a deeper message, which
  `Unmarshal` then refuses (`PbModelDecode` fails at depth 0), so the round trip holds only within it.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Iris.ProofMode

/-! ## Lists of elements as `[∗list]` -/

theorem reqOpsRoC_to : ∀ (ps : List Loc) (cs : List ReqOpC),
    reqOpsRoC (GF := GF) ps cs ⊢ [∗list] q;c ∈ ps;cs, reqOpRoC q c
  | [], [] => by simp only [reqOpsRoC]; iintro -; iapply BigSepL2.bigSepL2_nil.2; itrivial
  | q :: qs, c :: cs => by
    simp only [reqOpsRoC]
    iintro ⟨A, B⟩
    iapply BigSepL2.bigSepL2_cons.2
    iframe A
    iapply reqOpsRoC_to qs cs; iexact B
  | [], _ :: _ => by simp only [reqOpsRoC]; iintro %h; exact h.elim
  | _ :: _, [] => by simp only [reqOpsRoC]; iintro %h; exact h.elim

theorem reqOpsRoC_of : ∀ (ps : List Loc) (cs : List ReqOpC),
    ([∗list] q;c ∈ ps;cs, reqOpRoC (GF := GF) q c) ⊢ reqOpsRoC ps cs
  | [], [] => by simp only [reqOpsRoC]; iintro -; itrivial
  | q :: qs, c :: cs => by
    simp only [reqOpsRoC]
    iintro H
    icases BigSepL2.bigSepL2_cons.1 $$ H with ⟨A, B⟩
    iframe A
    iapply reqOpsRoC_of qs cs; iexact B
  | [], _ :: _ => by
    iintro H; ihave %h := BigSepL2.bigSepL2_nil_inv_left $$ H; cases h
  | _ :: _, [] => by
    iintro H; ihave %h := BigSepL2.bigSepL2_nil_inv_right $$ H; cases h

/-! ## The witness -/

/-- **`P`, if a level's size `n` fits an `int`** (persistent): what `PbModelSize` leaves of a level's cache. A larger
level's cache holds the wrapped sum, of which nothing is said; its sub-messages are still each said to be fresh. -/
def guardF (n : Nat) (P : IProp GF) : IProp GF := iprop(□ (⌜n < 2 ^ 63⌝ -∗ P))

instance guardF_persistent (n : Nat) (P : IProp GF) : Persistent (guardF n P) := by
  unfold guardF; infer_instance

theorem guardF_intro (n : Nat) (P : IProp GF) [Persistent P] : (⌜n < 2 ^ 63⌝ -∗ P) ⊢ guardF n P := by
  unfold guardF
  by_cases h : n < 2 ^ 63
  · iintro H
    ihave #HP := H $$ %h
    imodintro
    iintro -
    iexact HP
  · iintro -
    imodintro
    iintro %h'
    exact absurd h' h

theorem guardF_elim (n : Nat) (P : IProp GF) (h : n < 2 ^ 63) : guardF n P ⊢ P := by
  unfold guardF
  iintro #H
  iapply H
  ipureintro; exact h

mutual
/-- **A `RequestOp`'s size caches fresh, for good**: its own flag, its member's witness. -/
def reqOpFresh (l : Loc) : ReqOpC → IProp GF
  | ⟨o, uf⟩ => iprop(guardF (reqOpSize ⟨o, uf⟩) (pbFresh etcdserverpb.RequestOp l uf (reqOpSize ⟨o, uf⟩)) ∗
      ∃ iv : GoInterface, l.[etcdserverpb.RequestOp, go!"Request"] ↦□ iv ∗ reqOpUFresh iv o)
/-- **The member's witness**, through its wrapper's field. -/
def reqOpUFresh (iv : GoInterface) : Option ReqOpU → IProp GF
  | none => iprop(True)
  | some (.range r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyR #w⌝ ∗
      w.[etcdserverpb.RequestOp_RequestRange, go!"RequestRange"] ↦□ q ∗
      guardF (rangeReqSize r) (rangeReqFresh q r))
  | some (.put r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyP #w⌝ ∗
      w.[etcdserverpb.RequestOp_RequestPut, go!"RequestPut"] ↦□ q ∗
      guardF (putReqSize r) (putReqFresh q r))
  | some (.delRange r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyD #w⌝ ∗
      w.[etcdserverpb.RequestOp_RequestDeleteRange, go!"RequestDeleteRange"] ↦□ q ∗
      guardF (delRangeReqSize r) (delRangeReqFresh q r))
  | some (.txn t) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyT #w⌝ ∗
      w.[etcdserverpb.RequestOp_RequestTxn, go!"RequestTxn"] ↦□ q ∗ txnReqFresh q t)
/-- **A `TxnRequest`'s size caches fresh, for good**: its own flag, its elements' witnesses. -/
def txnReqFresh (l : Loc) : TxnReqC → IProp GF
  | .mk cs ss fs uf => iprop(guardF (txnReqSize (.mk cs ss fs uf))
        (pbFresh etcdserverpb.TxnRequest l uf (txnReqSize (.mk cs ss fs uf))) ∗
      (∃ (s1 : GoSlice) (ps1 : List Loc),
        l.[etcdserverpb.TxnRequest, go!"Compare"] ↦□ s1 ∗ s1 ↦*□ ps1 ∗ ([∗list] q;c ∈ ps1;cs, guardF (cmpSize c) (cmpFresh q c))) ∗
      (∃ (s2 : GoSlice) (ps2 : List Loc),
        l.[etcdserverpb.TxnRequest, go!"Success"] ↦□ s2 ∗ s2 ↦*□ ps2 ∗ reqOpsFresh ps2 ss) ∗
      (∃ (s3 : GoSlice) (ps3 : List Loc),
        l.[etcdserverpb.TxnRequest, go!"Failure"] ↦□ s3 ∗ s3 ↦*□ ps3 ∗ reqOpsFresh ps3 fs))
/-- Each element's witness. -/
def reqOpsFresh : List Loc → List ReqOpC → IProp GF
  | [], [] => iprop(True)
  | q :: qs, c :: cs => iprop(reqOpFresh q c ∗ reqOpsFresh qs cs)
  | _, _ => iprop(False)
end

mutual
theorem reqOpFresh_pers (l : Loc) : ∀ c : ReqOpC, Persistent (reqOpFresh (GF := GF) l c)
  | ⟨o, uf⟩ => by
    have h1 : ∀ iv, Persistent (reqOpUFresh (GF := GF) iv o) := fun iv => reqOpUFresh_pers iv o
    simp only [reqOpFresh]; infer_instance
theorem reqOpUFresh_pers (iv : GoInterface) : ∀ o : Option ReqOpU, Persistent (reqOpUFresh (GF := GF) iv o)
  | none => by simp only [reqOpUFresh]; infer_instance
  | some (.range r) => by simp only [reqOpUFresh]; infer_instance
  | some (.put r) => by simp only [reqOpUFresh]; infer_instance
  | some (.delRange r) => by simp only [reqOpUFresh]; infer_instance
  | some (.txn t) => by
    have h1 : ∀ q, Persistent (txnReqFresh (GF := GF) q t) := fun q => txnReqFresh_pers q t
    simp only [reqOpUFresh]; infer_instance
theorem txnReqFresh_pers (l : Loc) : ∀ t : TxnReqC, Persistent (txnReqFresh (GF := GF) l t)
  | .mk cs ss fs uf => by
    have h1 : ∀ ps, Persistent (reqOpsFresh (GF := GF) ps ss) := fun ps => reqOpsFresh_pers ps ss
    have h2 : ∀ ps, Persistent (reqOpsFresh (GF := GF) ps fs) := fun ps => reqOpsFresh_pers ps fs
    simp only [txnReqFresh]; infer_instance
theorem reqOpsFresh_pers : ∀ (ps : List Loc) (cs : List ReqOpC), Persistent (reqOpsFresh (GF := GF) ps cs)
  | [], [] => by simp only [reqOpsFresh]; infer_instance
  | q :: qs, c :: cs => by
    have h1 := reqOpFresh_pers q c
    have h2 := reqOpsFresh_pers qs cs
    simp only [reqOpsFresh]; infer_instance
  | [], _ :: _ => by simp only [reqOpsFresh]; infer_instance
  | _ :: _, [] => by simp only [reqOpsFresh]; infer_instance
end

instance reqOpFresh_persistent (l : Loc) (c : ReqOpC) : Persistent (reqOpFresh (GF := GF) l c) :=
  reqOpFresh_pers l c
instance reqOpUFresh_persistent (iv : GoInterface) (o : Option ReqOpU) :
    Persistent (reqOpUFresh (GF := GF) iv o) := reqOpUFresh_pers iv o
instance txnReqFresh_persistent (l : Loc) (t : TxnReqC) : Persistent (txnReqFresh (GF := GF) l t) :=
  txnReqFresh_pers l t
instance reqOpsFresh_persistent (ps : List Loc) (cs : List ReqOpC) :
    Persistent (reqOpsFresh (GF := GF) ps cs) := reqOpsFresh_pers ps cs

theorem reqOpFresh_eq (l : Loc) (c : ReqOpC) :
    reqOpFresh (GF := GF) l c = iprop(guardF (reqOpSize c) (pbFresh etcdserverpb.RequestOp l c.uf (reqOpSize c)) ∗
      ∃ iv : GoInterface, l.[etcdserverpb.RequestOp, go!"Request"] ↦□ iv ∗ reqOpUFresh iv c.req) := by
  rcases c with ⟨o, uf⟩; rfl

/-- **A `TxnRequest`'s elements' witnesses.** -/
def txnReqSubFresh (ps1 ps2 ps3 : List Loc) (t : TxnReqC) : IProp GF :=
  iprop(([∗list] q;c ∈ ps1;t.compare, guardF (cmpSize c) (cmpFresh q c)) ∗ reqOpsFresh ps2 t.success ∗ reqOpsFresh ps3 t.failure)

instance txnReqSubFresh_persistent (ps1 ps2 ps3 : List Loc) (t : TxnReqC) :
    Persistent (txnReqSubFresh (GF := GF) ps1 ps2 ps3 t) := by
  unfold txnReqSubFresh; infer_instance

theorem txnReqFresh_eq (l : Loc) (t : TxnReqC) :
    txnReqFresh (GF := GF) l t = iprop(guardF (txnReqSize t) (pbFresh etcdserverpb.TxnRequest l t.uf (txnReqSize t)) ∗
      (∃ (s1 : GoSlice) (ps1 : List Loc),
        l.[etcdserverpb.TxnRequest, go!"Compare"] ↦□ s1 ∗ s1 ↦*□ ps1 ∗ ([∗list] q;c ∈ ps1;t.compare, guardF (cmpSize c) (cmpFresh q c))) ∗
      (∃ (s2 : GoSlice) (ps2 : List Loc),
        l.[etcdserverpb.TxnRequest, go!"Success"] ↦□ s2 ∗ s2 ↦*□ ps2 ∗ reqOpsFresh ps2 t.success) ∗
      (∃ (s3 : GoSlice) (ps3 : List Loc),
        l.[etcdserverpb.TxnRequest, go!"Failure"] ↦□ s3 ∗ s3 ↦*□ ps3 ∗ reqOpsFresh ps3 t.failure)) := by
  rcases t with ⟨cs, ss, fs, uf⟩; rfl

theorem reqOpsFresh_to : ∀ (ps : List Loc) (cs : List ReqOpC),
    reqOpsFresh (GF := GF) ps cs ⊢ [∗list] q;c ∈ ps;cs, reqOpFresh q c
  | [], [] => by simp only [reqOpsFresh]; iintro -; iapply BigSepL2.bigSepL2_nil.2; itrivial
  | q :: qs, c :: cs => by
    simp only [reqOpsFresh]
    iintro ⟨A, B⟩
    iapply BigSepL2.bigSepL2_cons.2
    iframe A
    iapply reqOpsFresh_to qs cs; iexact B
  | [], _ :: _ => by simp only [reqOpsFresh]; iintro %h; exact h.elim
  | _ :: _, [] => by simp only [reqOpsFresh]; iintro %h; exact h.elim

theorem reqOpsFresh_of : ∀ (ps : List Loc) (cs : List ReqOpC),
    ([∗list] q;c ∈ ps;cs, reqOpFresh (GF := GF) q c) ⊢ reqOpsFresh ps cs
  | [], [] => by simp only [reqOpsFresh]; iintro -; itrivial
  | q :: qs, c :: cs => by
    simp only [reqOpsFresh]
    iintro H
    icases BigSepL2.bigSepL2_cons.1 $$ H with ⟨A, B⟩
    iframe A
    iapply reqOpsFresh_of qs cs; iexact B
  | [], _ :: _ => by
    iintro H; ihave %h := BigSepL2.bigSepL2_nil_inv_left $$ H; cases h
  | _ :: _, [] => by
    iintro H; ihave %h := BigSepL2.bigSepL2_nil_inv_right $$ H; cases h

/-! ## The member, frozen, with its witness -/

theorem reqOpU_range_fresh (iv : GoInterface) (r : RangeReqC) :
    reqOpURo (GF := GF) iv (some (.range r)) ⊢ reqOpUFresh iv (some (.range r)) -∗
      ∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyR #w ∧ w ≠ null⌝ ∗
        w.[etcdserverpb.RequestOp_RequestRange, go!"RequestRange"] ↦□ q ∗ rangeReqRoC q r ∗ guardF (rangeReqSize r) (rangeReqFresh q r) := by
  simp only [reqOpURo, reqOpUFresh]
  iintro ⟨%w, %q, %h, #HW, #HQ⟩ ⟨%w', %q', %h', #HW', #HF⟩
  obtain ⟨-, e⟩ := mkOk_inj (sem := sem) (h.1.symm.trans h')
  subst e
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
  subst e
  iexists w, q; iframe HW HQ HF; ipureintro; exact h

theorem reqOpU_put_fresh (iv : GoInterface) (r : PutReqC) :
    reqOpURo (GF := GF) iv (some (.put r)) ⊢ reqOpUFresh iv (some (.put r)) -∗
      ∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyP #w ∧ w ≠ null⌝ ∗
        w.[etcdserverpb.RequestOp_RequestPut, go!"RequestPut"] ↦□ q ∗ putReqRoC q r ∗ guardF (putReqSize r) (putReqFresh q r) := by
  simp only [reqOpURo, reqOpUFresh]
  iintro ⟨%w, %q, %h, #HW, #HQ⟩ ⟨%w', %q', %h', #HW', #HF⟩
  obtain ⟨-, e⟩ := mkOk_inj (sem := sem) (h.1.symm.trans h')
  subst e
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
  subst e
  iexists w, q; iframe HW HQ HF; ipureintro; exact h

theorem reqOpU_delRange_fresh (iv : GoInterface) (r : DelRangeReqC) :
    reqOpURo (GF := GF) iv (some (.delRange r)) ⊢ reqOpUFresh iv (some (.delRange r)) -∗
      ∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyD #w ∧ w ≠ null⌝ ∗
        w.[etcdserverpb.RequestOp_RequestDeleteRange, go!"RequestDeleteRange"] ↦□ q ∗ delRangeReqRoC q r ∗
        guardF (delRangeReqSize r) (delRangeReqFresh q r) := by
  simp only [reqOpURo, reqOpUFresh]
  iintro ⟨%w, %q, %h, #HW, #HQ⟩ ⟨%w', %q', %h', #HW', #HF⟩
  obtain ⟨-, e⟩ := mkOk_inj (sem := sem) (h.1.symm.trans h')
  subst e
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
  subst e
  iexists w, q; iframe HW HQ HF; ipureintro; exact h

theorem reqOpU_txn_fresh (iv : GoInterface) (t : TxnReqC) :
    reqOpURo (GF := GF) iv (some (.txn t)) ⊢ reqOpUFresh iv (some (.txn t)) -∗
      ∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyT #w ∧ w ≠ null⌝ ∗
        w.[etcdserverpb.RequestOp_RequestTxn, go!"RequestTxn"] ↦□ q ∗ txnReqRoC q t ∗ txnReqFresh q t := by
  simp only [reqOpURo, reqOpUFresh]
  iintro ⟨%w, %q, %h, #HW, #HQ⟩ ⟨%w', %q', %h', #HW', #HF⟩
  obtain ⟨-, e⟩ := mkOk_inj (sem := sem) (h.1.symm.trans h')
  subst e
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
  subst e
  iexists w, q; iframe HW HQ HF; ipureintro; exact h

/-- **The frozen `Request` field and a witness's agree**: the witness's member at the frozen field's value. -/
theorem reqOpFresh_member (l : Loc) (c : ReqOpC) (iv : GoInterface) :
    (l.[etcdserverpb.RequestOp, go!"Request"] ↦□ iv : IProp GF) -∗ reqOpFresh l c -∗
      guardF (reqOpSize c) (pbFresh etcdserverpb.RequestOp l c.uf (reqOpSize c)) ∗ reqOpUFresh iv c.req := by
  rw [reqOpFresh_eq]
  iintro #HR ⟨#Hpf, %iv', #HR', #HU⟩
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HR HR'
  subst e
  iframe Hpf HU

/-- **The frozen lists and a witness's agree**: the witness's elements at the frozen slices' pointers. -/
theorem txnReqFresh_elems (l : Loc) (t : TxnReqC) (s1 s2 s3 : GoSlice) (ps1 ps2 ps3 : List Loc) :
    (l.[etcdserverpb.TxnRequest, go!"Compare"] ↦□ s1 : IProp GF) -∗ s1 ↦*□ ps1 -∗
      l.[etcdserverpb.TxnRequest, go!"Success"] ↦□ s2 -∗ s2 ↦*□ ps2 -∗
      l.[etcdserverpb.TxnRequest, go!"Failure"] ↦□ s3 -∗ s3 ↦*□ ps3 -∗ txnReqFresh l t -∗
      guardF (txnReqSize t) (pbFresh etcdserverpb.TxnRequest l t.uf (txnReqSize t)) ∗ txnReqSubFresh ps1 ps2 ps3 t := by
  rw [txnReqFresh_eq]
  iintro #A1 #A2 #B1 #B2 #C1 #C2 ⟨#Hpf, ⟨%s1', %ps1', #A1', #A2', #A3⟩, ⟨%s2', %ps2', #B1', #B2', #B3⟩,
    ⟨%s3', %ps3', #C1', #C2', #C3⟩⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ A1 A1'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ B1 B1'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ C1 C1'
  subst e1 e2 e3
  ihave %f1 := ownSlice_agree _ _ _ _ _ $$ A2 A2'
  ihave %f2 := ownSlice_agree _ _ _ _ _ $$ B2 B2'
  ihave %f3 := ownSlice_agree _ _ _ _ _ $$ C2 C2'
  subst f1 f2 f3
  iframe Hpf
  unfold txnReqSubFresh
  iframe A3 B3 C3

/-! ## Owned -/

/-- **An owned `*RequestOp` holding `c`**, its cache `sc`, its `Request` field `iv` frozen at its (frozen)
member. -/
def reqOpOwnP (l : Loc) (c : ReqOpC) (sc : w32) (iv : GoInterface) : IProp GF :=
  iprop(∃ v : etcdserverpb.RequestOp, l ↦ v ∗
    ⌜v.Request' = iv ∧ v.sizeCache' = sc ∧ ufWire reqOpSchema c.uf⌝ ∗
    reqOpURo iv c.req ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*RequestOp` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def reqOpOwnC (l : Loc) (c : ReqOpC) : IProp GF :=
  iprop(∃ (sc : w32) (iv : GoInterface), reqOpOwnP l c sc iv)

/-- An owned `*RequestOp` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def reqOpOwnFresh (l : Loc) (c : ReqOpC) : IProp GF :=
  iprop(∃ iv : GoInterface, reqOpOwnP l c (cacheStore (reqOpSize c)) iv ∗ reqOpUFresh iv c.req)

/-- Any owned `*RequestOp`. -/
def reqOpAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.RequestOp, l ↦ v)

/-- **An owned `*TxnRequest` holding `t`**, its cache `sc`, its slices `s1 s2 s3` of frozen elements
`ps1 ps2 ps3`. -/
def txnReqOwnP (l : Loc) (t : TxnReqC) (sc : w32) (s1 s2 s3 : GoSlice) (ps1 ps2 ps3 : List Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.TxnRequest, l ↦ v ∗
    ⌜v.Compare' = s1 ∧ v.Success' = s2 ∧ v.Failure' = s3 ∧ v.sizeCache' = sc ∧ ufWire txnReqSchema t.uf⌝ ∗
    (∃ d1, s1 ↦*{d1} ps1) ∗ ([∗list] q;c ∈ ps1;t.compare, cmpRoC q c) ∗
    (∃ d2, s2 ↦*{d2} ps2) ∗ reqOpsRoC ps2 t.success ∗
    (∃ d3, s3 ↦*{d3} ps3) ∗ reqOpsRoC ps3 t.failure ∗
    (∃ du, v.unknownFields' ↦*{du} t.uf))

/-- An owned `*TxnRequest` holding `t` (`PbOwned`'s `ownC`, and the decoded object). -/
def txnReqOwnC (l : Loc) (t : TxnReqC) : IProp GF :=
  iprop(∃ (sc : w32) (s1 s2 s3 : GoSlice) (ps1 ps2 ps3 : List Loc), txnReqOwnP l t sc s1 s2 s3 ps1 ps2 ps3)

/-- An owned `*TxnRequest` holding `t`, fresh (`PbOwned`'s `ownCFresh`). -/
def txnReqOwnFresh (l : Loc) (t : TxnReqC) : IProp GF :=
  iprop(∃ (s1 s2 s3 : GoSlice) (ps1 ps2 ps3 : List Loc),
    txnReqOwnP l t (cacheStore (txnReqSize t)) s1 s2 s3 ps1 ps2 ps3 ∗ txnReqSubFresh ps1 ps2 ps3 t)

/-- Any owned `*TxnRequest`. -/
def txnReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.TxnRequest, l ↦ v)

/-! ## While it is decoded or merged into -/

mutual
/-- **A `*RequestOp` at `l` holding `c` while it is decoded or merged into**: the struct, its member (in its
wrapper) and the unknown fields (with their capacity) owned whole. -/
def reqOpDecSt (l : Loc) : ReqOpC → IProp GF
  | ⟨o, uf⟩ => iprop(∃ v : etcdserverpb.RequestOp, l ↦ v ∗ reqOpUDec v.Request' o ∗
      v.unknownFields' ↦* uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))
/-- **The member while decoded**: `nil`, or a non-nil wrapper (owned) whose field holds the member (decoded). -/
def reqOpUDec (iv : GoInterface) : Option ReqOpU → IProp GF
  | none => iprop(⌜iv = interface.nil⌝)
  | some (.range r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyR #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.RequestOp_RequestRange, go!"RequestRange"] ↦ q ∗ rangeReqDecSt q r)
  | some (.put r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyP #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.RequestOp_RequestPut, go!"RequestPut"] ↦ q ∗ putReqDecSt q r)
  | some (.delRange r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyD #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.RequestOp_RequestDeleteRange, go!"RequestDeleteRange"] ↦ q ∗ delRangeReqDecSt q r)
  | some (.txn t) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyT #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.RequestOp_RequestTxn, go!"RequestTxn"] ↦ q ∗ txnReqDecSt q t)
/-- **A `*TxnRequest` at `l` holding `t` while it is decoded or merged into**: the struct, its slices (with
their capacity, appended to) and every element (decoded) owned whole. -/
def txnReqDecSt (l : Loc) : TxnReqC → IProp GF
  | .mk cs ss fs uf => iprop(∃ v : etcdserverpb.TxnRequest, l ↦ v ∗
      (∃ ps1 : List Loc, v.Compare' ↦* ps1 ∗ ownSliceCap Loc v.Compare' (DFrac.own 1) ∗
        [∗list] q;c ∈ ps1;cs, cmpDecSt q c) ∗
      (∃ ps2 : List Loc, v.Success' ↦* ps2 ∗ ownSliceCap Loc v.Success' (DFrac.own 1) ∗ reqOpsDecSt ps2 ss) ∗
      (∃ ps3 : List Loc, v.Failure' ↦* ps3 ∗ ownSliceCap Loc v.Failure' (DFrac.own 1) ∗ reqOpsDecSt ps3 fs) ∗
      v.unknownFields' ↦* uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))
/-- Each element while decoded. -/
def reqOpsDecSt : List Loc → List ReqOpC → IProp GF
  | [], [] => iprop(True)
  | q :: qs, c :: cs => iprop(reqOpDecSt q c ∗ reqOpsDecSt qs cs)
  | _, _ => iprop(False)
end

theorem reqOpDecSt_eq (l : Loc) (c : ReqOpC) :
    reqOpDecSt (GF := GF) l c = iprop(∃ v : etcdserverpb.RequestOp, l ↦ v ∗ reqOpUDec v.Request' c.req ∗
      v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1)) := by
  rcases c with ⟨o, uf⟩; rfl

theorem txnReqDecSt_eq (l : Loc) (t : TxnReqC) :
    txnReqDecSt (GF := GF) l t = iprop(∃ v : etcdserverpb.TxnRequest, l ↦ v ∗
      (∃ ps1 : List Loc, v.Compare' ↦* ps1 ∗ ownSliceCap Loc v.Compare' (DFrac.own 1) ∗
        [∗list] q;c ∈ ps1;t.compare, cmpDecSt q c) ∗
      (∃ ps2 : List Loc, v.Success' ↦* ps2 ∗ ownSliceCap Loc v.Success' (DFrac.own 1) ∗
        reqOpsDecSt ps2 t.success) ∗
      (∃ ps3 : List Loc, v.Failure' ↦* ps3 ∗ ownSliceCap Loc v.Failure' (DFrac.own 1) ∗
        reqOpsDecSt ps3 t.failure) ∗
      v.unknownFields' ↦* t.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1)) := by
  rcases t with ⟨cs, ss, fs, uf⟩; rfl

theorem reqOpsDecSt_to : ∀ (ps : List Loc) (cs : List ReqOpC),
    reqOpsDecSt (GF := GF) ps cs ⊢ [∗list] q;c ∈ ps;cs, reqOpDecSt q c
  | [], [] => by simp only [reqOpsDecSt]; iintro -; iapply BigSepL2.bigSepL2_nil.2; itrivial
  | q :: qs, c :: cs => by
    simp only [reqOpsDecSt]
    iintro ⟨A, B⟩
    iapply BigSepL2.bigSepL2_cons.2
    iframe A
    iapply reqOpsDecSt_to qs cs; iexact B
  | [], _ :: _ => by simp only [reqOpsDecSt]; iintro %h; exact h.elim
  | _ :: _, [] => by simp only [reqOpsDecSt]; iintro %h; exact h.elim

theorem reqOpsDecSt_of : ∀ (ps : List Loc) (cs : List ReqOpC),
    ([∗list] q;c ∈ ps;cs, reqOpDecSt (GF := GF) q c) ⊢ reqOpsDecSt ps cs
  | [], [] => by simp only [reqOpsDecSt]; iintro -; itrivial
  | q :: qs, c :: cs => by
    simp only [reqOpsDecSt]
    iintro H
    icases BigSepL2.bigSepL2_cons.1 $$ H with ⟨A, B⟩
    iframe A
    iapply reqOpsDecSt_of qs cs; iexact B
  | [], _ :: _ => by
    iintro H; ihave %h := BigSepL2.bigSepL2_nil_inv_left $$ H; cases h
  | _ :: _, [] => by
    iintro H; ihave %h := BigSepL2.bigSepL2_nil_inv_right $$ H; cases h

theorem reqOpDecSt_any (l : Loc) (c : ReqOpC) : reqOpDecSt (GF := GF) l c ⊢ reqOpAny l := by
  rw [reqOpDecSt_eq]; unfold reqOpAny
  iintro ⟨%v, Hl, -⟩; iexists v; iexact Hl

theorem txnReqDecSt_any (l : Loc) (t : TxnReqC) : txnReqDecSt (GF := GF) l t ⊢ txnReqAny l := by
  rw [txnReqDecSt_eq]; unfold txnReqAny
  iintro ⟨%v, Hl, -⟩; iexists v; iexact Hl

/-! ### Empty `Key` and `RangeEnd` fields are `nil`

protobuf-go decodes an empty `bytes` field as `nil`, at every level of a transaction
(`examples/axiomcx/reqsizecache/rangeend_test.go`). etcd reads a `RangeEnd` that is empty and not `nil` as "every key
from this one" (`txn.rangeEndOf`), so a server needs it of the requests it decoded. -/

mutual
/-- **Every empty `Key` and `RangeEnd` below the `*RequestOp` `l` is a `nil` slice** (persistent). -/
def reqOpBytesNil (l : Loc) : ReqOpC → IProp GF
  | ⟨o, _⟩ => iprop(∃ iv : GoInterface, l.[etcdserverpb.RequestOp, go!"Request"] ↦□ iv ∗ reqOpUBytesNil iv o)
/-- The member's (a put's `Key` and `Value` are not covered: nothing reads whether they are `nil`). -/
def reqOpUBytesNil (iv : GoInterface) : Option ReqOpU → IProp GF
  | none => iprop(True)
  | some (.range r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyR #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.RequestOp_RequestRange, go!"RequestRange"] ↦□ q ∗ rangeReqBytesNil q r)
  | some (.put _) => iprop(True)
  | some (.delRange r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyD #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.RequestOp_RequestDeleteRange, go!"RequestDeleteRange"] ↦□ q ∗ delRangeReqBytesNil q r)
  | some (.txn t) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyT #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.RequestOp_RequestTxn, go!"RequestTxn"] ↦□ q ∗ txnReqBytesNil q t)
/-- **Every empty `Key` and `RangeEnd` of the comparisons and operations of the `*TxnRequest` `l`, at every depth, is
a `nil` slice** (persistent). -/
def txnReqBytesNil (l : Loc) : TxnReqC → IProp GF
  | .mk cs ss fs _ => iprop(
      (∃ (s1 : GoSlice) (ps1 : List Loc),
        l.[etcdserverpb.TxnRequest, go!"Compare"] ↦□ s1 ∗ s1 ↦*□ ps1 ∗ ([∗list] q;c ∈ ps1;cs, cmpBytesNil q c)) ∗
      (∃ (s2 : GoSlice) (ps2 : List Loc),
        l.[etcdserverpb.TxnRequest, go!"Success"] ↦□ s2 ∗ s2 ↦*□ ps2 ∗ reqOpsBytesNil ps2 ss) ∗
      (∃ (s3 : GoSlice) (ps3 : List Loc),
        l.[etcdserverpb.TxnRequest, go!"Failure"] ↦□ s3 ∗ s3 ↦*□ ps3 ∗ reqOpsBytesNil ps3 fs))
/-- Each operation's. -/
def reqOpsBytesNil : List Loc → List ReqOpC → IProp GF
  | [], [] => iprop(True)
  | q :: qs, c :: cs => iprop(reqOpBytesNil q c ∗ reqOpsBytesNil qs cs)
  | _, _ => iprop(False)
end

mutual
theorem reqOpBytesNil_pers (l : Loc) : ∀ c : ReqOpC, Persistent (reqOpBytesNil (GF := GF) l c)
  | ⟨o, _⟩ => by
    have := fun iv => reqOpUBytesNil_pers iv o
    simp only [reqOpBytesNil]; infer_instance
theorem reqOpUBytesNil_pers (iv : GoInterface) : ∀ o : Option ReqOpU, Persistent (reqOpUBytesNil (GF := GF) iv o)
  | none => by simp only [reqOpUBytesNil]; infer_instance
  | some (.range _) => by simp only [reqOpUBytesNil]; infer_instance
  | some (.put _) => by simp only [reqOpUBytesNil]; infer_instance
  | some (.delRange _) => by simp only [reqOpUBytesNil]; infer_instance
  | some (.txn t) => by
    have := fun q => txnReqBytesNil_pers q t
    simp only [reqOpUBytesNil]; infer_instance
theorem txnReqBytesNil_pers (l : Loc) : ∀ t : TxnReqC, Persistent (txnReqBytesNil (GF := GF) l t)
  | .mk _ ss fs _ => by
    have := fun ps => reqOpsBytesNil_pers ps ss
    have := fun ps => reqOpsBytesNil_pers ps fs
    simp only [txnReqBytesNil]; infer_instance
theorem reqOpsBytesNil_pers : ∀ (ps : List Loc) (cs : List ReqOpC), Persistent (reqOpsBytesNil (GF := GF) ps cs)
  | [], [] => by simp only [reqOpsBytesNil]; infer_instance
  | q :: qs, c :: cs => by
    have := reqOpBytesNil_pers q c
    have := reqOpsBytesNil_pers qs cs
    simp only [reqOpsBytesNil]; infer_instance
  | [], _ :: _ => by simp only [reqOpsBytesNil]; infer_instance
  | _ :: _, [] => by simp only [reqOpsBytesNil]; infer_instance
end

instance reqOpBytesNil_persistent (l : Loc) (c : ReqOpC) :
    Persistent (reqOpBytesNil (GF := GF) l c) := reqOpBytesNil_pers l c
instance reqOpsBytesNil_persistent (ps : List Loc) (cs : List ReqOpC) :
    Persistent (reqOpsBytesNil (GF := GF) ps cs) := reqOpsBytesNil_pers ps cs
instance reqOpUBytesNil_persistent (iv : GoInterface) (o : Option ReqOpU) :
    Persistent (reqOpUBytesNil (GF := GF) iv o) := reqOpUBytesNil_pers iv o
instance txnReqBytesNil_persistent (l : Loc) (t : TxnReqC) :
    Persistent (txnReqBytesNil (GF := GF) l t) := txnReqBytesNil_pers l t

theorem txnReqBytesNil_eq (l : Loc) (t : TxnReqC) :
    txnReqBytesNil (GF := GF) l t = iprop(
      (∃ (s1 : GoSlice) (ps1 : List Loc), l.[etcdserverpb.TxnRequest, go!"Compare"] ↦□ s1 ∗ s1 ↦*□ ps1 ∗
        ([∗list] q;c ∈ ps1;t.compare, cmpBytesNil q c)) ∗
      (∃ (s2 : GoSlice) (ps2 : List Loc), l.[etcdserverpb.TxnRequest, go!"Success"] ↦□ s2 ∗ s2 ↦*□ ps2 ∗
        reqOpsBytesNil ps2 t.success) ∗
      (∃ (s3 : GoSlice) (ps3 : List Loc), l.[etcdserverpb.TxnRequest, go!"Failure"] ↦□ s3 ∗ s3 ↦*□ ps3 ∗
        reqOpsBytesNil ps3 t.failure)) := by
  rcases t with ⟨cs, ss, fs, uf⟩; rfl

/-- **The decoded `*TxnRequest` holding `t`** (`PbModelC`'s `decC`): the owned object, its elements frozen and their
empty `Key` and `RangeEnd` fields `nil` at every depth. -/
def txnReqDecC (l : Loc) (t : TxnReqC) : IProp GF :=
  iprop(∃ (sc : w32) (s1 s2 s3 : GoSlice) (ps1 ps2 ps3 : List Loc), txnReqOwnP l t sc s1 s2 s3 ps1 ps2 ps3 ∗
    ([∗list] q;c ∈ ps1;t.compare, cmpBytesNil q c) ∗ reqOpsBytesNil ps2 t.success ∗ reqOpsBytesNil ps3 t.failure)

/-- **The decoded object is owned** (`PbOwnedOk`'s first law, by `pbOwned_dec_of_ent`). -/
theorem txnReqDecC_own (l : Loc) (t : TxnReqC) : txnReqDecC (GF := GF) l t ⊢ txnReqOwnC l t := by
  unfold txnReqDecC txnReqOwnC
  iintro ⟨%sc, %s1, %s2, %s3, %ps1, %ps2, %ps3, H, -⟩
  iexists sc, s1, s2, s3, ps1, ps2, ps3
  iexact H

/-! ### Frozen at the end -/

theorem cmpsDec_freezeNil (ps : List Loc) (E : CoPset) : ∀ cs : List CmpC, (∀ c ∈ cs, ufWire cmpSchema c.uf) →
    ([∗list] p;c ∈ ps;cs, cmpDecSt (GF := GF) p c) ⊢ |={E}=> ([∗list] p;c ∈ ps;cs, cmpRoC p c) ∗ [∗list] p;c ∈ ps;cs, cmpBytesNil p c := by
  induction ps with
  | nil =>
    intro cs _
    iintro H
    ihave %h := BigSepL2.bigSepL2_nil_inv_left $$ H
    subst h
    imodintro
    isplitl
    · iapply BigSepL2.bigSepL2_nil.2; itrivial
    · iapply BigSepL2.bigSepL2_nil.2; itrivial
  | cons p ps ih =>
    intro cs hu
    iintro H
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H with ⟨%c, %cs', %e, H1, Hs⟩
    subst e
    imod (cmpDecSt_freezeNil p c (hu c (List.mem_cons_self ..)) E) $$ H1 with ⟨H1, #N1⟩
    imod (ih cs' (fun c' hc' => hu c' (List.mem_cons_of_mem _ hc'))) $$ Hs with ⟨Hs, #Ns⟩
    imodintro
    isplitl
    · iapply BigSepL2.bigSepL2_cons.2
      isplitl [H1]
      · iexact H1
      · iexact Hs
    · iapply BigSepL2.bigSepL2_cons.2
      iframe N1 Ns

theorem reqOpsUfOk_cons {c : ReqOpC} {cs : List ReqOpC} (h : ∀ x ∈ c :: cs, reqOpUfOk x) :
    reqOpUfOk c ∧ ∀ x ∈ cs, reqOpUfOk x :=
  ⟨h c (List.mem_cons_self ..), fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

mutual
/-- **A decoded `RequestOp`, frozen**, its empty `Key` and `RangeEnd` fields `nil` (its unknown fields valid at every level; by
structural recursion). -/
theorem reqOpDecSt_freezeNil (l : Loc) (E : CoPset) : ∀ c : ReqOpC, reqOpUfOk c →
    reqOpDecSt (GF := GF) l c ⊢ |={E}=> reqOpRoC l c ∗ reqOpBytesNil l c
  | ⟨o, uf⟩, hu => by
    have hu' := (reqOpUfOk_iff ⟨o, uf⟩).1 hu
    simp only [reqOpDecSt, reqOpRoC, reqOpBytesNil]
    iintro ⟨%v, Hl, HO, HUs, -⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    rcases v with ⟨st, rq, us, sc⟩
    simp only
    iStructNamed Hl
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Request with #H1
    imod (reqOpUDec_freezeNil rq E o hu'.2) $$ HO with ⟨#HO, #NO⟩
    imod pbMsg_alloc etcdserverpb.RequestOp l st sc us uf E
      (by show ufWire (pbSchemaOf etcdserverpb.RequestOp.ty) uf
          rw [pbSchemaOf_reqOp]; exact ufWire_nilSchema hu'.1) $$ [state sizeCache unknownFields HUs]
      with #Hpb
    · iframe
    imodintro
    isplitr
    · isplitr
      · ipureintro; exact Hl0
      isplitr
      · iexists rq; iframe H1 HO
      iframe Hpb
      ipureintro; exact hu'.1
    · iexists rq; iframe H1 NO
/-- The member, frozen. -/
theorem reqOpUDec_freezeNil (iv : GoInterface) (E : CoPset) : ∀ o : Option ReqOpU, reqOpUUfOk o →
    reqOpUDec (GF := GF) iv o ⊢ |={E}=> reqOpURo iv o ∗ reqOpUBytesNil iv o
  | none, _ => by
    simp only [reqOpUDec, reqOpURo, reqOpUBytesNil]
    iintro %h
    imodintro
    isplitl
    · ipureintro; exact h
    · itrivial
  | some (.range r), hu => by
    simp only [reqOpUDec, reqOpURo, reqOpUBytesNil]
    iintro ⟨%w, %q, %h, HW, HQ⟩
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HW with #HW
    imod (rangeReqDecSt_freezeNil q r ((reqOpUUfOk_range r).1 hu) E) $$ HQ with ⟨#HQ, #NQ⟩
    imodintro
    isplitr
    · iexists w, q; iframe HW HQ; ipureintro; exact h
    · iexists w, q; iframe HW NQ; ipureintro; exact h
  | some (.put r), hu => by
    simp only [reqOpUDec, reqOpURo, reqOpUBytesNil]
    iintro ⟨%w, %q, %h, HW, HQ⟩
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HW with #HW
    imod (putReqDecSt_freeze q r ((reqOpUUfOk_put r).1 hu) E) $$ HQ with #HQ
    imodintro
    isplitr
    · iexists w, q; iframe HW HQ; ipureintro; exact h
    · itrivial
  | some (.delRange r), hu => by
    simp only [reqOpUDec, reqOpURo, reqOpUBytesNil]
    iintro ⟨%w, %q, %h, HW, HQ⟩
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HW with #HW
    imod (delRangeReqDecSt_freezeNil q r ((reqOpUUfOk_delRange r).1 hu) E) $$ HQ with ⟨#HQ, #NQ⟩
    imodintro
    isplitr
    · iexists w, q; iframe HW HQ; ipureintro; exact h
    · iexists w, q; iframe HW NQ; ipureintro; exact h
  | some (.txn t), hu => by
    simp only [reqOpUDec, reqOpURo, reqOpUBytesNil]
    iintro ⟨%w, %q, %h, HW, HQ⟩
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HW with #HW
    imod (txnReqDecSt_freezeNil q E t ((reqOpUUfOk_txn t).1 hu)) $$ HQ with ⟨#HQ, #NQ⟩
    imodintro
    isplitr
    · iexists w, q; iframe HW HQ; ipureintro; exact h
    · iexists w, q; iframe HW NQ; ipureintro; exact h
/-- **A decoded `TxnRequest`, frozen.** -/
theorem txnReqDecSt_freezeNil (l : Loc) (E : CoPset) : ∀ t : TxnReqC, txnReqUfOk t →
    txnReqDecSt (GF := GF) l t ⊢ |={E}=> txnReqRoC l t ∗ txnReqBytesNil l t
  | .mk cs ss fs uf, hu => by
    have hu' := (txnReqUfOk_iff (.mk cs ss fs uf)).1 hu
    simp only [txnReqDecSt, txnReqRoC, txnReqBytesNil]
    iintro ⟨%v, Hl, ⟨%ps1, HS1, -, H1s⟩, ⟨%ps2, HS2, -, H2s⟩, ⟨%ps3, HS3, -, H3s⟩, HUs, -⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    rcases v with ⟨st, sl1, sl2, sl3, us, sc⟩
    simp only
    iStructNamed Hl
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Compare with #F1
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Success with #F2
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Failure with #F3
    imod ownSlice_persist _ _ _ $$ HS1 with #HS1
    imod ownSlice_persist _ _ _ $$ HS2 with #HS2
    imod ownSlice_persist _ _ _ $$ HS3 with #HS3
    imod (cmpsDec_freezeNil ps1 E cs hu'.2.1) $$ H1s with ⟨#H1s, #N1s⟩
    imod (reqOpsDec_freezeNil ps2 E ss hu'.2.2.1) $$ H2s with ⟨#H2s, #N2s⟩
    imod (reqOpsDec_freezeNil ps3 E fs hu'.2.2.2) $$ H3s with ⟨#H3s, #N3s⟩
    imod pbMsg_alloc etcdserverpb.TxnRequest l st sc us uf E
      (by show ufWire (pbSchemaOf etcdserverpb.TxnRequest.ty) uf
          rw [pbSchemaOf_txnReq]; exact ufWire_nilSchema hu'.1) $$ [state sizeCache unknownFields HUs]
      with #Hpb
    · iframe
    imodintro
    isplitr
    · isplitr
      · ipureintro; exact Hl0
      isplitr
      · isplitr
        · iexists sl1, ps1; iframe F1 HS1 H1s
        isplitr
        · iexists sl2, ps2; iframe F2 HS2 H2s
        · iexists sl3, ps3; iframe F3 HS3 H3s
      iframe Hpb
      ipureintro; exact hu'.1
    · isplitr
      · iexists sl1, ps1; iframe F1 HS1 N1s
      isplitr
      · iexists sl2, ps2; iframe F2 HS2 N2s
      · iexists sl3, ps3; iframe F3 HS3 N3s
/-- Each decoded element, frozen. -/
theorem reqOpsDec_freezeNil : ∀ (ps : List Loc) (E : CoPset) (cs : List ReqOpC), (∀ c ∈ cs, reqOpUfOk c) →
    reqOpsDecSt (GF := GF) ps cs ⊢ |={E}=> reqOpsRoC ps cs ∗ reqOpsBytesNil ps cs
  | [], _, [], _ => by simp only [reqOpsDecSt, reqOpsRoC, reqOpsBytesNil]; iintro -; imodintro; isplitl <;> itrivial
  | q :: qs, E, c :: cs, hu => by
    simp only [reqOpsDecSt, reqOpsRoC, reqOpsBytesNil]
    iintro ⟨A, B⟩
    imod (reqOpDecSt_freezeNil q E c (reqOpsUfOk_cons hu).1) $$ A with ⟨A, #NA⟩
    imod (reqOpsDec_freezeNil qs E cs (reqOpsUfOk_cons hu).2) $$ B with ⟨B, #NB⟩
    imodintro
    isplitl
    · isplitl [A]
      · iexact A
      · iexact B
    · iframe NA NB
  | [], _, _ :: _, _ => by simp only [reqOpsDecSt, reqOpsRoC, reqOpsBytesNil]; iintro %h; exact h.elim
  | _ :: _, _, [], _ => by simp only [reqOpsDecSt, reqOpsRoC, reqOpsBytesNil]; iintro %h; exact h.elim
end

/-- **A decoded `TxnRequest`, frozen** (`txnReqDecSt_freezeNil` without the `nil` fields). -/
theorem txnReqDecSt_freezeRo (l : Loc) (E : CoPset) (t : TxnReqC) (hu : txnReqUfOk t) :
    txnReqDecSt (GF := GF) l t ⊢ |={E}=> txnReqRoC l t := by
  iintro H
  imod (txnReqDecSt_freezeNil l E t hu) $$ H with ⟨H, -⟩
  imodintro; iexact H

/-- **The decoded `RequestOp`, its member frozen**: the owned object. -/
theorem reqOpDecSt_freeze (l : Loc) (c : ReqOpC) (hu : reqOpUfOk c) (E : CoPset) :
    reqOpDecSt (GF := GF) l c ⊢ |={E}=> reqOpOwnC l c := by
  have hu' := (reqOpUfOk_iff c).1 hu
  rw [reqOpDecSt_eq]
  unfold reqOpOwnC reqOpOwnP
  iintro ⟨%v, Hl, HO, HUs, -⟩
  imod (reqOpUDec_freezeNil v.Request' E c.req hu'.2) $$ HO with ⟨#HO, -⟩
  imodintro
  iexists v.sizeCache', v.Request', v
  iframe Hl HO
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu'.1⟩
  iexists (DFrac.own 1); iexact HUs

/-- **The decoded `TxnRequest`, its elements frozen**: the decoded object (`txnReqDecC`). -/
theorem txnReqDecSt_dec (l : Loc) (t : TxnReqC) (hu : txnReqUfOk t) (E : CoPset) :
    txnReqDecSt (GF := GF) l t ⊢ |={E}=> txnReqDecC l t := by
  have hu' := (txnReqUfOk_iff t).1 hu
  rw [txnReqDecSt_eq]
  unfold txnReqDecC txnReqOwnP
  iintro ⟨%v, Hl, ⟨%ps1, HS1, -, H1s⟩, ⟨%ps2, HS2, -, H2s⟩, ⟨%ps3, HS3, -, H3s⟩, HUs, -⟩
  imod (cmpsDec_freezeNil ps1 E t.compare hu'.2.1) $$ H1s with ⟨#H1s, #N1s⟩
  imod (reqOpsDec_freezeNil ps2 E t.success hu'.2.2.1) $$ H2s with ⟨#H2s, #N2s⟩
  imod (reqOpsDec_freezeNil ps3 E t.failure hu'.2.2.2) $$ H3s with ⟨#H3s, #N3s⟩
  imodintro
  iexists v.sizeCache', v.Compare', v.Success', v.Failure', ps1, ps2, ps3
  iframe N1s N2s N3s
  iexists v
  iframe Hl H1s H2s H3s
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hu'.1⟩
  isplitl [HS1]
  · iexists (DFrac.own 1); iexact HS1
  isplitl [HS2]
  · iexists (DFrac.own 1); iexact HS2
  isplitl [HS3]
  · iexists (DFrac.own 1); iexact HS3
  iexists (DFrac.own 1); iexact HUs

/-! ## Validity of a frozen object -/

theorem cmpsRoC_valid (ps : List Loc) : ∀ cs : List CmpC,
    ([∗list] p;c ∈ ps;cs, cmpRoC (GF := GF) p c) ⊢ ⌜∀ c ∈ cs, ufWire cmpSchema c.uf⌝ := by
  induction ps with
  | nil =>
    intro cs
    iintro H
    ihave %h := BigSepL2.bigSepL2_nil_inv_left $$ H
    ipureintro; subst h; intro c hc; cases hc
  | cons p ps ih =>
    intro cs
    iintro H
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H with ⟨%c, %cs', %e, H1, Hs⟩
    ihave %a := ih cs' $$ Hs
    iunfold cmpRoC at H1
    icases H1 with ⟨-, -, -, %Hu⟩
    ipureintro; subst e
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact Hu
    · exact a c' hc'

mutual
/-- **A frozen `RequestOp`'s levels are valid** (by structural recursion). -/
theorem reqOpRoC_valid (l : Loc) : ∀ c : ReqOpC, reqOpRoC (GF := GF) l c ⊢ ⌜reqOpUfOk c⌝
  | ⟨o, uf⟩ => by
    simp only [reqOpRoC]
    iintro ⟨-, ⟨%iv, -, HO⟩, -, %Hu⟩
    ihave %Ho := reqOpURo_valid iv o $$ HO
    ipureintro; exact (reqOpUfOk_iff ⟨o, uf⟩).2 ⟨Hu, Ho⟩
theorem reqOpURo_valid (iv : GoInterface) : ∀ o : Option ReqOpU, reqOpURo (GF := GF) iv o ⊢ ⌜reqOpUUfOk o⌝
  | none => by iintro -; ipureintro; simp [reqOpUUfOk, reqOpULevels]
  | some (.range r) => by
    simp only [reqOpURo]
    iintro ⟨%w, %q, -, -, HQ⟩
    iunfold rangeReqRoC at HQ
    icases HQ with ⟨-, -, -, %Hu⟩
    ipureintro; exact (reqOpUUfOk_range r).2 Hu
  | some (.put r) => by
    simp only [reqOpURo]
    iintro ⟨%w, %q, -, -, HQ⟩
    iunfold putReqRoC at HQ
    icases HQ with ⟨-, -, -, %Hu⟩
    ipureintro; exact (reqOpUUfOk_put r).2 Hu
  | some (.delRange r) => by
    simp only [reqOpURo]
    iintro ⟨%w, %q, -, -, HQ⟩
    iunfold delRangeReqRoC at HQ
    icases HQ with ⟨-, -, -, %Hu⟩
    ipureintro; exact (reqOpUUfOk_delRange r).2 Hu
  | some (.txn t) => by
    simp only [reqOpURo]
    iintro ⟨%w, %q, -, -, HQ⟩
    ihave %Hu := txnReqRoC_valid q t $$ HQ
    ipureintro; exact (reqOpUUfOk_txn t).2 Hu
theorem txnReqRoC_valid (l : Loc) : ∀ t : TxnReqC, txnReqRoC (GF := GF) l t ⊢ ⌜txnReqUfOk t⌝
  | .mk cs ss fs uf => by
    simp only [txnReqRoC]
    iintro ⟨-, ⟨⟨%s1, %ps1, -, -, A3⟩, ⟨%s2, %ps2, -, -, B3⟩, ⟨%s3, %ps3, -, -, C3⟩⟩, -, %Hu⟩
    ihave %a := cmpsRoC_valid ps1 cs $$ A3
    ihave %b := reqOpsRoC_valid ps2 ss $$ B3
    ihave %c := reqOpsRoC_valid ps3 fs $$ C3
    ipureintro; exact (txnReqUfOk_iff (.mk cs ss fs uf)).2 ⟨Hu, a, b, c⟩
theorem reqOpsRoC_valid : ∀ (ps : List Loc) (cs : List ReqOpC), reqOpsRoC (GF := GF) ps cs ⊢
    ⌜∀ c ∈ cs, reqOpUfOk c⌝
  | [], [] => by iintro -; ipureintro; intro c hc; cases hc
  | q :: qs, c :: cs => by
    simp only [reqOpsRoC]
    iintro ⟨A, B⟩
    ihave %a := reqOpRoC_valid q c $$ A
    ihave %b := reqOpsRoC_valid qs cs $$ B
    ipureintro
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact a
    · exact b x hx
  | [], _ :: _ => by simp only [reqOpsRoC]; iintro %h; exact h.elim
  | _ :: _, [] => by simp only [reqOpsRoC]; iintro %h; exact h.elim
end

theorem reqOpOwnP_valid (l : Loc) (c : ReqOpC) (sc : w32) (iv : GoInterface) :
    reqOpOwnP (GF := GF) l c sc iv ⊢ ⌜reqOpUfOk c⌝ := by
  unfold reqOpOwnP
  iintro ⟨%v, -, %Hv, HO, -⟩
  ihave %Ho := reqOpURo_valid iv c.req $$ HO
  ipureintro; exact (reqOpUfOk_iff c).2 ⟨Hv.2.2, Ho⟩

theorem txnReqOwnP_valid (l : Loc) (t : TxnReqC) (sc : w32) (s1 s2 s3 : GoSlice) (ps1 ps2 ps3 : List Loc) :
    txnReqOwnP (GF := GF) l t sc s1 s2 s3 ps1 ps2 ps3 ⊢ ⌜txnReqUfOk t⌝ := by
  unfold txnReqOwnP
  iintro ⟨%v, -, %Hv, -, A, -, B, -, C, -⟩
  ihave %a := cmpsRoC_valid ps1 t.compare $$ A
  ihave %b := reqOpsRoC_valid ps2 t.success $$ B
  ihave %c := reqOpsRoC_valid ps3 t.failure $$ C
  ipureintro; exact (txnReqUfOk_iff t).2 ⟨Hv.2.2.2.2, a, b, c⟩

/-! ## Merging (`PbModelMergeFrom`) -/

/-- **`src` merged into a `TxnRequest` `t`**: each element of `src`'s lists cloned and appended, `src`'s
unknown fields appended. -/
def txnReqMergeC (t src : TxnReqC) : TxnReqC :=
  .mk (t.compare ++ src.compare) (t.success ++ src.success) (t.failure ++ src.failure) (t.uf ++ src.uf)

/-- **`src` merged into a `RequestOp` `c`**: `src`'s member merged into `c`'s when it is the same member,
else into an empty one; `src`'s unknown fields appended. -/
def reqOpMergeC (c src : ReqOpC) : ReqOpC :=
  ⟨match src.req with
    | none => c.req
    | some (.range r) => some (.range (rangeReqMergeC c.rangeOr r))
    | some (.put r) => some (.put (putReqMergeC c.putOr r))
    | some (.delRange r) => some (.delRange (delRangeReqMergeC c.delRangeOr r))
    | some (.txn t) => some (.txn (txnReqMergeC c.txnOr t)),
   c.uf ++ src.uf⟩

theorem txnReqMergeC_empty (src : TxnReqC) : txnReqMergeC txnReqEmpty src = src := by
  rcases src with ⟨cs, ss, fs, uf⟩; rfl

theorem reqOpMergeC_empty (src : ReqOpC) : reqOpMergeC reqOpEmpty src = src := by
  rcases src with ⟨_ | (r | r | r | t), uf⟩ <;>
    simp [reqOpMergeC, reqOpEmpty, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr,
      rangeReqMergeC_empty, putReqMergeC_empty, delRangeReqMergeC_empty, txnReqMergeC_empty]

/-! ## The stores and the models -/

/-- **The store of a `RequestOp`** (`Store.lean`): the oneof unset (`VTree` has no node for a conversion to an
interface, as `Compare`'s); the unknown fields not stored. -/
def reqOpTree (_m : ReqOpC) : VTree := .strct etcdserverpb.RequestOp.ty [] []

/-- **The store of a `TxnRequest`**: each list's elements pointers to their stores. -/
def txnReqTree (m : TxnReqC) : VTree :=
  .strct etcdserverpb.TxnRequest.ty
    [(go!"Compare", go.GoType.SliceType (go.GoType.PointerType etcdserverpb.Compare.ty)),
     (go!"Success", go.GoType.SliceType (go.GoType.PointerType etcdserverpb.RequestOp.ty)),
     (go!"Failure", go.GoType.SliceType (go.GoType.PointerType etcdserverpb.RequestOp.ty))]
    [sliceTree (go.GoType.PointerType etcdserverpb.Compare.ty)
       (m.compare.map fun c => .ptr etcdserverpb.Compare.ty (cmpTree c)),
     sliceTree (go.GoType.PointerType etcdserverpb.RequestOp.ty)
       (m.success.map fun c => .ptr etcdserverpb.RequestOp.ty (reqOpTree c)),
     sliceTree (go.GoType.PointerType etcdserverpb.RequestOp.ty)
       (m.failure.map fun c => .ptr etcdserverpb.RequestOp.ty (reqOpTree c))]

/-- **`RequestOp` at its wire content: the data** (no axiom). Its model is its content; it marshals within
protobuf-go's recursion limit.
`marshals` here means "encodes and round-trips": its depth part is decode-only (protobuf-go's
recursion limit is checked by `Unmarshal` alone; protobuf-go marshals a 10001-deep `TxnRequest`
without error, `examples/axiomcx/txn-depth-marshal/`), so this instance has no `PbMarshalFailOk`
(#37, 2026-12-04). -/
def pbReqOpM : PbModelC GF where
  ty := etcdserverpb.RequestOp.ty
  M := ReqOpC
  ro l m := iprop(∃ c, reqOpRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := reqOpDepth m ≤ pbRecursionLimit
  wire m bs := reqOpDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.RequestOp))
  dec l m := iprop(∃ c, reqOpOwnC l c ∗ ⌜id c = m⌝)
  C := ReqOpC
  roC := reqOpRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := reqOpLevels
  size := reqOpSize
  tree := reqOpTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := reqOpRoC_valid l c $$ H
    ipureintro; exact Hu
  decC := reqOpOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`RequestOp`'s encoder**: `reqOpEnc`, its `enc_ok` the round trip (a theorem). -/
def pbReqOpC : PbTypeC GF where
  data := pbReqOpM
  encd := { enc := reqOpEnc
            enc_ok := fun c hm hu hs => ⟨reqOpDecodeC_enc c hu hs hm, reqOpEnc_length c⟩ }

/-- **`RequestOp`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbReqOpO : PbOwned (pbReqOpC (GF := GF)) where
  ownC := reqOpOwnC
  ownCFresh := reqOpOwnFresh
  anyC := reqOpAny

/-- **`TxnRequest` at its wire content: the data** (no axiom).
`marshals` here means "encodes and round-trips": its depth part is decode-only (protobuf-go's
recursion limit is checked by `Unmarshal` alone; protobuf-go marshals a 10001-deep `TxnRequest`
without error, `examples/axiomcx/txn-depth-marshal/`), so this instance has no `PbMarshalFailOk`
(#37, 2026-12-04). -/
def pbTxnReqM : PbModelC GF where
  ty := etcdserverpb.TxnRequest.ty
  M := TxnReqC
  ro l m := iprop(∃ t, txnReqRoC l t ∗ ⌜id t = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := txnReqDepth m ≤ pbRecursionLimit
  wire m bs := txnReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.TxnRequest))
  dec l m := iprop(∃ t, txnReqDecC l t ∗ ⌜id t = m⌝)
  C := TxnReqC
  roC := txnReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := txnReqLevels
  size := txnReqSize
  tree := txnReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l t := by
    iintro #H
    ihave %Hu := txnReqRoC_valid l t $$ H
    ipureintro; exact Hu
  decC := txnReqDecC
  decC_dec l t _ := by
    iintro H
    iexists t
    iframe H
    ipureintro; rfl

/-- **`TxnRequest`'s encoder**: `txnReqEnc`, its `enc_ok` the round trip (a theorem). -/
def pbTxnReqC : PbTypeC GF where
  data := pbTxnReqM
  encd := { enc := txnReqEnc
            enc_ok := fun t hm hu hs => ⟨txnReqDecodeC_enc t hu hs hm, txnReqEnc_length t⟩ }

/-- **`TxnRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbTxnReqO : PbOwned (pbTxnReqC (GF := GF)) where
  ownC := txnReqOwnC
  ownCFresh := txnReqOwnFresh
  anyC := txnReqAny

@[simp] theorem pbEncC_pbReqOpC (c : ReqOpC) : pbEncC (pbReqOpC (GF := GF)) c = reqOpEnc c := rfl
@[simp] theorem pbReqOpC_ty : (pbReqOpC (GF := GF)).data.ty = etcdserverpb.RequestOp.ty := rfl
@[simp] theorem pbReqOpC_roC : (pbReqOpC (GF := GF)).data.roC = reqOpRoC := rfl
@[simp] theorem pbReqOpC_size : (pbReqOpC (GF := GF)).data.size = reqOpSize := rfl
@[simp] theorem pbReqOpC_decC (l : Loc) (c : ReqOpC) : (pbReqOpC (GF := GF)).data.decC l c = reqOpOwnC l c := rfl
@[simp] theorem pbReqOpC_blank (l : Loc) :
    (pbReqOpC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.RequestOp)) := rfl
theorem pbReqOpC_ufValid (c : ReqOpC) : (pbReqOpC (GF := GF)).data.ufValid c ↔ reqOpUfOk c := Iff.rfl
theorem pbReqOpC_marshals (c : ReqOpC) :
    (pbReqOpC (GF := GF)).data.marshals c ↔ reqOpDepth c ≤ pbRecursionLimit := Iff.rfl

@[simp] theorem pbEncC_pbTxnReqC (t : TxnReqC) : pbEncC (pbTxnReqC (GF := GF)) t = txnReqEnc t := rfl
@[simp] theorem pbTxnReqC_ty : (pbTxnReqC (GF := GF)).data.ty = etcdserverpb.TxnRequest.ty := rfl
@[simp] theorem pbTxnReqC_roC : (pbTxnReqC (GF := GF)).data.roC = txnReqRoC := rfl
@[simp] theorem pbTxnReqC_size : (pbTxnReqC (GF := GF)).data.size = txnReqSize := rfl
@[simp] theorem pbTxnReqC_decC (l : Loc) (t : TxnReqC) :
    (pbTxnReqC (GF := GF)).data.decC l t = txnReqDecC l t := rfl
@[simp] theorem pbTxnReqC_blank (l : Loc) :
    (pbTxnReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.TxnRequest)) := rfl
theorem pbTxnReqC_ufValid (t : TxnReqC) : (pbTxnReqC (GF := GF)).data.ufValid t ↔ txnReqUfOk t := Iff.rfl
theorem pbTxnReqC_marshals (t : TxnReqC) :
    (pbTxnReqC (GF := GF)).data.marshals t ↔ txnReqDepth t ≤ pbRecursionLimit := Iff.rfl

end defs

end EtcdPb
end EtcdGrove
end Perennial
