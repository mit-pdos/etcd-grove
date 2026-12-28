/-
**`etcdserverpb.ResponseOp` and `etcdserverpb.TxnResponse`: their witnesses, owned and decoded objects, and
their `PbTypeC`/`PbOwned` instances** (#37 S4.3 batch E, 2026-12-03), over `PbTxnResponse.lean`'s carrier and
frozen objects, as `RequestOp`'s and `TxnRequest`'s (`PbTxnRequestOwn.lean`). Mutually recursive predicates, by
structural recursion on the content; each list-valued one (`respOpsFresh`, `respOpsDecSt`) is a `[∗list]`
(`_to`/`_of`).

- **The witness** (`respOpFresh`, `txnRespFresh`): the level's flag (`pbFresh`, if its size fits an `int`: `guardF`) and its sub-messages' witnesses
  (the header's, if set: `hdrOptFresh`), through the frozen fields that reach them (`↦□`).
- **Owned** (`respOpOwnP`, `txnRespOwnP`): the struct at `1`, its sub-messages frozen (`respOpURo`, the header's
  and the elements' `roC`), its slice and unknown fields at some fraction (as `RangeResponse`'s).
- **Decoded** (`respOpDecSt`, `txnRespDecSt`): the struct, the member's wrapper field and the member (decoded in
  place), the header (`optHdrDec`), the slice with its capacity and every element, all owned whole and
  recursively; frozen at the end (`respOpDecSt_freeze`: the sub-messages' `roC`, recursively, then the owned
  object).
- **The model** (`pbRespOpM`, `pbTxnRespM`): the content; `marshals` is the nesting within protobuf-go's
  recursion limit (`respOpDepth c ≤ pbRecursionLimit`), as the request side's.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbSizeGuard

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

theorem respOpsRoC_to : ∀ (ps : List Loc) (cs : List RespOpC),
    respOpsRoC (GF := GF) ps cs ⊢ [∗list] q;c ∈ ps;cs, respOpRoC q c
  | [], [] => by simp only [respOpsRoC]; iintro -; iapply BigSepL2.bigSepL2_nil.2; itrivial
  | q :: qs, c :: cs => by
    simp only [respOpsRoC]
    iintro ⟨A, B⟩
    iapply BigSepL2.bigSepL2_cons.2
    iframe A
    iapply respOpsRoC_to qs cs; iexact B
  | [], _ :: _ => by simp only [respOpsRoC]; iintro %h; exact h.elim
  | _ :: _, [] => by simp only [respOpsRoC]; iintro %h; exact h.elim

theorem respOpsRoC_of : ∀ (ps : List Loc) (cs : List RespOpC),
    ([∗list] q;c ∈ ps;cs, respOpRoC (GF := GF) q c) ⊢ respOpsRoC ps cs
  | [], [] => by simp only [respOpsRoC]; iintro -; itrivial
  | q :: qs, c :: cs => by
    simp only [respOpsRoC]
    iintro H
    icases BigSepL2.bigSepL2_cons.1 $$ H with ⟨A, B⟩
    iframe A
    iapply respOpsRoC_of qs cs; iexact B
  | [], _ :: _ => by
    iintro H; ihave %h := BigSepL2.bigSepL2_nil_inv_left $$ H; cases h
  | _ :: _, [] => by
    iintro H; ihave %h := BigSepL2.bigSepL2_nil_inv_right $$ H; cases h

/-! ## The witness -/

/-- **The header's witness**, if it is set. -/
def hdrOptFresh (ph : Loc) : Option HdrC → IProp GF
  | none => iprop(True)
  | some h => guardF (hdrSize h) (hdrFresh ph h)

instance hdrOptFresh_persistent (ph : Loc) (o : Option HdrC) : Persistent (hdrOptFresh (GF := GF) ph o) := by
  cases o <;> unfold hdrOptFresh <;> infer_instance

mutual
/-- **A `ResponseOp`'s size caches fresh, for good**: its own flag, its member's witness. -/
def respOpFresh (l : Loc) : RespOpC → IProp GF
  | ⟨o, uf⟩ => iprop(guardF (respOpSize ⟨o, uf⟩) (pbFresh etcdserverpb.ResponseOp l uf (respOpSize ⟨o, uf⟩)) ∗
      ∃ iv : GoInterface, l.[etcdserverpb.ResponseOp, go!"Response"] ↦□ iv ∗ respOpUFresh iv o)
/-- **The member's witness**, through its wrapper's field. -/
def respOpUFresh (iv : GoInterface) : Option RespOpU → IProp GF
  | none => iprop(True)
  | some (.range r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk respOpTyR #w⌝ ∗
      w.[etcdserverpb.ResponseOp_ResponseRange, go!"ResponseRange"] ↦□ q ∗
      guardF (rangeRespSize r) (rangeRespFresh q r))
  | some (.put r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk respOpTyP #w⌝ ∗
      w.[etcdserverpb.ResponseOp_ResponsePut, go!"ResponsePut"] ↦□ q ∗
      guardF (putRespSize r) (putRespFresh q r))
  | some (.delRange r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk respOpTyD #w⌝ ∗
      w.[etcdserverpb.ResponseOp_ResponseDeleteRange, go!"ResponseDeleteRange"] ↦□ q ∗
      guardF (delRangeRespSize r) (delRangeRespFresh q r))
  | some (.txn t) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk respOpTyT #w⌝ ∗
      w.[etcdserverpb.ResponseOp_ResponseTxn, go!"ResponseTxn"] ↦□ q ∗ txnRespFresh q t)
/-- **A `TxnResponse`'s size caches fresh, for good**: its own flag, its header's and its elements'
witnesses. -/
def txnRespFresh (l : Loc) : TxnRespC → IProp GF
  | .mk h s rs uf => iprop(guardF (txnRespSize (.mk h s rs uf))
        (pbFresh etcdserverpb.TxnResponse l uf (txnRespSize (.mk h s rs uf))) ∗
      (∃ (ph : Loc) (s3 : GoSlice) (ps3 : List Loc),
        l.[etcdserverpb.TxnResponse, go!"Header"] ↦□ ph ∗ l.[etcdserverpb.TxnResponse, go!"Responses"] ↦□ s3 ∗
        s3 ↦*□ ps3 ∗ hdrOptFresh ph h ∗ respOpsFresh ps3 rs))
/-- Each element's witness. -/
def respOpsFresh : List Loc → List RespOpC → IProp GF
  | [], [] => iprop(True)
  | q :: qs, c :: cs => iprop(respOpFresh q c ∗ respOpsFresh qs cs)
  | _, _ => iprop(False)
end

mutual
theorem respOpFresh_pers (l : Loc) : ∀ c : RespOpC, Persistent (respOpFresh (GF := GF) l c)
  | ⟨o, uf⟩ => by
    have h1 : ∀ iv, Persistent (respOpUFresh (GF := GF) iv o) := fun iv => respOpUFresh_pers iv o
    simp only [respOpFresh]; infer_instance
theorem respOpUFresh_pers (iv : GoInterface) : ∀ o : Option RespOpU, Persistent (respOpUFresh (GF := GF) iv o)
  | none => by simp only [respOpUFresh]; infer_instance
  | some (.range r) => by simp only [respOpUFresh]; infer_instance
  | some (.put r) => by simp only [respOpUFresh]; infer_instance
  | some (.delRange r) => by simp only [respOpUFresh]; infer_instance
  | some (.txn t) => by
    have h1 : ∀ q, Persistent (txnRespFresh (GF := GF) q t) := fun q => txnRespFresh_pers q t
    simp only [respOpUFresh]; infer_instance
theorem txnRespFresh_pers (l : Loc) : ∀ t : TxnRespC, Persistent (txnRespFresh (GF := GF) l t)
  | .mk h s rs uf => by
    have h1 : ∀ ps, Persistent (respOpsFresh (GF := GF) ps rs) := fun ps => respOpsFresh_pers ps rs
    simp only [txnRespFresh]; infer_instance
theorem respOpsFresh_pers : ∀ (ps : List Loc) (cs : List RespOpC), Persistent (respOpsFresh (GF := GF) ps cs)
  | [], [] => by simp only [respOpsFresh]; infer_instance
  | q :: qs, c :: cs => by
    have h1 := respOpFresh_pers q c
    have h2 := respOpsFresh_pers qs cs
    simp only [respOpsFresh]; infer_instance
  | [], _ :: _ => by simp only [respOpsFresh]; infer_instance
  | _ :: _, [] => by simp only [respOpsFresh]; infer_instance
end

instance respOpFresh_persistent (l : Loc) (c : RespOpC) : Persistent (respOpFresh (GF := GF) l c) :=
  respOpFresh_pers l c
instance respOpUFresh_persistent (iv : GoInterface) (o : Option RespOpU) :
    Persistent (respOpUFresh (GF := GF) iv o) := respOpUFresh_pers iv o
instance txnRespFresh_persistent (l : Loc) (t : TxnRespC) : Persistent (txnRespFresh (GF := GF) l t) :=
  txnRespFresh_pers l t
instance respOpsFresh_persistent (ps : List Loc) (cs : List RespOpC) :
    Persistent (respOpsFresh (GF := GF) ps cs) := respOpsFresh_pers ps cs

theorem respOpFresh_eq (l : Loc) (c : RespOpC) :
    respOpFresh (GF := GF) l c = iprop(guardF (respOpSize c) (pbFresh etcdserverpb.ResponseOp l c.uf (respOpSize c)) ∗
      ∃ iv : GoInterface, l.[etcdserverpb.ResponseOp, go!"Response"] ↦□ iv ∗ respOpUFresh iv c.resp) := by
  rcases c with ⟨o, uf⟩; rfl

/-- **A `TxnResponse`'s sub-messages' witnesses** (its header's at `ph`, its elements' at `ps3`). -/
def txnRespSubFresh (ph : Loc) (ps3 : List Loc) (t : TxnRespC) : IProp GF :=
  iprop(hdrOptFresh ph t.header ∗ respOpsFresh ps3 t.responses)

instance txnRespSubFresh_persistent (ph : Loc) (ps3 : List Loc) (t : TxnRespC) :
    Persistent (txnRespSubFresh (GF := GF) ph ps3 t) := by
  unfold txnRespSubFresh; infer_instance

theorem txnRespFresh_eq (l : Loc) (t : TxnRespC) :
    txnRespFresh (GF := GF) l t = iprop(guardF (txnRespSize t) (pbFresh etcdserverpb.TxnResponse l t.uf (txnRespSize t)) ∗
      (∃ (ph : Loc) (s3 : GoSlice) (ps3 : List Loc),
        l.[etcdserverpb.TxnResponse, go!"Header"] ↦□ ph ∗ l.[etcdserverpb.TxnResponse, go!"Responses"] ↦□ s3 ∗
        s3 ↦*□ ps3 ∗ hdrOptFresh ph t.header ∗ respOpsFresh ps3 t.responses)) := by
  rcases t with ⟨h, s, rs, uf⟩; rfl

theorem respOpsFresh_to : ∀ (ps : List Loc) (cs : List RespOpC),
    respOpsFresh (GF := GF) ps cs ⊢ [∗list] q;c ∈ ps;cs, respOpFresh q c
  | [], [] => by simp only [respOpsFresh]; iintro -; iapply BigSepL2.bigSepL2_nil.2; itrivial
  | q :: qs, c :: cs => by
    simp only [respOpsFresh]
    iintro ⟨A, B⟩
    iapply BigSepL2.bigSepL2_cons.2
    iframe A
    iapply respOpsFresh_to qs cs; iexact B
  | [], _ :: _ => by simp only [respOpsFresh]; iintro %h; exact h.elim
  | _ :: _, [] => by simp only [respOpsFresh]; iintro %h; exact h.elim

theorem respOpsFresh_of : ∀ (ps : List Loc) (cs : List RespOpC),
    ([∗list] q;c ∈ ps;cs, respOpFresh (GF := GF) q c) ⊢ respOpsFresh ps cs
  | [], [] => by simp only [respOpsFresh]; iintro -; itrivial
  | q :: qs, c :: cs => by
    simp only [respOpsFresh]
    iintro H
    icases BigSepL2.bigSepL2_cons.1 $$ H with ⟨A, B⟩
    iframe A
    iapply respOpsFresh_of qs cs; iexact B
  | [], _ :: _ => by
    iintro H; ihave %h := BigSepL2.bigSepL2_nil_inv_left $$ H; cases h
  | _ :: _, [] => by
    iintro H; ihave %h := BigSepL2.bigSepL2_nil_inv_right $$ H; cases h

/-! ## The member, frozen, with its witness -/

theorem respOpU_range_fresh (iv : GoInterface) (r : RangeRespC) :
    respOpURo (GF := GF) iv (some (.range r)) ⊢ respOpUFresh iv (some (.range r)) -∗
      ∃ w q : Loc, ⌜iv = interface.mkOk respOpTyR #w ∧ w ≠ null⌝ ∗
        w.[etcdserverpb.ResponseOp_ResponseRange, go!"ResponseRange"] ↦□ q ∗ rangeRespRoC q r ∗
        guardF (rangeRespSize r) (rangeRespFresh q r) := by
  simp only [respOpURo, respOpUFresh]
  iintro ⟨%w, %q, %h, #HW, #HQ⟩ ⟨%w', %q', %h', #HW', #HF⟩
  obtain ⟨-, e⟩ := mkOk_inj (sem := sem) (h.1.symm.trans h')
  subst e
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
  subst e
  iexists w, q; iframe HW HQ HF; ipureintro; exact h

theorem respOpU_put_fresh (iv : GoInterface) (r : PutRespC) :
    respOpURo (GF := GF) iv (some (.put r)) ⊢ respOpUFresh iv (some (.put r)) -∗
      ∃ w q : Loc, ⌜iv = interface.mkOk respOpTyP #w ∧ w ≠ null⌝ ∗
        w.[etcdserverpb.ResponseOp_ResponsePut, go!"ResponsePut"] ↦□ q ∗ putRespRoC q r ∗ guardF (putRespSize r) (putRespFresh q r) := by
  simp only [respOpURo, respOpUFresh]
  iintro ⟨%w, %q, %h, #HW, #HQ⟩ ⟨%w', %q', %h', #HW', #HF⟩
  obtain ⟨-, e⟩ := mkOk_inj (sem := sem) (h.1.symm.trans h')
  subst e
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
  subst e
  iexists w, q; iframe HW HQ HF; ipureintro; exact h

theorem respOpU_delRange_fresh (iv : GoInterface) (r : DelRangeRespC) :
    respOpURo (GF := GF) iv (some (.delRange r)) ⊢ respOpUFresh iv (some (.delRange r)) -∗
      ∃ w q : Loc, ⌜iv = interface.mkOk respOpTyD #w ∧ w ≠ null⌝ ∗
        w.[etcdserverpb.ResponseOp_ResponseDeleteRange, go!"ResponseDeleteRange"] ↦□ q ∗ delRangeRespRoC q r ∗
        guardF (delRangeRespSize r) (delRangeRespFresh q r) := by
  simp only [respOpURo, respOpUFresh]
  iintro ⟨%w, %q, %h, #HW, #HQ⟩ ⟨%w', %q', %h', #HW', #HF⟩
  obtain ⟨-, e⟩ := mkOk_inj (sem := sem) (h.1.symm.trans h')
  subst e
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
  subst e
  iexists w, q; iframe HW HQ HF; ipureintro; exact h

theorem respOpU_txn_fresh (iv : GoInterface) (t : TxnRespC) :
    respOpURo (GF := GF) iv (some (.txn t)) ⊢ respOpUFresh iv (some (.txn t)) -∗
      ∃ w q : Loc, ⌜iv = interface.mkOk respOpTyT #w ∧ w ≠ null⌝ ∗
        w.[etcdserverpb.ResponseOp_ResponseTxn, go!"ResponseTxn"] ↦□ q ∗ txnRespRoC q t ∗ txnRespFresh q t := by
  simp only [respOpURo, respOpUFresh]
  iintro ⟨%w, %q, %h, #HW, #HQ⟩ ⟨%w', %q', %h', #HW', #HF⟩
  obtain ⟨-, e⟩ := mkOk_inj (sem := sem) (h.1.symm.trans h')
  subst e
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
  subst e
  iexists w, q; iframe HW HQ HF; ipureintro; exact h

/-- **The frozen `Response` field and a witness's agree**: the witness's member at the frozen field's value. -/
theorem respOpFresh_member (l : Loc) (c : RespOpC) (iv : GoInterface) :
    (l.[etcdserverpb.ResponseOp, go!"Response"] ↦□ iv : IProp GF) -∗ respOpFresh l c -∗
      guardF (respOpSize c) (pbFresh etcdserverpb.ResponseOp l c.uf (respOpSize c)) ∗ respOpUFresh iv c.resp := by
  rw [respOpFresh_eq]
  iintro #HR ⟨#Hpf, %iv', #HR', #HU⟩
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HR HR'
  subst e
  iframe Hpf HU

/-- **The frozen header and list and a witness's agree**: the witness's at the frozen fields' values. -/
theorem txnRespFresh_elems (l : Loc) (t : TxnRespC) (ph : Loc) (s3 : GoSlice) (ps3 : List Loc) :
    (l.[etcdserverpb.TxnResponse, go!"Header"] ↦□ ph : IProp GF) -∗
      l.[etcdserverpb.TxnResponse, go!"Responses"] ↦□ s3 -∗ s3 ↦*□ ps3 -∗ txnRespFresh l t -∗
      guardF (txnRespSize t) (pbFresh etcdserverpb.TxnResponse l t.uf (txnRespSize t)) ∗ txnRespSubFresh ph ps3 t := by
  rw [txnRespFresh_eq]
  iintro #A1 #C1 #C2 ⟨#Hpf, %ph', %s3', %ps3', #A1', #C1', #C2', #HH, #C3⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ A1 A1'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ C1 C1'
  subst e1 e3
  ihave %f3 := ownSlice_agree _ _ _ _ _ $$ C2 C2'
  subst f3
  iframe Hpf
  unfold txnRespSubFresh
  iframe HH C3

/-! ## Owned -/

/-- **An owned `*ResponseOp` holding `c`**, its cache `sc`, its `Response` field `iv` frozen at its (frozen)
member. -/
def respOpOwnP (l : Loc) (c : RespOpC) (sc : w32) (iv : GoInterface) : IProp GF :=
  iprop(∃ v : etcdserverpb.ResponseOp, l ↦ v ∗
    ⌜v.Response' = iv ∧ v.sizeCache' = sc ∧ ufWire respOpSchema c.uf⌝ ∗
    respOpURo iv c.resp ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*ResponseOp` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def respOpOwnC (l : Loc) (c : RespOpC) : IProp GF :=
  iprop(∃ (sc : w32) (iv : GoInterface), respOpOwnP l c sc iv)

/-- An owned `*ResponseOp` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def respOpOwnFresh (l : Loc) (c : RespOpC) : IProp GF :=
  iprop(∃ iv : GoInterface, respOpOwnP l c (cacheStore (respOpSize c)) iv ∗ respOpUFresh iv c.resp)

/-- Any owned `*ResponseOp`. -/
def respOpAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.ResponseOp, l ↦ v)

/-- **An owned `*TxnResponse` holding `t`**, its cache `sc`, its frozen header at `ph`, its slice `s3` of
frozen elements `ps3`. -/
def txnRespOwnP (l : Loc) (t : TxnRespC) (sc : w32) (ph : Loc) (s3 : GoSlice) (ps3 : List Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.TxnResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.Succeeded' = t.succeeded ∧ v.Responses' = s3 ∧ v.sizeCache' = sc ∧
      ufWire txnRespSchema t.uf⌝ ∗
    optHdr ph t.header ∗ (∃ d3, s3 ↦*{d3} ps3) ∗ respOpsRoC ps3 t.responses ∗
    (∃ du, v.unknownFields' ↦*{du} t.uf))

/-- An owned `*TxnResponse` holding `t` (`PbOwned`'s `ownC`, and the decoded object). -/
def txnRespOwnC (l : Loc) (t : TxnRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc) (s3 : GoSlice) (ps3 : List Loc), txnRespOwnP l t sc ph s3 ps3)

/-- An owned `*TxnResponse` holding `t`, fresh (`PbOwned`'s `ownCFresh`). -/
def txnRespOwnFresh (l : Loc) (t : TxnRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (s3 : GoSlice) (ps3 : List Loc),
    txnRespOwnP l t (cacheStore (txnRespSize t)) ph s3 ps3 ∗ txnRespSubFresh ph ps3 t)

/-- Any owned `*TxnResponse`. -/
def txnRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.TxnResponse, l ↦ v)

/-! ## While it is decoded or merged into -/

mutual
/-- **A `*ResponseOp` at `l` holding `c` while it is decoded or merged into**: the struct, its member (in its
wrapper) and the unknown fields (with their capacity) owned whole. -/
def respOpDecSt (l : Loc) : RespOpC → IProp GF
  | ⟨o, uf⟩ => iprop(∃ v : etcdserverpb.ResponseOp, l ↦ v ∗ respOpUDec v.Response' o ∗
      v.unknownFields' ↦* uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))
/-- **The member while decoded**: `nil`, or a non-nil wrapper (owned) whose field holds the member (decoded). -/
def respOpUDec (iv : GoInterface) : Option RespOpU → IProp GF
  | none => iprop(⌜iv = interface.nil⌝)
  | some (.range r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk respOpTyR #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.ResponseOp_ResponseRange, go!"ResponseRange"] ↦ q ∗ rangeRespDecSt q r)
  | some (.put r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk respOpTyP #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.ResponseOp_ResponsePut, go!"ResponsePut"] ↦ q ∗ putRespDecSt q r)
  | some (.delRange r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk respOpTyD #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.ResponseOp_ResponseDeleteRange, go!"ResponseDeleteRange"] ↦ q ∗ delRangeRespDecSt q r)
  | some (.txn t) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk respOpTyT #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.ResponseOp_ResponseTxn, go!"ResponseTxn"] ↦ q ∗ txnRespDecSt q t)
/-- **A `*TxnResponse` at `l` holding `t` while it is decoded or merged into**: the struct, its header
(decoded), its slice (with its capacity, appended to) and every element (decoded) owned whole. -/
def txnRespDecSt (l : Loc) : TxnRespC → IProp GF
  | .mk h s rs uf => iprop(∃ v : etcdserverpb.TxnResponse, l ↦ v ∗ optHdrDec v.Header' h ∗
      ⌜v.Succeeded' = s⌝ ∗
      (∃ ps3 : List Loc, v.Responses' ↦* ps3 ∗ ownSliceCap Loc v.Responses' (DFrac.own 1) ∗
        respOpsDecSt ps3 rs) ∗
      v.unknownFields' ↦* uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))
/-- Each element while decoded. -/
def respOpsDecSt : List Loc → List RespOpC → IProp GF
  | [], [] => iprop(True)
  | q :: qs, c :: cs => iprop(respOpDecSt q c ∗ respOpsDecSt qs cs)
  | _, _ => iprop(False)
end

theorem respOpDecSt_eq (l : Loc) (c : RespOpC) :
    respOpDecSt (GF := GF) l c = iprop(∃ v : etcdserverpb.ResponseOp, l ↦ v ∗ respOpUDec v.Response' c.resp ∗
      v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1)) := by
  rcases c with ⟨o, uf⟩; rfl

theorem txnRespDecSt_eq (l : Loc) (t : TxnRespC) :
    txnRespDecSt (GF := GF) l t = iprop(∃ v : etcdserverpb.TxnResponse, l ↦ v ∗ optHdrDec v.Header' t.header ∗
      ⌜v.Succeeded' = t.succeeded⌝ ∗
      (∃ ps3 : List Loc, v.Responses' ↦* ps3 ∗ ownSliceCap Loc v.Responses' (DFrac.own 1) ∗
        respOpsDecSt ps3 t.responses) ∗
      v.unknownFields' ↦* t.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1)) := by
  rcases t with ⟨h, s, rs, uf⟩; rfl

theorem respOpsDecSt_to : ∀ (ps : List Loc) (cs : List RespOpC),
    respOpsDecSt (GF := GF) ps cs ⊢ [∗list] q;c ∈ ps;cs, respOpDecSt q c
  | [], [] => by simp only [respOpsDecSt]; iintro -; iapply BigSepL2.bigSepL2_nil.2; itrivial
  | q :: qs, c :: cs => by
    simp only [respOpsDecSt]
    iintro ⟨A, B⟩
    iapply BigSepL2.bigSepL2_cons.2
    iframe A
    iapply respOpsDecSt_to qs cs; iexact B
  | [], _ :: _ => by simp only [respOpsDecSt]; iintro %h; exact h.elim
  | _ :: _, [] => by simp only [respOpsDecSt]; iintro %h; exact h.elim

theorem respOpsDecSt_of : ∀ (ps : List Loc) (cs : List RespOpC),
    ([∗list] q;c ∈ ps;cs, respOpDecSt (GF := GF) q c) ⊢ respOpsDecSt ps cs
  | [], [] => by simp only [respOpsDecSt]; iintro -; itrivial
  | q :: qs, c :: cs => by
    simp only [respOpsDecSt]
    iintro H
    icases BigSepL2.bigSepL2_cons.1 $$ H with ⟨A, B⟩
    iframe A
    iapply respOpsDecSt_of qs cs; iexact B
  | [], _ :: _ => by
    iintro H; ihave %h := BigSepL2.bigSepL2_nil_inv_left $$ H; cases h
  | _ :: _, [] => by
    iintro H; ihave %h := BigSepL2.bigSepL2_nil_inv_right $$ H; cases h

theorem respOpDecSt_any (l : Loc) (c : RespOpC) : respOpDecSt (GF := GF) l c ⊢ respOpAny l := by
  rw [respOpDecSt_eq]; unfold respOpAny
  iintro ⟨%v, Hl, -⟩; iexists v; iexact Hl

theorem txnRespDecSt_any (l : Loc) (t : TxnRespC) : txnRespDecSt (GF := GF) l t ⊢ txnRespAny l := by
  rw [txnRespDecSt_eq]; unfold txnRespAny
  iintro ⟨%v, Hl, -⟩; iexists v; iexact Hl

/-! ### Frozen at the end -/

theorem respOpsUfOk_cons {c : RespOpC} {cs : List RespOpC} (h : ∀ x ∈ c :: cs, respOpUfOk x) :
    respOpUfOk c ∧ ∀ x ∈ cs, respOpUfOk x :=
  ⟨h c (List.mem_cons_self ..), fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

mutual
/-- **A decoded `ResponseOp`, frozen** (its unknown fields valid at every level; by structural recursion). -/
theorem respOpDecSt_freezeRo (l : Loc) (E : CoPset) : ∀ c : RespOpC, respOpUfOk c →
    respOpDecSt (GF := GF) l c ⊢ |={E}=> respOpRoC l c
  | ⟨o, uf⟩, hu => by
    have hu' := (respOpUfOk_iff ⟨o, uf⟩).1 hu
    simp only [respOpDecSt, respOpRoC]
    iintro ⟨%v, Hl, HO, HUs, -⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    rcases v with ⟨st, rq, us, sc⟩
    simp only
    iStructNamed Hl
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Response with #H1
    imod (respOpUDec_freezeRo rq E o hu'.2) $$ HO with #HO
    imod pbMsg_alloc etcdserverpb.ResponseOp l st sc us uf E
      (by show ufWire (pbSchemaOf etcdserverpb.ResponseOp.ty) uf
          rw [pbSchemaOf_respOp]; exact ufWire_nilSchema hu'.1) $$ [state sizeCache unknownFields HUs]
      with #Hpb
    · iframe
    imodintro
    isplitr
    · ipureintro; exact Hl0
    isplitr
    · iexists rq; iframe H1 HO
    iframe Hpb
    ipureintro; exact hu'.1
/-- The member, frozen. -/
theorem respOpUDec_freezeRo (iv : GoInterface) (E : CoPset) : ∀ o : Option RespOpU, respOpUUfOk o →
    respOpUDec (GF := GF) iv o ⊢ |={E}=> respOpURo iv o
  | none, _ => by simp only [respOpUDec, respOpURo]; iintro H; imodintro; iexact H
  | some (.range r), hu => by
    simp only [respOpUDec, respOpURo]
    iintro ⟨%w, %q, %h, HW, HQ⟩
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HW with #HW
    imod (rangeRespDecSt_freezeRo q r ((respOpUUfOk_range r).1 hu) E) $$ HQ with #HQ
    imodintro
    iexists w, q; iframe HW HQ; ipureintro; exact h
  | some (.put r), hu => by
    simp only [respOpUDec, respOpURo]
    iintro ⟨%w, %q, %h, HW, HQ⟩
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HW with #HW
    imod (putRespDecSt_freezeRo q r ((respOpUUfOk_put r).1 hu) E) $$ HQ with #HQ
    imodintro
    iexists w, q; iframe HW HQ; ipureintro; exact h
  | some (.delRange r), hu => by
    simp only [respOpUDec, respOpURo]
    iintro ⟨%w, %q, %h, HW, HQ⟩
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HW with #HW
    imod (delRangeRespDecSt_freezeRo q r ((respOpUUfOk_delRange r).1 hu) E) $$ HQ with #HQ
    imodintro
    iexists w, q; iframe HW HQ; ipureintro; exact h
  | some (.txn t), hu => by
    simp only [respOpUDec, respOpURo]
    iintro ⟨%w, %q, %h, HW, HQ⟩
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HW with #HW
    imod (txnRespDecSt_freezeRo q E t ((respOpUUfOk_txn t).1 hu)) $$ HQ with #HQ
    imodintro
    iexists w, q; iframe HW HQ; ipureintro; exact h
/-- **A decoded `TxnResponse`, frozen.** -/
theorem txnRespDecSt_freezeRo (l : Loc) (E : CoPset) : ∀ t : TxnRespC, txnRespUfOk t →
    txnRespDecSt (GF := GF) l t ⊢ |={E}=> txnRespRoC l t
  | .mk h s rs uf, hu => by
    have hu' := (txnRespUfOk_iff (.mk h s rs uf)).1 hu
    simp only [txnRespDecSt, txnRespRoC]
    iintro ⟨%v, Hl, Hh, %Hs, ⟨%ps3, HS3, -, H3s⟩, HUs, -⟩
    imod (optHdrDec_freeze v.Header' h hu'.2.1 E) $$ Hh with #Hh
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    rcases v with ⟨st, ph, sb, sl3, us, sc⟩
    simp only at Hs ⊢
    subst Hs
    iStructNamed Hl
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Succeeded with #F2
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Responses with #F3
    imod ownSlice_persist _ _ _ $$ HS3 with #HS3
    imod (respOpsDec_freezeRo ps3 E rs hu'.2.2) $$ H3s with #H3s
    imod pbMsg_alloc etcdserverpb.TxnResponse l st sc us uf E
      (by show ufWire (pbSchemaOf etcdserverpb.TxnResponse.ty) uf
          rw [pbSchemaOf_txnResp]; exact ufWire_nilSchema hu'.1) $$ [state sizeCache unknownFields HUs]
      with #Hpb
    · iframe
    imodintro
    isplitr
    · ipureintro; exact Hl0
    isplitr
    · iexists ph, sl3, ps3; iframe F1 F2 F3 Hh HS3 H3s
    iframe Hpb
    ipureintro; exact hu'.1
/-- Each decoded element, frozen. -/
theorem respOpsDec_freezeRo : ∀ (ps : List Loc) (E : CoPset) (cs : List RespOpC), (∀ c ∈ cs, respOpUfOk c) →
    respOpsDecSt (GF := GF) ps cs ⊢ |={E}=> respOpsRoC ps cs
  | [], _, [], _ => by simp only [respOpsDecSt, respOpsRoC]; iintro H; imodintro; iexact H
  | q :: qs, E, c :: cs, hu => by
    simp only [respOpsDecSt, respOpsRoC]
    iintro ⟨A, B⟩
    imod (respOpDecSt_freezeRo q E c (respOpsUfOk_cons hu).1) $$ A with A
    imod (respOpsDec_freezeRo qs E cs (respOpsUfOk_cons hu).2) $$ B with B
    imodintro; iframe
  | [], _, _ :: _, _ => by simp only [respOpsDecSt, respOpsRoC]; iintro H; imodintro; iexact H
  | _ :: _, _, [], _ => by simp only [respOpsDecSt, respOpsRoC]; iintro H; imodintro; iexact H
end

/-- **The decoded `ResponseOp`, its member frozen**: the owned object. -/
theorem respOpDecSt_freeze (l : Loc) (c : RespOpC) (hu : respOpUfOk c) (E : CoPset) :
    respOpDecSt (GF := GF) l c ⊢ |={E}=> respOpOwnC l c := by
  have hu' := (respOpUfOk_iff c).1 hu
  rw [respOpDecSt_eq]
  unfold respOpOwnC respOpOwnP
  iintro ⟨%v, Hl, HO, HUs, -⟩
  imod (respOpUDec_freezeRo v.Response' E c.resp hu'.2) $$ HO with #HO
  imodintro
  iexists v.sizeCache', v.Response', v
  iframe Hl HO
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu'.1⟩
  iexists (DFrac.own 1); iexact HUs

/-- **The decoded `TxnResponse`, its header and elements frozen**: the owned object. -/
theorem txnRespDecSt_freeze (l : Loc) (t : TxnRespC) (hu : txnRespUfOk t) (E : CoPset) :
    txnRespDecSt (GF := GF) l t ⊢ |={E}=> txnRespOwnC l t := by
  have hu' := (txnRespUfOk_iff t).1 hu
  rw [txnRespDecSt_eq]
  unfold txnRespOwnC txnRespOwnP
  iintro ⟨%v, Hl, Hh, %Hs, ⟨%ps3, HS3, -, H3s⟩, HUs, -⟩
  imod (optHdrDec_freeze v.Header' t.header hu'.2.1 E) $$ Hh with #Hh
  imod (respOpsDec_freezeRo ps3 E t.responses hu'.2.2) $$ H3s with #H3s
  imodintro
  iexists v.sizeCache', v.Header', v.Responses', ps3, v
  iframe Hl Hh H3s
  isplitr
  · ipureintro; exact ⟨rfl, Hs, rfl, rfl, hu'.1⟩
  isplitl [HS3]
  · iexists (DFrac.own 1); iexact HS3
  iexists (DFrac.own 1); iexact HUs

/-- **The decoded `*TxnResponse` holding `t`** (`PbModelC`'s `decC`): the struct and its sub-messages owned whole
(`txnRespDecSt`: the decoder's and `Clone`'s own allocations), every level's unknown fields valid. An owned message
(`txnRespOwnC`) holds its sub-messages frozen; the receiver of a decoded one may keep its cells (grpc's reply model
gives the caller some of them, `client.txnRespMsgK`). -/
def txnRespDecC (l : Loc) (t : TxnRespC) : IProp GF :=
  iprop(txnRespDecSt l t ∗ ⌜txnRespUfOk t⌝)

/-- **The decoded object, its sub-messages frozen, is an owned one** (`PbOwnedOk`'s first law). -/
theorem txnRespDecC_own (l : Loc) (t : TxnRespC) (E : CoPset) :
    txnRespDecC (GF := GF) l t ⊢ |={E}=> txnRespOwnC l t := by
  unfold txnRespDecC
  iintro ⟨H, %Hu⟩
  iapply (txnRespDecSt_freeze l t Hu E)
  iexact H

/-! ## Validity of a frozen object -/

theorem optHdr_valid (p : Loc) (o : Option HdrC) :
    optHdr (GF := GF) p o ⊢ ⌜∀ h, o = some h → ufWire respHeaderSchema h.uf⌝ := by
  cases o with
  | none => iintro -; ipureintro; intro h e; cases e
  | some h =>
    simp only [optHdr]; unfold hdrRoC
    iintro ⟨-, -, -, %H⟩
    ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H

mutual
/-- **A frozen `ResponseOp`'s levels are valid** (by structural recursion). -/
theorem respOpRoC_valid (l : Loc) : ∀ c : RespOpC, respOpRoC (GF := GF) l c ⊢ ⌜respOpUfOk c⌝
  | ⟨o, uf⟩ => by
    simp only [respOpRoC]
    iintro ⟨-, ⟨%iv, -, HO⟩, -, %Hu⟩
    ihave %Ho := respOpURo_valid iv o $$ HO
    ipureintro; exact (respOpUfOk_iff ⟨o, uf⟩).2 ⟨Hu, Ho⟩
theorem respOpURo_valid (iv : GoInterface) : ∀ o : Option RespOpU, respOpURo (GF := GF) iv o ⊢ ⌜respOpUUfOk o⌝
  | none => by iintro -; ipureintro; simp [respOpUUfOk, respOpULevels]
  | some (.range r) => by
    simp only [respOpURo]
    iintro ⟨%w, %q, -, -, HQ⟩
    ihave %Hu := rangeRespRoC_valid q r $$ HQ
    ipureintro; exact (respOpUUfOk_range r).2 Hu
  | some (.put r) => by
    simp only [respOpURo]
    iintro ⟨%w, %q, -, -, HQ⟩
    ihave %Hu := putRespRoC_valid q r $$ HQ
    ipureintro; exact (respOpUUfOk_put r).2 Hu
  | some (.delRange r) => by
    simp only [respOpURo]
    iintro ⟨%w, %q, -, -, HQ⟩
    ihave %Hu := delRangeRespRoC_valid q r $$ HQ
    ipureintro; exact (respOpUUfOk_delRange r).2 Hu
  | some (.txn t) => by
    simp only [respOpURo]
    iintro ⟨%w, %q, -, -, HQ⟩
    ihave %Hu := txnRespRoC_valid q t $$ HQ
    ipureintro; exact (respOpUUfOk_txn t).2 Hu
theorem txnRespRoC_valid (l : Loc) : ∀ t : TxnRespC, txnRespRoC (GF := GF) l t ⊢ ⌜txnRespUfOk t⌝
  | .mk h s rs uf => by
    simp only [txnRespRoC]
    iintro ⟨-, ⟨%ph, %s3, %ps3, -, A2, -, -, -, A6⟩, -, %Hu⟩
    ihave %a := optHdr_valid ph h $$ A2
    ihave %b := respOpsRoC_valid ps3 rs $$ A6
    ipureintro; exact (txnRespUfOk_iff (.mk h s rs uf)).2 ⟨Hu, a, b⟩
theorem respOpsRoC_valid : ∀ (ps : List Loc) (cs : List RespOpC), respOpsRoC (GF := GF) ps cs ⊢
    ⌜∀ c ∈ cs, respOpUfOk c⌝
  | [], [] => by iintro -; ipureintro; intro c hc; cases hc
  | q :: qs, c :: cs => by
    simp only [respOpsRoC]
    iintro ⟨A, B⟩
    ihave %a := respOpRoC_valid q c $$ A
    ihave %b := respOpsRoC_valid qs cs $$ B
    ipureintro
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact a
    · exact b x hx
  | [], _ :: _ => by simp only [respOpsRoC]; iintro %h; exact h.elim
  | _ :: _, [] => by simp only [respOpsRoC]; iintro %h; exact h.elim
end

theorem respOpOwnP_valid (l : Loc) (c : RespOpC) (sc : w32) (iv : GoInterface) :
    respOpOwnP (GF := GF) l c sc iv ⊢ ⌜respOpUfOk c⌝ := by
  unfold respOpOwnP
  iintro ⟨%v, -, %Hv, HO, -⟩
  ihave %Ho := respOpURo_valid iv c.resp $$ HO
  ipureintro; exact (respOpUfOk_iff c).2 ⟨Hv.2.2, Ho⟩

theorem txnRespOwnP_valid (l : Loc) (t : TxnRespC) (sc : w32) (ph : Loc) (s3 : GoSlice) (ps3 : List Loc) :
    txnRespOwnP (GF := GF) l t sc ph s3 ps3 ⊢ ⌜txnRespUfOk t⌝ := by
  unfold txnRespOwnP
  iintro ⟨%v, -, %Hv, A, -, B, -⟩
  ihave %a := optHdr_valid ph t.header $$ A
  ihave %b := respOpsRoC_valid ps3 t.responses $$ B
  ipureintro; exact (txnRespUfOk_iff t).2 ⟨Hv.2.2.2.2, a, b⟩

/-! ## Merging (`PbModelMergeFrom`) -/

/-- **`src` merged into a `TxnResponse` `t`**: `src`'s header merged into `t`'s (allocated empty if nil), a
set flag overwrites, each element of `src`'s list cloned and appended, `src`'s unknown fields appended. -/
def txnRespMergeC (t src : TxnRespC) : TxnRespC :=
  .mk (match src.header with
        | none => t.header | some sh => some (hdrMergeC (t.header.getD hdrEmpty) sh))
    (src.succeeded || t.succeeded) (t.responses ++ src.responses) (t.uf ++ src.uf)

/-- **`src` merged into a `ResponseOp` `c`**: `src`'s member merged into `c`'s when it is the same member,
else into an empty one; `src`'s unknown fields appended. -/
def respOpMergeC (c src : RespOpC) : RespOpC :=
  ⟨match src.resp with
    | none => c.resp
    | some (.range r) => some (.range (rangeRespMergeC c.rangeOr r))
    | some (.put r) => some (.put (putRespMergeC c.putOr r))
    | some (.delRange r) => some (.delRange (delRangeRespMergeC c.delRangeOr r))
    | some (.txn t) => some (.txn (txnRespMergeC c.txnOr t)),
   c.uf ++ src.uf⟩

theorem txnRespMergeC_empty (src : TxnRespC) : txnRespMergeC txnRespEmpty src = src := by
  rcases src with ⟨_ | h, s, rs, uf⟩ <;>
    simp [txnRespMergeC, txnRespEmpty, hdrMergeC_empty]

theorem respOpMergeC_empty (src : RespOpC) : respOpMergeC respOpEmpty src = src := by
  rcases src with ⟨_ | (r | r | r | t), uf⟩ <;>
    simp [respOpMergeC, respOpEmpty, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr,
      rangeRespMergeC_empty, putRespMergeC_empty, delRangeRespMergeC_empty, txnRespMergeC_empty]

/-! ## The stores and the models -/

/-- **The store of a `ResponseOp`** (`Store.lean`): the oneof unset (`VTree` has no node for a conversion to
an interface, as `RequestOp`'s); the unknown fields not stored. -/
def respOpTree (_m : RespOpC) : VTree := .strct etcdserverpb.ResponseOp.ty [] []

/-- **The store of a `TxnResponse`**: the present header a pointer to its store, the flag, each element a
pointer to its store. -/
def txnRespTree (m : TxnRespC) : VTree :=
  .strct etcdserverpb.TxnResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty), (go!"Succeeded", go.bool),
     (go!"Responses", go.GoType.SliceType (go.GoType.PointerType etcdserverpb.ResponseOp.ty))]
    [optHdrTree m.header, .leaf #m.succeeded,
     sliceTree (go.GoType.PointerType etcdserverpb.ResponseOp.ty)
       (m.responses.map fun c => .ptr etcdserverpb.ResponseOp.ty (respOpTree c))]

/-- **`ResponseOp` at its wire content: the data** (no axiom). Its model is its content; it marshals within
protobuf-go's recursion limit.
`marshals` here means "encodes and round-trips": its depth part is decode-only (protobuf-go's
recursion limit is checked by `Unmarshal` alone; protobuf-go marshals a 10001-deep `TxnRequest`
without error, `examples/axiomcx/txn-depth-marshal/`), so this instance has no `PbMarshalFailOk`
(#37, 2026-12-04). -/
def pbRespOpM : PbModelC GF where
  ty := etcdserverpb.ResponseOp.ty
  M := RespOpC
  ro l m := iprop(∃ c, respOpRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := respOpDepth m ≤ pbRecursionLimit
  wire m bs := respOpDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.ResponseOp))
  dec l m := iprop(∃ c, respOpOwnC l c ∗ ⌜id c = m⌝)
  C := RespOpC
  roC := respOpRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := respOpLevels
  size := respOpSize
  tree := respOpTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := respOpRoC_valid l c $$ H
    ipureintro; exact Hu
  decC := respOpOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`ResponseOp`'s encoder**: `respOpEnc`, its `enc_ok` the round trip (a theorem). -/
def pbRespOpC : PbTypeC GF where
  data := pbRespOpM
  encd := { enc := respOpEnc
            enc_ok := fun c hm hu hs => ⟨respOpDecodeC_enc c hu hs hm, respOpEnc_length c⟩ }

/-- **`ResponseOp`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbRespOpO : PbOwned (pbRespOpC (GF := GF)) where
  ownC := respOpOwnC
  ownCFresh := respOpOwnFresh
  anyC := respOpAny

/-- **`TxnResponse` at its wire content: the data** (no axiom).
`marshals` here means "encodes and round-trips": its depth part is decode-only (protobuf-go's
recursion limit is checked by `Unmarshal` alone; protobuf-go marshals a 10001-deep `TxnRequest`
without error, `examples/axiomcx/txn-depth-marshal/`), so this instance has no `PbMarshalFailOk`
(#37, 2026-12-04). -/
def pbTxnRespM : PbModelC GF where
  ty := etcdserverpb.TxnResponse.ty
  M := TxnRespC
  ro l m := iprop(∃ t, txnRespRoC l t ∗ ⌜id t = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := txnRespDepth m ≤ pbRecursionLimit
  wire m bs := txnRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.TxnResponse))
  dec l m := iprop(∃ t, txnRespDecC l t ∗ ⌜id t = m⌝)
  C := TxnRespC
  roC := txnRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := txnRespLevels
  size := txnRespSize
  tree := txnRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l t := by
    iintro #H
    ihave %Hu := txnRespRoC_valid l t $$ H
    ipureintro; exact Hu
  decC := txnRespDecC
  decC_dec l t _ := by
    iintro H
    iexists t
    iframe H
    ipureintro; rfl

/-- **`TxnResponse`'s encoder**: `txnRespEnc`, its `enc_ok` the round trip (a theorem). -/
def pbTxnRespC : PbTypeC GF where
  data := pbTxnRespM
  encd := { enc := txnRespEnc
            enc_ok := fun t hm hu hs => ⟨txnRespDecodeC_enc t hu hs hm, txnRespEnc_length t⟩ }

/-- **`TxnResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbTxnRespO : PbOwned (pbTxnRespC (GF := GF)) where
  ownC := txnRespOwnC
  ownCFresh := txnRespOwnFresh
  anyC := txnRespAny

@[simp] theorem pbEncC_pbRespOpC (c : RespOpC) : pbEncC (pbRespOpC (GF := GF)) c = respOpEnc c := rfl
@[simp] theorem pbRespOpC_ty : (pbRespOpC (GF := GF)).data.ty = etcdserverpb.ResponseOp.ty := rfl
@[simp] theorem pbRespOpC_roC : (pbRespOpC (GF := GF)).data.roC = respOpRoC := rfl
@[simp] theorem pbRespOpC_size : (pbRespOpC (GF := GF)).data.size = respOpSize := rfl
@[simp] theorem pbRespOpC_decC (l : Loc) (c : RespOpC) :
    (pbRespOpC (GF := GF)).data.decC l c = respOpOwnC l c := rfl
@[simp] theorem pbRespOpC_blank (l : Loc) :
    (pbRespOpC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.ResponseOp)) := rfl
theorem pbRespOpC_ufValid (c : RespOpC) : (pbRespOpC (GF := GF)).data.ufValid c ↔ respOpUfOk c := Iff.rfl
theorem pbRespOpC_marshals (c : RespOpC) :
    (pbRespOpC (GF := GF)).data.marshals c ↔ respOpDepth c ≤ pbRecursionLimit := Iff.rfl

@[simp] theorem pbEncC_pbTxnRespC (t : TxnRespC) : pbEncC (pbTxnRespC (GF := GF)) t = txnRespEnc t := rfl
@[simp] theorem pbTxnRespC_ty : (pbTxnRespC (GF := GF)).data.ty = etcdserverpb.TxnResponse.ty := rfl
@[simp] theorem pbTxnRespC_roC : (pbTxnRespC (GF := GF)).data.roC = txnRespRoC := rfl
@[simp] theorem pbTxnRespC_size : (pbTxnRespC (GF := GF)).data.size = txnRespSize := rfl
@[simp] theorem pbTxnRespC_decC (l : Loc) (t : TxnRespC) :
    (pbTxnRespC (GF := GF)).data.decC l t = txnRespDecC l t := rfl
@[simp] theorem pbTxnRespC_blank (l : Loc) :
    (pbTxnRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.TxnResponse)) := rfl
theorem pbTxnRespC_ufValid (t : TxnRespC) : (pbTxnRespC (GF := GF)).data.ufValid t ↔ txnRespUfOk t := Iff.rfl
theorem pbTxnRespC_marshals (t : TxnRespC) :
    (pbTxnRespC (GF := GF)).data.marshals t ↔ txnRespDepth t ≤ pbRecursionLimit := Iff.rfl

end defs

end EtcdPb
end EtcdGrove
end Perennial
